//! Makes the branches of a step plain, so that Qedo has an action for each.
//!
//! In a plain branch, no term speaks of a step any more. What stands before the changes only looks
//! at the state before the step, and each variable gets its new value once:
//!
//! ```text
//! x' = x + 1 /\ y' = x' /\ y' < 9     let new_x = x + 1
//!                                     let new_y = new_x
//!                                     when new_y < 9
//!                                     x = new_x, y = new_y
//! ```
//!
//! This goes through a branch from left to right, as TLC does. The first `x' = e` gives `x` its new
//! value, and all that comes later is a condition on it. [`starts`] does the same for the first state,
//! where `x = e` gives `x` its value.

use crate::branches::{self, Call};
use crate::flat::{Flat, FlatBody, Level, Source, Spec};
use crate::names::*;
use crate::ops::OPS;
use crate::write_out::{problem, Bounds, Goal, Part, Uses, Writer};
use qedo_core::span::Span;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

/// How many plain branches a step may have.
const MAX_BRANCHES: usize = 1000;

/// How many choices, such as `IF` and `\/`, may stand in a row or inside each other.
const MAX_DEPTH: usize = 50;

/// How deep the terms and the definitions in them may be. Each of these needs some stack.
const MAX_NESTED: usize = 500;

/// One thing that can happen in a step.
#[derive(Clone, Debug)]
pub struct Plain {
    /// The definitions that lead here, as in [`branches::Branch`].
    pub path: Vec<Call>,
    pub place: Place,
    pub body: Body,
    /// All of it as one step of TLA+ again.
    pub whole: Part,
}

#[derive(Clone, Debug, Default)]
pub struct Body {
    /// What must hold and which values are taken, in this order.
    pub items: Vec<Item>,
    /// The new values, in the order in which TLC computes them. The variables that are not here stay
    /// as they are. Only the first `If` can have items in it.
    pub changes: Vec<New>,
    /// What is known about the new values at the end of this.
    known: Known,
}

#[derive(Clone, Debug)]
pub enum New {
    Value(SymbolId, Part),
    If(If),
}

/// Changes that depend on a condition.
#[derive(Clone, Debug)]
pub struct If {
    pub test: Part,
    pub then: Body,
    pub other: Body,
}

#[derive(Clone, Debug)]
pub enum Item {
    /// `\E x \in S`. A name for one value is `\E new_x \in {value}`.
    Some(Bounds),
    When(Part),
    /// TLC stops with a mistake if it gets here. This is the last item then, and there are no
    /// changes.
    Fail(Place, String),
}

/// The plain branches of `action`. This adds definitions and names to `spec`, as
/// [`branches::split`] does.
pub fn plain(spec: &mut Spec, action: &Part) -> std::result::Result<Vec<Plain>, Problem> {
    branches_of(spec, action, false, HashMap::new())
}

fn branches_of(
    spec: &mut Spec,
    action: &Part,
    is_question: bool,
    free: HashMap<DefId, SymbolId>,
) -> std::result::Result<Vec<Plain>, Problem> {
    let found = branches::split(spec, action)?;
    let new = spec.defs.len();
    let mut steps = Steps::new(Writer::new(spec, Goal::Steps));
    steps.is_question = is_question;
    steps.free = free;
    let mut all = Vec::new();
    for branch in found {
        let items = branch.items.into_iter().map(Todo::new).collect();
        let found = steps.read(items, branch.path, branch.place);
        all.extend(found.map_err(|problem| *problem)?);
        let is_ok = steps.few(all.len(), branch.place);
        is_ok.map_err(|problem| *problem)?;
    }
    branches::set_levels(spec, new);
    Ok(all)
}

/// The same for `ENABLED action`, which does not need a value for each variable.
///
/// Each definition in `free` stands for a variable of an instance, as in [`TermKind::Free`]. The step
/// gives it a new value too, whatever its body says: with `n <- a \div 2`, `ENABLED (n' = 5)` asks
/// for a new `n` and not for a new `a`. In the branches, that is a change of a symbol of its own.
pub fn possible(
    spec: &mut Spec,
    action: &Part,
    free: &[DefId],
) -> std::result::Result<Vec<Plain>, Problem> {
    let mut symbols = HashMap::new();
    for def in free {
        let flat = &spec.defs[def.at()];
        let symbol = Symbol {
            name: flat.name.clone(),
            args: 0,
            variable: true,
            place: flat.place.unwrap_or(action.place()),
        };
        symbols.insert(*def, SymbolId(spec.symbols.len() as u32));
        spec.symbols.push(symbol);
    }
    branches_of(spec, action, true, symbols)
}

/// The same for the first state, where `x = 1` gives `x` its value and not `x' = 1`. All of `init`
/// must hold, and one part is there at least. A variable without a value is a [`Item::Fail`].
pub fn starts(spec: &mut Spec, init: &[Part]) -> std::result::Result<Vec<Plain>, Problem> {
    let new = spec.defs.len();
    let mut steps = Steps::new(Writer::new(spec, Goal::Steps));
    steps.is_start = true;
    // All variables are read as those of the state that is to be found.
    steps.is_new = true;
    let items = init.iter().map(|part| Todo {
        file: part.file,
        lets: Vec::new(),
        what: What::Term(part.term.clone()),
    });
    let found = steps.read(items.collect(), Vec::new(), init[0].place());
    let all = found.map_err(|problem| *problem)?;
    branches::set_levels(spec, new);
    Ok(all)
}

/// The new value of a variable, as far as it is known.
#[derive(Clone, Copy, Debug)]
enum Value {
    /// It stays as it is.
    Same,
    /// The value has this name.
    Name(LocalId),
    /// It is known inside of an `IF` only.
    Hidden,
}

type Known = BTreeMap<SymbolId, Value>;

/// Something that is still to be read, with the names around it.
#[derive(Clone)]
struct Todo {
    file: FileId,
    lets: Vec<Rc<[DefId]>>,
    what: What,
}

#[derive(Clone)]
enum What {
    Term(Term),
    Some(Bounds),
    Fail(Place, String),
}

impl Todo {
    fn new(item: branches::Item) -> Todo {
        let (file, what) = match item {
            branches::Item::Some(bounds) => (bounds.file, What::Some(bounds)),
            branches::Item::Part(part) => (part.file, What::Term(part.term)),
            branches::Item::Fail(place) => (place.file, What::Fail(place, NO_CASE.to_string())),
        };
        let lets = Vec::new();
        Todo { file, lets, what }
    }
}

const NO_CASE: &str = "none of the conditions of this `CASE` is true";

/// Why a term has no value.
enum Stop {
    /// TLC stops here with a mistake.
    Fail(Fail),
    Problem(Box<Problem>),
}

struct Fail {
    place: Place,
    message: String,
    /// Whether TLC may skip this, as an arm of an `IF`.
    is_maybe: bool,
}

impl From<Box<Problem>> for Stop {
    fn from(problem: Box<Problem>) -> Stop {
        Stop::Problem(problem)
    }
}

type Result<T> = std::result::Result<T, Box<Problem>>;
type Read<T> = std::result::Result<T, Stop>;

/// What a term in a branch is.
enum Kind {
    /// More to read, in this order.
    More(Vec<Todo>),
    Items(Vec<Item>),
    /// The value of a variable. `None` is its old one.
    Change(SymbolId, Option<Part>),
    Pick(SymbolId, Part),
    If(Part, Box<[Todo; 2]>),
    /// One of these.
    Or(Vec<Todo>),
    Never,
}

struct Steps<'a> {
    writer: Writer<'a>,
    variables: HashSet<SymbolId>,
    /// The definitions that have a new value of their own, each with a symbol for it.
    free: HashMap<DefId, SymbolId>,
    known: Known,
    /// Whether this only looks for changes, to put them behind an `IF`. It gives up at the first
    /// condition, and where something reads a value that only an `IF` knows.
    only_changes: bool,
    gave_up: bool,
    /// Whether this is only about whether the step is possible.
    is_question: bool,
    /// Whether this is about the first state.
    is_start: bool,
    /// Whether variables have their new values in what is read now.
    is_new: bool,
    /// For each definition, whether it reads variables, if that is known.
    reads: Vec<Option<bool>>,
    /// The definitions in which variables have the values of `known`.
    copies: HashMap<DefId, DefId>,
    /// For each finished copy that stands around a whole part: when it was finished, and which others
    /// of these it uses.
    needs: HashMap<DefId, (usize, BTreeSet<DefId>)>,
    /// The copies that the part uses, and then those that each copy uses that is being read.
    used: Vec<BTreeSet<DefId>>,
    /// The `LET`s inside of the part that are open. The copies of their definitions belong there.
    scopes: Vec<Vec<DefId>>,
    /// The place in `scopes` for each of these definitions.
    homes: HashMap<DefId, usize>,
    /// Whether TLC may skip what is read now.
    is_maybe: bool,
    /// How many terms and how many definitions are open.
    nested: usize,
    open_defs: usize,
    depth: usize,
    /// Where the branch is.
    end: Place,
}

impl<'a> Steps<'a> {
    fn new(writer: Writer<'a>) -> Self {
        let variables = writer.spec.variables.iter().copied().collect();
        Steps {
            writer,
            variables,
            free: HashMap::new(),
            known: Known::new(),
            only_changes: false,
            gave_up: false,
            is_question: false,
            is_start: false,
            is_new: false,
            reads: Vec::new(),
            copies: HashMap::new(),
            needs: HashMap::new(),
            used: Vec::new(),
            scopes: Vec::new(),
            homes: HashMap::new(),
            is_maybe: false,
            nested: 0,
            open_defs: 0,
            depth: 0,
            end: Place {
                file: FileId(0),
                span: Span::at(0),
            },
        }
    }

    fn know(&mut self, known: Known) {
        self.known = known;
        self.forget();
    }

    fn give(&mut self, id: SymbolId, value: Value) {
        self.known.insert(id, value);
        self.forget();
    }

    fn forget(&mut self) {
        self.copies.clear();
        self.needs.clear();
    }

    /// Whether there are not too many branches.
    fn few(&self, count: usize, place: Place) -> Result<()> {
        if count <= MAX_BRANCHES {
            return Ok(());
        }
        let what = if self.is_start { "start" } else { "step" };
        let message = format!("this {what} has more than {MAX_BRANCHES} branches");
        let help = "each `\\/` between steps makes one more, and so can an `IF` with a condition \
                    behind it";
        let problem = crate::write_out::problem_at(self.writer.spec, place, message, help);
        Err(Box::new(problem))
    }

    // --- branches ---

    fn read(&mut self, mut rest: Vec<Todo>, path: Vec<Call>, place: Place) -> Result<Vec<Plain>> {
        rest.reverse();
        self.know(BTreeMap::new());
        self.end = place;
        let bodies = self.bodies(rest, false)?;
        self.few(bodies.len(), place)?;
        let variables = self.writer.spec.variables.clone();
        self.writer.file = place.file;
        let plain = |body: Body| {
            let term = self.whole(&body, &variables, place.span);
            Plain {
                path: path.clone(),
                place,
                body,
                whole: Part {
                    file: place.file,
                    term,
                },
            }
        };
        Ok(bodies.into_iter().map(plain).collect())
    }

    /// The branches of what is in `rest`, the last one first, in which `known` holds. After an arm of
    /// an `IF`, there may be more to read.
    fn bodies(&mut self, mut rest: Vec<Todo>, is_arm: bool) -> Result<Vec<Body>> {
        let mut body = Body::default();
        // The names that this gives to new values.
        let mut names = HashMap::new();
        while let Some(todo) = rest.pop() {
            self.writer.file = todo.file;
            self.writer.lets = todo.lets.clone();
            let place = match &todo.what {
                What::Term(term) => self.writer.place(term.span),
                What::Some(bounds) => self.writer.place(bounds.span),
                What::Fail(place, _) => *place,
            };
            self.writer.spend(1, place.span)?;
            let kind = self.kind(todo.what)?;
            if self.only_changes {
                self.gave_up |= match &kind {
                    Kind::Items(items) => !items.is_empty(),
                    Kind::Pick(..) | Kind::Or(_) | Kind::Never => true,
                    _ => false,
                };
                if self.gave_up {
                    return Ok(Vec::new());
                }
            }
            match kind {
                Kind::More(more) => rest.extend(more.into_iter().rev()),
                Kind::Items(items) => {
                    body.items.extend(items);
                    if let Some(Item::Fail(..)) = body.items.last() {
                        body.changes.clear();
                        return Ok(vec![self.without(body, &names)]);
                    }
                }
                Kind::Never => return Ok(Vec::new()),
                Kind::Change(id, None) => self.give(id, Value::Same),
                Kind::Change(id, Some(value)) => {
                    let name = self.new_name(id, place);
                    names.insert(name, id);
                    let term = Term::new(TermKind::Set(vec![value.term]), place.span);
                    let set = Part { term, ..value };
                    self.pick(&mut body, id, name, set);
                }
                Kind::Pick(id, set) => {
                    let name = self.new_name(id, place);
                    self.pick(&mut body, id, name, set);
                }
                Kind::Or(arms) => {
                    let bodies = self.one_of(body, arms, rest, is_arm, place)?;
                    let bodies = bodies.into_iter();
                    return Ok(bodies.map(|body| self.without(body, &names)).collect());
                }
                Kind::If(test, arms) => {
                    let bodies = self.arms(body, test, *arms, rest, is_arm, place)?;
                    let bodies = bodies.into_iter();
                    return Ok(bodies.map(|body| self.without(body, &names)).collect());
                }
            }
        }
        let mut variables = self.writer.spec.variables.iter();
        let missing = variables.find(|id| !self.known.contains_key(id));
        if let (Some(id), false) = (missing, is_arm || self.is_question) {
            let name = &self.writer.spec.symbols[id.at()].name;
            let message = match self.is_start {
                true => format!("the start does not say what `{name}` is"),
                false => format!("the step does not say what `{name}` becomes"),
            };
            body.items.push(Item::Fail(self.end, message));
            body.changes.clear();
        }
        body.known = self.known.clone();
        Ok(vec![self.without(body, &names)])
    }

    /// `body /\ (… \/ …) /\ rest`
    fn one_of(
        &mut self,
        body: Body,
        arms: Vec<Todo>,
        rest: Vec<Todo>,
        is_arm: bool,
        place: Place,
    ) -> Result<Vec<Body>> {
        self.deeper(place)?;
        let before = self.known.clone();
        let mut all = Vec::new();
        for arm in arms {
            self.writer.spend(rest.len(), place.span)?;
            let mut rest = rest.clone();
            rest.push(arm);
            self.know(before.clone());
            for more in self.bodies(rest, is_arm)? {
                all.push(self.joined(&body, None, more, place)?);
            }
            self.few(all.len(), place)?;
        }
        self.depth -= 1;
        Ok(all)
    }

    /// `body /\ test /\ more`
    fn joined(
        &mut self,
        body: &Body,
        test: Option<Part>,
        more: Body,
        place: Place,
    ) -> Result<Body> {
        let mut body = body.clone();
        self.writer.spend(body.items.len(), place.span)?;
        self.writer.spend(body.changes.len(), place.span)?;
        body.items.extend(test.map(Item::When));
        body.items.extend(more.items);
        body.changes.extend(more.changes);
        body.known = more.known;
        if body.is_mistake() {
            body.changes.clear();
        }
        Ok(body)
    }

    fn new_name(&mut self, id: SymbolId, place: Place) -> LocalId {
        let name = format!("new_{}", self.writer.spec.symbols[id.at()].name);
        let locals = &mut self.writer.spec.locals;
        locals.push(Local {
            name: name.into(),
            args: 0,
            place,
        });
        LocalId(locals.len() as u32 - 1)
    }

    /// `x' \in set`
    fn pick(&mut self, body: &mut Body, id: SymbolId, name: LocalId, set: Part) {
        let span = set.term.span;
        let term = Term::new(TermKind::Local(name, Vec::new()), span);
        let part = Part {
            file: set.file,
            term,
        };
        body.changes.push(New::Value(id, part));
        body.items.push(Item::Some(Bounds {
            file: set.file,
            span,
            bounds: vec![Bound {
                names: Names::Each(vec![name]),
                set: set.term,
            }]
            .into(),
        }));
        self.give(id, Value::Name(name));
    }

    /// `body /\ IF test THEN … ELSE … /\ rest`. This stays an `IF` if nothing in `rest` needs to know
    /// which arm it was. Else there are branches for each arm.
    fn arms(
        &mut self,
        body: Body,
        test: Part,
        [then, other]: [Todo; 2],
        rest: Vec<Todo>,
        is_arm: bool,
        place: Place,
    ) -> Result<Vec<Body>> {
        self.deeper(place)?;
        let found = self.either_arm(body, test, [then, other], rest, is_arm, place);
        self.depth -= 1;
        found
    }

    fn deeper(&mut self, place: Place) -> Result<()> {
        if self.depth == MAX_DEPTH {
            let help = "an `IF` or `CASE` as the value of a variable does not count, as in \
                        `x' = CASE …`";
            let message =
                "this has too many choices in a row, such as `IF`, `\\/` and the arms of \
                           a `CASE`";
            return self.writer.problem(place.span, message, help);
        }
        self.depth += 1;
        Ok(())
    }

    fn either_arm(
        &mut self,
        body: Body,
        test: Part,
        [then, other]: [Todo; 2],
        rest: Vec<Todo>,
        is_arm: bool,
        place: Place,
    ) -> Result<Vec<Body>> {
        let before = self.known.clone();
        let mut read = |todo: &Todo| -> Result<_> {
            self.know(before.clone());
            self.bodies(vec![todo.clone()], true)
        };
        let arms = [read(&then)?, read(&other)?];
        // The start has values only, and no lines that could be in an `if`.
        if !self.is_start {
            if let Some(found) = self.together(&before, &test, &arms, &rest, is_arm)? {
                let mut body = body;
                body.changes.extend(found.changes);
                body.known = found.known;
                return Ok(vec![body]);
            }
        }
        if self.only_changes {
            self.gave_up = true;
            return Ok(Vec::new());
        }
        let not = Part {
            file: test.file,
            term: op("~", vec![test.term.clone()], test.term.span),
        };
        let mut all = Vec::new();
        for ((test, arm), found) in [(test, then), (not, other)].into_iter().zip(arms) {
            // With more `IF`s inside, each of them would read what is inside again.
            let found = if is_arm && rest.is_empty() {
                found
            } else {
                self.writer.spend(rest.len(), place.span)?;
                let mut rest = rest.clone();
                rest.push(arm);
                self.know(before.clone());
                self.bodies(rest, is_arm)?
            };
            for more in found {
                all.push(self.joined(&body, Some(test.clone()), more, place)?);
            }
            self.few(all.len(), place)?;
        }
        Ok(all)
    }

    /// The `IF` with all that `rest` changes, or `None` if that needs branches.
    fn together(
        &mut self,
        before: &Known,
        test: &Part,
        [then, other]: &[Vec<Body>; 2],
        rest: &[Todo],
        is_arm: bool,
    ) -> Result<Option<Body>> {
        let ([then], [other]) = (&then[..], &other[..]) else {
            return Ok(None);
        };
        let known = match (then.is_mistake(), other.is_mistake()) {
            (true, _) => &other.known,
            (_, true) => &then.known,
            _ if then.known.keys().eq(other.known.keys()) => &then.known,
            _ => return Ok(None),
        };
        let is_same = |known: &Known, id| matches!(known.get(id), Some(Value::Same));
        let after = known.keys().map(|id| match before.get(id) {
            Some(value) => (*id, *value),
            None if is_same(&then.known, id) && is_same(&other.known, id) => (*id, Value::Same),
            None => (*id, Value::Hidden),
        });
        self.know(after.collect());
        let outer = std::mem::replace(&mut self.only_changes, true);
        let more = self.bodies(rest.to_vec(), is_arm)?;
        self.only_changes = outer;
        // If this only looks for changes itself, it gives up too.
        let gave_up = std::mem::replace(&mut self.gave_up, false);
        let [more] = &more[..] else {
            return Ok(None);
        };
        // It gives up at each item but one: that a variable has no value.
        if gave_up || !more.items.is_empty() {
            return Ok(None);
        }
        let mut found = more.clone();
        let (then, other) = (then.clone(), other.clone());
        let test = test.clone();
        found.changes.insert(0, New::If(If { test, then, other }));
        Ok(Some(found))
    }

    /// `body` without those of `names` that nothing but their own change uses. The value stands in the
    /// change then.
    fn without(&self, mut body: Body, names: &HashMap<LocalId, SymbolId>) -> Body {
        if names.is_empty() {
            return body;
        }
        let mut used = HashSet::new();
        let mut seen = HashSet::new();
        // The change that a name is for does not count.
        let is_own = |id: SymbolId, value: &Part| {
            own_name(&value.term).is_some_and(|name| names.get(&name) == Some(&id))
        };
        for term in terms(&body, &is_own) {
            self.names_in(term, &mut used, &mut seen);
        }
        let mut values = HashMap::new();
        body.items.retain(|item| {
            let Item::Some(Bounds { file, bounds, .. }) = item else {
                return true;
            };
            let [Bound {
                names: Names::Each(own),
                set,
            }] = &bounds[..]
            else {
                return true;
            };
            if !names.contains_key(&own[0]) || used.contains(&own[0]) {
                return true;
            }
            let TermKind::Set(value) = &*set.kind else {
                return true;
            };
            values.insert(
                own[0],
                Part {
                    file: *file,
                    term: value[0].clone(),
                },
            );
            false
        });
        for change in &mut body.changes {
            let New::Value(_, value) = change else {
                continue;
            };
            if let Some(found) = own_name(&value.term).and_then(|name| values.remove(&name)) {
                *value = found;
            }
        }
        body
    }

    /// Adds the bound names that `term` uses, also in the definitions of its `LET`s.
    fn names_in(&self, term: &Term, used: &mut HashSet<LocalId>, seen: &mut HashSet<DefId>) {
        let mut waiting = vec![term];
        while let Some(term) = waiting.pop() {
            match &*term.kind {
                TermKind::Local(name, _) => drop(used.insert(*name)),
                TermKind::Let { defs, .. } => {
                    for def in defs.iter().filter(|def| seen.insert(**def)) {
                        if let FlatBody::Term(body) = &self.writer.spec.defs[def.at()].body {
                            waiting.push(body);
                        }
                    }
                }
                _ => {}
            }
            waiting.extend(term.kind.inside());
        }
    }

    // --- together again ---

    /// `body` as a step, where the variables `left` still need a value.
    fn whole(&mut self, body: &Body, left: &[SymbolId], span: Span) -> Term {
        let make = |kind| Term::new(kind, span);
        let symbol = |id: SymbolId| make(TermKind::Symbol(id, Vec::new()));
        let is_start = self.is_start;
        let new = |id| match is_start {
            true => symbol(id),
            false => op("'", vec![symbol(id)], span),
        };
        let row = |items: Vec<Term>| match items.is_empty() {
            true => make(TermKind::Word("TRUE")),
            false => make(TermKind::List { and: true, items }),
        };
        let mut left = left.to_vec();
        let mut last = Vec::new();
        for change in &body.changes {
            let own: Vec<_> = left.iter().copied().filter(|id| change.has(*id)).collect();
            left.retain(|id| !own.contains(id));
            last.push(match change {
                New::Value(id, value) => op("=", vec![new(*id), self.in_file(value)], span),
                New::If(one) => {
                    let [then, other] =
                        [&one.then, &one.other].map(|arm| self.whole(arm, &own, span));
                    make(TermKind::If([self.in_file(&one.test), then, other]))
                }
            });
        }
        if !body.is_mistake() {
            last.extend(
                left.iter()
                    .map(|id| op("=", vec![new(*id), symbol(*id)], span)),
            );
        }
        for item in body.items.iter().rev() {
            match item {
                Item::When(part) => last.insert(0, self.in_file(part)),
                Item::Fail(..) => {
                    // TLC cannot compare these.
                    let number = make(TermKind::Number("1".into()));
                    let text = make(TermKind::String("a".into()));
                    last.insert(0, op("=", vec![number, text], span));
                }
                Item::Some(bounds) => {
                    let copies = bounds.bounds.iter().map(|bound| Bound {
                        names: bound.names.clone(),
                        set: self.in_file(&Part {
                            file: bounds.file,
                            term: bound.set.clone(),
                        }),
                    });
                    let bounds = copies.collect();
                    let body = row(std::mem::take(&mut last));
                    last.push(make(TermKind::Quantified {
                        all: false,
                        bounds,
                        body,
                    }));
                }
            }
        }
        row(last)
    }

    /// `part` in the file of this writer. One from another file keeps its own as a definition.
    fn in_file(&mut self, part: &Part) -> Term {
        if part.file == self.writer.file {
            return part.term.clone();
        }
        let def = self.writer.add_def(Flat {
            name: "part".to_string(),
            params: Vec::new(),
            body: FlatBody::Term(part.term.clone()),
            recursive: false,
            level: Level::Constant,
            place: Some(part.place()),
            source: Source::Argument,
        });
        let span = part.term.span;
        let_in(vec![def], name_of(def, Vec::new(), span))
    }

    // --- what a term says ---

    fn kind(&mut self, what: What) -> Result<Kind> {
        let term = match what {
            What::Fail(place, message) => return Ok(Kind::Items(vec![Item::Fail(place, message)])),
            What::Some(bounds) => return self.some(bounds),
            What::Term(term) => term,
        };
        if self.is_start {
            // What reads only variables with a value is a condition, however long it is.
            if self.is_condition(&term)? {
                return self.when(&term);
            }
        } else if !self.writer.is_marked(&term)? {
            return self.when(&term);
        }
        match &*term.kind {
            TermKind::List { and: true, items } => Ok(self.more(items.iter().cloned())),
            TermKind::Op(own, args) => match (own.name, &args[..]) {
                ("/\\", args) => Ok(self.more(args.iter().cloned())),
                ("=" | "\\in", [left, right]) => {
                    let id = match &*left.kind {
                        _ if self.is_start => self.variable(left),
                        _ => self.new_variable(left),
                    };
                    match id {
                        Some(id) if !self.known.contains_key(&id) => {
                            self.first(id, own.name == "=", right)
                        }
                        _ => self.when(&term),
                    }
                }
                ("UNCHANGED", [of]) => self.unchanged(of, &term),
                _ => self.when(&term),
            },
            TermKind::Let { defs, body, .. } => {
                self.writer.lets.push(defs.clone());
                Ok(self.more([body.clone()]))
            }
            TermKind::Use { def, args, .. } if self.is_call(*def, args) => {
                let more = |steps: &mut Self, body: &Term| Ok(steps.more([body.clone()]));
                self.inside(*def, args, term.span, more)
            }
            TermKind::Action {
                changes: true,
                action,
                sub,
            } => {
                let same = op("UNCHANGED", vec![sub.clone()], term.span);
                let not = op("~", vec![same], term.span);
                Ok(self.more([action.clone(), not]))
            }
            TermKind::If([test, then, other]) => {
                let arms = [then, other].map(|arm| self.todo(What::Term(arm.clone())));
                self.either(test, arms)
            }
            TermKind::Case { arms, other } => {
                let ((test, value), rest) = arms.split_first().expect("it has an arm");
                let rest = match (rest, other) {
                    ([], Some(other)) => What::Term(other.clone()),
                    ([], None) => What::Fail(self.writer.place(term.span), NO_CASE.to_string()),
                    _ => {
                        let kind = TermKind::Case {
                            arms: rest.to_vec(),
                            other: other.clone(),
                        };
                        What::Term(Term::new(kind, term.span))
                    }
                };
                let arms = [self.todo(What::Term(value.clone())), self.todo(rest)];
                self.either(test, arms)
            }
            _ => self.when(&term),
        }
    }

    fn todo(&self, what: What) -> Todo {
        Todo {
            file: self.writer.file,
            lets: self.writer.lets.clone(),
            what,
        }
    }

    fn more(&self, terms: impl IntoIterator<Item = Term>) -> Kind {
        let todo = |term| self.todo(What::Term(term));
        Kind::More(terms.into_iter().map(todo).collect())
    }

    fn or(&mut self, mut sides: &[Term]) -> Result<Kind> {
        // `a \/ b \/ c` is `(a \/ b) \/ c`, and such a row may be long.
        let mut all = Vec::new();
        while let Some((first, others)) = sides.split_first() {
            all.extend(others.iter().rev());
            sides = match &*first.kind {
                TermKind::Op(own, inner) if own.name == "\\/" && !self.is_condition(first)? => {
                    inner
                }
                _ => {
                    all.push(first);
                    break;
                }
            };
        }
        let todo = |term: &Term| self.todo(What::Term(term.clone()));
        Ok(Kind::Or(all.into_iter().rev().map(todo).collect()))
    }

    fn either(&mut self, test: &Term, arms: [Todo; 2]) -> Result<Kind> {
        Ok(match self.part(test) {
            Ok(test) => Kind::If(test, Box::new(arms)),
            Err(stop) => self.stopped(stop)?,
        })
    }

    fn stopped(&self, stop: Stop) -> Result<Kind> {
        match stop {
            Stop::Fail(fail) if fail.is_maybe => {
                let help = "TLC may not need it here, but Qedo cannot tell. Give the variable its \
                            value further to the left";
                problem(self.writer.spec, fail.place, fail.message, help)
            }
            Stop::Fail(fail) => Ok(Kind::Items(vec![Item::Fail(fail.place, fail.message)])),
            Stop::Problem(problem) => Err(problem),
        }
    }

    fn some(&mut self, bounds: Bounds) -> Result<Kind> {
        let mut sets = Vec::new();
        for bound in bounds.bounds.iter() {
            match self.part(&bound.set) {
                Ok(set) => sets.push(Bound {
                    names: bound.names.clone(),
                    set: set.term,
                }),
                Err(stop) => return self.stopped(stop),
            }
        }
        let bounds = Bounds {
            bounds: sets.into(),
            ..bounds
        };
        Ok(Kind::Items(vec![Item::Some(bounds)]))
    }

    /// The first value of a variable.
    fn first(&mut self, id: SymbolId, is_value: bool, right: &Term) -> Result<Kind> {
        let value = match self.part(right) {
            Ok(value) => value,
            Err(stop) => return self.stopped(stop),
        };
        if !is_value {
            return Ok(Kind::Pick(id, value));
        }
        Ok(match self.variable(&value.term) == Some(id) {
            true => Kind::Change(id, None),
            false => Kind::Change(id, Some(value)),
        })
    }

    fn unchanged(&mut self, of: &Term, term: &Term) -> Result<Kind> {
        if let Some(id) = self.variable(of) {
            return match self.known.contains_key(&id) {
                false => Ok(Kind::Change(id, None)),
                true => self.when(term),
            };
        }
        let each = |term: &Term| op("UNCHANGED", vec![term.clone()], term.span);
        match &*of.kind {
            TermKind::Tuple(items) => Ok(self.more(items.iter().map(each))),
            TermKind::Use { def, args, .. } if self.is_call(*def, args) => {
                let more = |steps: &mut Self, body: &Term| Ok(steps.more([each(body)]));
                self.inside(*def, args, term.span, more)
            }
            TermKind::Let { defs, body, .. } => {
                self.writer.lets.push(defs.clone());
                Ok(self.more([each(body)]))
            }
            _ => self.when(term),
        }
    }

    /// The variable that `term` is, maybe through names.
    fn variable(&self, term: &Term) -> Option<SymbolId> {
        match &*self.behind_names(term).kind {
            TermKind::Symbol(id, _) => self.variables.contains(id).then_some(*id),
            TermKind::Use { def, .. } => self.free.get(def).copied(),
            _ => None,
        }
    }

    /// The variable whose new value `term` is, maybe through names.
    fn new_variable(&self, term: &Term) -> Option<SymbolId> {
        match &*self.behind_names(term).kind {
            TermKind::Op(own, args) if own.name == "'" => self.variable(&args[0]),
            _ => None,
        }
    }

    fn behind_names<'b>(&'b self, mut term: &'b Term) -> &'b Term {
        while let TermKind::Use { def, .. } = &*term.kind {
            if self.free.contains_key(def) {
                break;
            }
            let flat = &self.writer.spec.defs[def.at()];
            match &flat.body {
                FlatBody::Term(body) if flat.params.is_empty() && !flat.recursive => term = body,
                _ => break,
            }
        }
        term
    }

    /// Whether this can be written out.
    fn is_call(&self, def: DefId, args: &[Term]) -> bool {
        let flat = &self.writer.spec.defs[def.at()];
        matches!(flat.body, FlatBody::Term(_)) && !flat.recursive && flat.params.len() == args.len()
    }

    fn inside<T, E: From<Box<Problem>>>(
        &mut self,
        def: DefId,
        args: &[Term],
        span: Span,
        read: impl FnOnce(&mut Self, &Term) -> std::result::Result<T, E>,
    ) -> std::result::Result<T, E> {
        let file = self.writer.file;
        let lets = self.writer.lets.clone();
        let (body, inner_file, inner) = self.writer.inside(def, args, span, |writer, body| {
            Ok((body.clone(), writer.file, writer.lets.clone()))
        })?;
        self.writer.file = inner_file;
        self.writer.lets = inner;
        let found = read(self, &body);
        self.writer.file = file;
        self.writer.lets = lets;
        found
    }

    /// Whether all variables in `term` have a value.
    fn is_condition(&mut self, term: &Term) -> Result<bool> {
        match self.part(term) {
            Ok(_) => Ok(true),
            Err(Stop::Fail(_)) => Ok(false),
            Err(Stop::Problem(problem)) => Err(problem),
        }
    }

    fn when(&mut self, term: &Term) -> Result<Kind> {
        match &*term.kind {
            TermKind::Word("TRUE") => return Ok(Kind::Items(Vec::new())),
            TermKind::Word("FALSE") => return Ok(Kind::Never),
            _ => {}
        }
        match self.part(term) {
            Ok(part) => Ok(Kind::Items(vec![Item::When(part)])),
            // TLC looks for a new value in these.
            Err(Stop::Fail(fail)) => match &*term.kind {
                TermKind::Op(own, sides) if own.name == "\\/" => self.or(sides),
                TermKind::List { and: false, items } => self.or(items),
                TermKind::Action {
                    changes: false,
                    action,
                    sub,
                } => {
                    let same = op("UNCHANGED", vec![sub.clone()], term.span);
                    self.or(&[action.clone(), same])
                }
                TermKind::Op(own, sides) if own.name == "=>" => {
                    let yes = Term::new(TermKind::Word("TRUE"), term.span);
                    let arms = [sides[1].clone(), yes].map(|arm| self.todo(What::Term(arm)));
                    self.either(&sides[0], arms)
                }
                TermKind::Quantified {
                    all: false,
                    bounds,
                    body,
                } => {
                    let bounds = bounds.iter().map(|bound| Bound {
                        names: bound.names.clone(),
                        set: bound.set.clone(),
                    });
                    let bounds = Bounds {
                        file: self.writer.file,
                        span: term.span,
                        bounds: bounds.collect(),
                    };
                    let inner = What::Term(body.clone());
                    Ok(Kind::More(vec![
                        self.todo(What::Some(bounds)),
                        self.todo(inner),
                    ]))
                }
                _ if self.is_simple(term) => self.stopped(Stop::Fail(fail)),
                _ => {
                    let help = "write it with `/\\`, `\\/`, `\\E` and `IF`, so that it is clear \
                                which value a variable gets";
                    problem(self.writer.spec, fail.place, fail.message, help)
                }
            },
            Err(stop) => self.stopped(stop),
        }
    }

    /// Whether TLC only computes `term`, and does not look for new values in it.
    fn is_simple(&self, term: &Term) -> bool {
        match &*term.kind {
            TermKind::Op(op, _) => !["/\\", "\\/"].contains(&op.name),
            TermKind::Use { def, .. } => {
                matches!(self.writer.spec.defs[def.at()].body, FlatBody::Standard(_))
            }
            TermKind::Index(..) | TermKind::Field(..) => true,
            _ => false,
        }
    }

    // --- terms without steps ---

    /// `term` without anything about steps, and with the `LET`s that it needs.
    fn part(&mut self, term: &Term) -> Read<Part> {
        // A term without a value may have left some.
        self.used = vec![BTreeSet::new()];
        self.scopes.clear();
        self.homes.clear();
        self.is_maybe = false;
        (self.nested, self.open_defs) = (0, 0);
        let term = self.term(term).inspect_err(|_| self.forget())?;
        // One `LET` for all copies, as they can use each other.
        let mut waiting: Vec<_> = self.used.remove(0).into_iter().collect();
        let mut copies = BTreeMap::new();
        while let Some(copy) = waiting.pop() {
            let (finished, needs) = &self.needs[&copy];
            if copies.insert(*finished, copy).is_none() {
                self.writer.spend(needs.len(), term.span)?;
                waiting.extend(needs);
            }
        }
        let term = let_in(copies.into_values().collect(), term);
        Ok(self.writer.part(&term)?)
    }

    /// `read` with a place for the copies of `defs`, which stand in a `LET` around it.
    fn with_scope<T>(
        &mut self,
        defs: impl IntoIterator<Item = DefId>,
        read: impl FnOnce(&mut Self) -> Read<T>,
    ) -> Read<(T, Vec<DefId>)> {
        let at = self.scopes.len();
        self.homes.extend(defs.into_iter().map(|def| (def, at)));
        self.scopes.push(Vec::new());
        let found = read(self)?;
        let copies = self.scopes.pop().expect("it was added");
        // They have no meaning anywhere else.
        self.copies.retain(|_, copy| !copies.contains(copy));
        Ok((found, copies))
    }

    /// `read` for what TLC may skip.
    fn maybe<T>(&mut self, is_maybe: bool, read: impl FnOnce(&mut Self) -> Read<T>) -> Read<T> {
        let before = self.is_maybe;
        self.is_maybe |= is_maybe;
        let found = read(self)?;
        self.is_maybe = before;
        Ok(found)
    }

    /// Those of `defs` that `body` and `copies` can need. What speaks of steps is written out, but not
    /// in `ENABLED`.
    fn still_used(&mut self, defs: &[DefId], body: &Term, copies: &[DefId]) -> Result<Vec<DefId>> {
        let mut left: Vec<_> = defs.to_vec();
        left.retain(|def| self.writer.is_marked_def(*def));
        if left.is_empty() {
            return Ok(defs.to_vec());
        }
        let mut uses = Uses::default();
        self.writer.uses(body, &mut uses)?;
        let others = defs.iter().filter(|def| !left.contains(def));
        for def in others.chain(copies) {
            self.writer.uses_of(*def, &mut uses)?;
        }
        while let Some(at) = left.iter().position(|def| uses.has(*def)) {
            self.writer.uses_of(left.remove(at), &mut uses)?;
        }
        let is_used = |def: &DefId| !left.contains(def);
        Ok(defs.iter().copied().filter(is_used).collect())
    }

    fn special(&mut self, term: &Term) -> Read<Option<Term>> {
        Ok(Some(match &*term.kind {
            TermKind::Op(own, args) if own.name == "'" => {
                let before = std::mem::replace(&mut self.is_new, true);
                let found = self.term(&args[0]);
                self.is_new = before;
                found?
            }
            TermKind::Op(own, args) if own.name == "UNCHANGED" => {
                let new = self.term(&op("'", vec![args[0].clone()], term.span))?;
                op("=", vec![new, self.term(&args[0])?], term.span)
            }
            TermKind::Action {
                changes,
                action,
                sub,
            } => {
                let same = op("UNCHANGED", vec![sub.clone()], term.span);
                let (word, same) = match changes {
                    false => ("\\/", same),
                    true => ("/\\", op("~", vec![same], term.span)),
                };
                self.term(&op(word, vec![action.clone(), same], term.span))?
            }
            _ => return Ok(None),
        }))
    }

    fn other(&mut self, term: &Term) -> Read<Term> {
        if self.nested == MAX_NESTED {
            return Ok(self.too_deep(term.span)?);
        }
        self.nested += 1;
        let found = self.one(term)?;
        self.nested -= 1;
        Ok(found)
    }

    fn too_deep<T>(&self, span: Span) -> Result<T> {
        let message = "this uses too many definitions inside of each other";
        self.writer.problem(span, message, "make the step simpler")
    }

    /// A term that is no row.
    fn one(&mut self, term: &Term) -> Read<Term> {
        if let Some(found) = self.special(term)? {
            return Ok(found);
        }
        let kind = match &*term.kind {
            TermKind::Symbol(id, _) if self.is_new && self.variables.contains(id) => {
                return self.new_value(term, *id);
            }
            TermKind::Use { def, .. } if self.is_new && self.free.contains_key(def) => {
                return self.new_value(term, self.free[def]);
            }
            // The others that are no row are in `special`.
            TermKind::Op(..) => return self.enabled(term),
            TermKind::Free { .. } => return self.enabled(term),
            TermKind::Use { def, args, .. } => return self.call(term, *def, args),
            TermKind::Lambda(_, body) => {
                if self.writer.is_marked(body)? {
                    let help = "write what it does in the place where it is used";
                    let message = "Qedo cannot import a `LAMBDA` about a step";
                    return Ok(self.writer.problem(term.span, message, help)?);
                }
                self.maybe(true, |steps| term.kind.map(steps))?
            }
            TermKind::Let { defs, body, .. } => {
                let own = defs.iter().copied();
                let (body, copies) = self.with_scope(own, |steps| steps.term(body))?;
                let mut defs = self.still_used(defs, &body, &copies)?;
                defs.extend(copies);
                return Ok(let_in(defs, body));
            }
            TermKind::List { and, items } => {
                let items = items.iter().enumerate();
                let items = items.map(|(at, item)| self.maybe(at > 0, |steps| steps.term(item)));
                TermKind::List {
                    and: *and,
                    items: items.collect::<Read<_>>()?,
                }
            }
            TermKind::If([test, then, other]) => {
                let test = self.term(test)?;
                let arms = |steps: &mut Self| Ok((steps.term(then)?, steps.term(other)?));
                let (then, other) = self.maybe(true, arms)?;
                TermKind::If([test, then, other])
            }
            TermKind::Case { .. }
            | TermKind::Quantified { .. }
            | TermKind::Choose { .. }
            | TermKind::Filter { .. }
            | TermKind::Each { .. }
            | TermKind::Function { .. } => self.maybe(true, |steps| term.kind.map(steps))?,
            kind => kind.map(self)?,
        };
        Ok(Term::new(kind, term.span))
    }

    /// The new value of `term`, which is the variable `id`.
    fn new_value(&mut self, term: &Term, id: SymbolId) -> Read<Term> {
        let kind = match self.known.get(&id) {
            Some(Value::Same) => return Ok(term.clone()),
            Some(Value::Hidden) => {
                self.gave_up = true;
                return Ok(term.clone());
            }
            Some(Value::Name(name)) => TermKind::Local(*name, Vec::new()),
            None => {
                let name = &self.writer.spec.symbols[id.at()].name;
                let dash = if self.is_start { "" } else { "'" };
                let message = format!("`{name}{dash}` has no value here yet");
                return Err(Stop::Fail(Fail {
                    place: self.writer.place(term.span),
                    message,
                    is_maybe: self.is_maybe,
                }));
            }
        };
        Ok(Term::new(kind, term.span))
    }

    /// `ENABLED` is about the state before the step.
    fn enabled(&mut self, term: &Term) -> Read<Term> {
        if !self.is_new {
            return Ok(term.clone());
        }
        let (message, help) = match self.is_start {
            true => (
                "the start cannot say whether a step is possible",
                "`ENABLED` can be in a step or in a rule about all states",
            ),
            false => (
                "Qedo cannot say whether a step is possible in the state after another one",
                "`ENABLED` can only ask about the state before the step here",
            ),
        };
        Ok(self.writer.problem(term.span, message, help)?)
    }

    fn call(&mut self, term: &Term, def: DefId, args: &[Term]) -> Read<Term> {
        if self.writer.is_marked_def(def) {
            if !self.is_call(def, args) {
                let name = &self.writer.spec.defs[def.at()].name;
                let message =
                    format!("Qedo cannot import `{name}` here, which has something about a step");
                let help = "it uses itself, or it is an argument; write what it does in the place \
                            where it is used";
                return Ok(self.writer.problem(term.span, message, help)?);
            }
            return self.written_out(term, def, args);
        }
        let def = match self.is_new && self.reads(def) {
            true => self.copy(def, term.span)?,
            false => def,
        };
        // An operator of TLA+ needs its arguments, and a definition may not use them.
        let is_own = !matches!(self.writer.spec.defs[def.at()].body, FlatBody::Standard(_));
        let args = self.maybe(is_own, |steps| {
            args.iter().map(|arg| steps.term(arg)).collect::<Read<_>>()
        })?;
        Ok(name_of(def, args, term.span))
    }

    /// Counts the definitions that are inside of each other.
    fn in_def<T>(&mut self, span: Span, read: impl FnOnce(&mut Self) -> Read<T>) -> Read<T> {
        if self.open_defs == MAX_DEPTH {
            return Ok(self.too_deep(span)?);
        }
        self.open_defs += 1;
        let found = read(self)?;
        self.open_defs -= 1;
        Ok(found)
    }

    /// A definition with something about a step, with its arguments in it.
    fn written_out(&mut self, term: &Term, def: DefId, args: &[Term]) -> Read<Term> {
        let file = self.writer.file;
        let around = self.writer.lets.len();
        let name = self.writer.spec.defs[def.at()].name.clone();
        let read = |steps: &mut Self, body: &Term| {
            let inner = steps.writer.lets.split_off(around);
            let own: Vec<_> = inner.iter().flat_map(|defs| defs.iter().copied()).collect();
            let (found, copies) = steps.with_scope(own, |steps| steps.term(body))?;
            let outer = std::mem::replace(&mut steps.writer.lets, inner);
            let found = steps.writer.part(&let_in(copies, found));
            steps.writer.lets = outer;
            let found = found?;
            if found.file == file {
                return Ok(found.term);
            }
            // It keeps its file as a definition.
            let def = steps.writer.add_def(Flat {
                name,
                params: Vec::new(),
                body: FlatBody::Term(found.term.clone()),
                recursive: false,
                level: Level::Constant,
                place: Some(found.place()),
                source: Source::Copy(steps.writer.origin(def)),
            });
            Ok(let_in(vec![def], name_of(def, Vec::new(), term.span)))
        };
        self.in_def(term.span, |steps| steps.inside(def, args, term.span, read))
    }

    /// The definition in which each variable has its new value.
    fn copy(&mut self, def: DefId, span: Span) -> Read<DefId> {
        let home = self.homes.get(&def).copied();
        if let Some(copy) = self.copies.get(&def).copied() {
            if home.is_none() {
                self.last_used().insert(copy);
            }
            return Ok(copy);
        }
        let copy = self.writer.copy(def, span)?;
        self.copies.insert(def, copy);
        self.copies.insert(copy, copy);
        self.homes.extend(home.map(|home| (copy, home)));
        self.reads.resize(self.writer.spec.defs.len(), None);
        self.reads[copy.at()] = Some(true);
        let flat = &self.writer.spec.defs[copy.at()];
        let (FlatBody::Term(body), Some(place)) = (&flat.body, flat.place) else {
            unreachable!("only a term reads variables");
        };
        let body = body.clone();
        self.used.push(BTreeSet::new());
        let file = std::mem::replace(&mut self.writer.file, place.file);
        let found = self.in_def(span, |steps| steps.term(&body));
        self.writer.file = file;
        let found = found.map_err(|stop| match stop {
            // It is in another place, so the use is what the message shows.
            Stop::Fail(fail) => Stop::Fail(Fail {
                place: self.writer.place(span),
                ..fail
            }),
            stop => stop,
        })?;
        self.writer.spec.defs[copy.at()].body = FlatBody::Term(found);
        let used = self.used.pop().expect("it was added");
        match home {
            Some(home) => {
                self.scopes[home].push(copy);
                self.last_used().extend(used);
            }
            None => {
                self.needs.insert(copy, (self.needs.len(), used));
                self.last_used().insert(copy);
            }
        }
        Ok(copy)
    }

    fn last_used(&mut self) -> &mut BTreeSet<DefId> {
        self.used.last_mut().expect("the part has one")
    }

    /// Whether `def` reads variables, maybe through others. Each definition is looked at once.
    fn reads(&mut self, def: DefId) -> bool {
        self.reads.resize(self.writer.spec.defs.len(), None);
        let mut used_by: HashMap<DefId, Vec<DefId>> = HashMap::new();
        let mut reading = Vec::new();
        let mut waiting = Vec::new();
        for free in self.free.keys() {
            self.reads[free.at()] = Some(true);
        }
        if self.reads[def.at()].is_none() {
            self.reads[def.at()] = Some(false);
            waiting.push(def);
        }
        while let Some(def) = waiting.pop() {
            let FlatBody::Term(body) = &self.writer.spec.defs[def.at()].body else {
                continue;
            };
            let mut terms = vec![body];
            while let Some(term) = terms.pop() {
                match &*term.kind {
                    TermKind::Symbol(id, _) if self.variables.contains(id) => reading.push(def),
                    TermKind::Use { def: other, .. } => match self.reads[other.at()] {
                        Some(true) => reading.push(def),
                        known => {
                            if known.is_none() {
                                self.reads[other.at()] = Some(false);
                                waiting.push(*other);
                            }
                            used_by.entry(*other).or_default().push(def);
                        }
                    },
                    _ => {}
                }
                terms.extend(term.kind.inside());
            }
        }
        while let Some(def) = reading.pop() {
            self.reads[def.at()] = Some(true);
            reading.extend(used_by.remove(&def).unwrap_or_default());
        }
        self.reads[def.at()] == Some(true)
    }
}

impl Change for Steps<'_> {
    type Error = Stop;

    fn term(&mut self, term: &Term) -> Read<Term> {
        // The others need more than their operands.
        let is_plain = |op: &str| !["'", "UNCHANGED", "ENABLED"].contains(&op);
        let mut done: Vec<Term> = Vec::new();
        let row = term.row_with(&is_plain);
        // Of `a /\ b`, TLC may need only the first.
        let is_choice = row.iter().any(|part| {
            matches!(&*part.kind, TermKind::Op(op, _) if ["/\\", "\\/", "=>"].contains(&op.name))
        });
        let first = row.len() - 1;
        for (at, part) in row.into_iter().enumerate().rev() {
            self.writer.spend(1, term.span)?;
            let is_maybe = is_choice && at < first;
            let kind = match &*part.kind {
                TermKind::Op(op, operands) if is_plain(op.name) => {
                    let operands = done.split_off(done.len() - operands.len());
                    TermKind::Op(op, operands)
                }
                TermKind::Index(_, args) => {
                    let base = done.pop().expect("a row has the base first");
                    let args = self.maybe(is_maybe, |steps| {
                        args.iter().map(|arg| steps.term(arg)).collect::<Read<_>>()
                    })?;
                    TermKind::Index(base, args)
                }
                TermKind::Field(_, name) => {
                    let base = done.pop().expect("a row has the base first");
                    TermKind::Field(base, name.clone())
                }
                _ => {
                    done.push(self.maybe(is_maybe, |steps| steps.other(part))?);
                    continue;
                }
            };
            done.push(Term::new(kind, part.span));
        }
        Ok(done.pop().expect("a row has a term"))
    }

    fn bind(&mut self, name: LocalId) -> Read<LocalId> {
        Ok(name)
    }
}

impl Body {
    /// Whether TLC stops at the end of this.
    fn is_mistake(&self) -> bool {
        matches!(self.items.last(), Some(Item::Fail(..)))
    }
}

impl New {
    /// Whether this gives a value to `id`.
    fn has(&self, id: SymbolId) -> bool {
        let inside = |body: &Body| body.changes.iter().any(|change| change.has(id));
        match self {
            New::Value(own, _) => *own == id,
            New::If(one) => inside(&one.then) || inside(&one.other),
        }
    }
}

/// All terms of `body`, without the changes that `skip` says.
fn terms<'a>(body: &'a Body, skip: &dyn Fn(SymbolId, &Part) -> bool) -> Vec<&'a Term> {
    let mut all = Vec::new();
    for item in &body.items {
        match item {
            Item::Some(bounds) => all.extend(bounds.bounds.iter().map(|bound| &bound.set)),
            Item::When(part) => all.push(&part.term),
            Item::Fail(..) => {}
        }
    }
    for change in &body.changes {
        match change {
            New::Value(id, value) if skip(*id, value) => {}
            New::Value(_, value) => all.push(&value.term),
            New::If(one) => {
                all.push(&one.test.term);
                all.extend(terms(&one.then, &|_, _| false));
                all.extend(terms(&one.other, &|_, _| false));
            }
        }
    }
    all
}

/// The name that `term` is.
fn own_name(term: &Term) -> Option<LocalId> {
    match &*term.kind {
        TermKind::Local(name, _) => Some(*name),
        _ => None,
    }
}

pub fn let_in(defs: Vec<DefId>, body: Term) -> Term {
    if defs.is_empty() {
        return body;
    }
    let span = body.span;
    let kind = TermKind::Let {
        defs: defs.into(),
        instances: Rc::from([]),
        body,
    };
    Term::new(kind, span)
}

pub fn name_of(def: DefId, args: Vec<Term>, span: Span) -> Term {
    let path = Vec::new();
    Term::new(TermKind::Use { path, def, args }, span)
}

pub fn op(name: &str, operands: Vec<Term>, span: Span) -> Term {
    let op = OPS.iter().find(|op| op.name == name);
    Term::new(TermKind::Op(op.expect("it is there"), operands), span)
}

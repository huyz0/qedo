//! Finds which definitions are constant, speak of a state, of a step, or of a whole behaviour, and
//! refuses the places where such a thing makes no sense, such as `x''`.
//!
//! The level of a definition depends on that of its arguments. So each definition is looked at with
//! each kind of arguments that something gives it, and again when something that it uses turns out
//! to have a higher level. Nothing here gets lower with a higher argument, so this ends, also for
//! definitions that use themselves.
//!
//! The level of a term is always the highest one of its parts, or depends only on that. So with
//! several arguments that are not constant, it is the highest one of those with only one of them,
//! and if something is wrong, it is wrong with one of them already. This keeps the number of cases
//! small. Only operators that are arguments have to be looked at together with others.

use super::*;
use crate::ops::Op;
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap, HashSet};

/// The terms to look at, each as often as needed.
const MAX_WORK: usize = 5_000_000;

/// The arguments of an operator that is an argument itself are looked at one by one up to this
/// number of them, else all together. So the time does not grow with the square of the number.
const MAX_ROWS: usize = 8;

const ALL: [Level; 4] = [Level::Constant, Level::State, Level::Step, Level::Behavior];

/// What an argument is.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct Shape {
    /// The level. For an operator that is with constant arguments.
    level: Level,
    /// For each argument of an operator, the level of the result for each level of that argument.
    /// `None` where that cannot be. If there are more than [`MAX_ROWS`], one row is for all.
    args: Vec<[Option<Level>; 4]>,
}

impl Shape {
    fn value(level: Level) -> Shape {
        Shape {
            level,
            args: Vec::new(),
        }
    }

    /// A constant operator.
    fn constant(takes: usize) -> Shape {
        Shape {
            level: Level::Constant,
            args: vec![ALL.map(Some); rows(takes)],
        }
    }

    /// The level of the result if the argument `at` has this level.
    fn result(&self, at: usize, level: Level) -> Option<Level> {
        self.args[at.min(self.args.len() - 1)][level as usize]
    }
}

/// How many rows the shape of an operator has.
fn rows(takes: usize) -> usize {
    match takes > MAX_ROWS {
        true => 1,
        false => takes,
    }
}

/// A name and what it is.
type Named = (LocalId, Shape);

/// The values that are not constant.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Values {
    /// None is.
    Constant,
    /// The value of this name.
    One(LocalId, Level),
    /// All parameters.
    All(Level),
}

/// What has parameters and a body.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum What {
    Def(DefId),
    /// A place in [`Levels::lambdas`].
    Lambda(usize),
}

/// A definition or a `LAMBDA`, and what its parameters and the names around it are.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Key {
    what: What,
    /// The operators that are not constant, in order.
    operators: Rc<[Named]>,
    values: Values,
}

impl Key {
    fn is_constant(&self) -> bool {
        self.operators.is_empty() && self.values == Values::Constant
    }
}

/// Something at a place where its level is too high. Most of these only say that an argument cannot
/// have some level, so there is no message yet.
#[derive(Clone, Copy)]
struct Wrong {
    file: FileId,
    span: Span,
    level: Level,
    role: Role,
}

/// What something cannot be because of its level.
#[derive(Clone, Copy)]
enum Role {
    Value,
    /// `A` in `[A]_v`
    Step,
    /// `v` in `[A]_v`
    Sub,
    Operand(&'static Op),
    Argument(Of),
    Assumed,
}

/// Whose argument.
#[derive(Clone, Copy)]
enum Of {
    /// The place is where it uses the argument.
    Def(DefId, FileId, Span),
    Local(LocalId),
    /// This is not in a message: only an argument itself is used without its arguments.
    Unknown,
}

#[derive(Default)]
struct Case {
    level: Level,
    wrong: Option<Wrong>,
    /// What to look at again when this changes.
    used_by: HashSet<usize>,
    is_waiting: bool,
}

/// The parameters and the body of a `LAMBDA`.
#[derive(Clone, Copy)]
struct Lambda<'a> {
    names: &'a [LocalId],
    body: &'a Term,
    file: FileId,
    /// See [`Levels::ranks`].
    rank: usize,
}

/// When a case is looked at: those with a lower one come first. It is the rank of the definition,
/// then the last `LAMBDA` first, as it can be inside of others, and then the number of the case.
type Turn = (usize, Reverse<usize>, usize);

/// Finds the level of any term with the names of a flat model.
pub struct Levels<'a> {
    spec: &'a Spec,
    in_let: HashSet<DefId>,
    lambdas: Vec<Lambda<'a>>,
    lambda_ids: HashMap<*const TermKind, usize>,
    ids: HashMap<Rc<Key>, usize>,
    keys: Vec<Rc<Key>>,
    cases: Vec<Case>,
    waiting: BinaryHeap<Reverse<Turn>>,
    /// The place of each definition in an order where those that others use come first. So most
    /// cases have to be looked at only once or twice.
    ranks: Vec<usize>,
    left: usize,
    // Of the case that is looked at:
    case: usize,
    file: FileId,
    rank: usize,
    /// The names that are not constant, in order.
    names: Vec<Named>,
    /// Whether something that was used has a case that comes before and is not finished.
    is_early: bool,
    /// Whether calls were left out because of that.
    is_partial: bool,
}

/// The argument that is wrong, if it is one, and what is wrong inside.
type Blame = (Option<usize>, Wrong);

type Found<T> = std::result::Result<T, Wrong>;

/// Fills in [`Flat::level`].
pub fn find(spec: &mut Spec) -> Result<()> {
    let mut levels = Levels::new(spec);
    let ids = 0..spec.defs.len() as u32;
    let plain: Vec<_> = ids.map(|id| levels.plain(What::Def(DefId(id)))).collect();
    levels.work()?;
    let levels: Vec<_> = plain.iter().map(|id| levels.cases[*id].level).collect();
    for (def, level) in spec.defs.iter_mut().zip(levels) {
        def.level = level;
    }
    Ok(())
}

/// Refuses rules of the `.cfg` file whose definitions have a level that they cannot have.
/// `replacements` has what stands for the constants without parameters that the file replaces.
pub fn check(spec: &Spec, replacements: &[Rule], config: &File) -> Result<()> {
    use Level::{Constant, State, Step};
    let level = |rule: &Rule| spec.defs[rule.def.at()].level;
    let refuse = |rule: &Rule, help: &str| {
        let (name, other) = (&rule.name, &spec.defs[rule.def.at()].name);
        // The file may say `V <- W`.
        let name = match name == other {
            true => format!("`{name}`"),
            false => format!("`{name}`, which is `{other}`,"),
        };
        let message = format!("{name} is {}", level(rule).words());
        wrong_config(config, rule.span, message, help)
    };
    for rule in replacements {
        if level(rule) > Constant {
            return refuse(rule, "only something constant can stand for a constant");
        }
    }
    for id in &spec.assumes {
        let def = &spec.defs[id.at()];
        if let (true, FlatBody::Term(body), Some(place)) =
            (def.level > Constant, &def.body, def.place)
        {
            let wrong = Wrong {
                file: place.file,
                span: body.span,
                level: def.level,
                role: Role::Assumed,
            };
            return Err(Box::new(problem(spec, wrong)));
        }
    }
    let (mut inits, mut nexts, mut specifications) = (None, None, None);
    match &spec.behavior {
        Behavior::None => {}
        Behavior::Specification(rule) => specifications = Some(rule),
        Behavior::InitNext(init, next) => (inits, nexts) = (Some(init), Some(next)),
    }
    let one_state = "this has to speak of one state, without `'` and `[]`";
    let one_step = "this has to speak of one step, without `[]` and fairness";
    let constant = "this may use constants only";
    let property = "for something about every step, write `[][…]_v` with the variables `v`";
    let specification = "this needs a formula such as `Init /\\ [][Next]_v`";
    let some = |rule: Option<&'_ Rule>| rule.into_iter().cloned().collect::<Vec<_>>();
    for (rules, most, help) in [
        (some(inits), State, one_state),
        (some(nexts), Step, one_step),
        (spec.invariants.clone(), State, one_state),
        (spec.constraints.clone(), State, one_state),
        (spec.action_constraints.clone(), Step, one_step),
        (some(spec.view.as_ref()), State, one_state),
        (some(spec.alias.as_ref()), Step, one_step),
        (some(spec.symmetry.as_ref()), Constant, constant),
        (spec.postconditions.clone(), Constant, constant),
    ] {
        if let Some(rule) = rules.iter().find(|rule| level(rule) > most) {
            return refuse(rule, help);
        }
    }
    let properties = spec.properties.iter().map(|rule| (rule, property));
    let all = specifications.map(|rule| (rule, specification));
    for (rule, help) in all.into_iter().chain(properties) {
        if level(rule) == Step {
            return refuse(rule, help);
        }
    }
    Ok(())
}

fn problem(spec: &Spec, wrong: Wrong) -> Problem {
    let words = wrong.level.words();
    let mut help = wrong.level.signs().to_string();
    let message = match wrong.role {
        Role::Value => format!("{words} cannot be part of a value"),
        Role::Step => format!("{words} cannot be the step"),
        Role::Sub => format!("{words} cannot stand after the `_`"),
        Role::Operand(Op { name: "'", .. }) if wrong.level == Level::Step => {
            "this speaks of the next state already".to_string()
        }
        Role::Operand(op) => format!("{words} cannot be an operand of `{}`", op.name),
        Role::Argument(of) => {
            let name = match of {
                Of::Def(def, file, span) => {
                    let file = &spec.files[file.at()];
                    let line = file.text[..span.start as usize].matches('\n').count() + 1;
                    let place = format!("line {line} of `{}.tla`", file.name);
                    help = format!("{place} uses it where that is not possible");
                    &*spec.defs[def.at()].name
                }
                Of::Local(id) => &*spec.locals[id.at()].name,
                Of::Unknown => "",
            };
            format!("{words} cannot be an argument of `{name}`")
        }
        Role::Assumed => {
            help =
                "an `ASSUME` is about constants, also when the `.cfg` file replaces a name in it"
                    .to_string();
            format!("{words} cannot be assumed")
        }
    };
    problem_at(spec, wrong.file, wrong.span, message, &help)
}

fn problem_at(spec: &Spec, file: FileId, span: Span, message: String, help: &str) -> Problem {
    let file = &spec.files[file.at()];
    Problem {
        file: format!("{}.tla", file.name),
        text: file.text.clone(),
        diagnostic: Diagnostic::error(span, message).with_help(help),
    }
}

impl<'a> Levels<'a> {
    pub fn new(spec: &'a Spec) -> Levels<'a> {
        let mut in_let = HashSet::new();
        for def in &spec.defs {
            let mut waiting = Vec::new();
            if let FlatBody::Term(term) = &def.body {
                waiting.push(term);
            }
            while let Some(term) = waiting.pop() {
                if let TermKind::Let { defs, .. } = &*term.kind {
                    in_let.extend(defs.iter().copied());
                }
                waiting.extend(term.kind.inside());
            }
        }
        let mut ranks = vec![0; spec.defs.len()];
        for (rank, id) in cycles::order(&spec.defs).into_iter().enumerate() {
            ranks[id] = rank;
        }
        Levels::with(spec, in_let, ranks)
    }

    fn with(spec: &'a Spec, in_let: HashSet<DefId>, ranks: Vec<usize>) -> Levels<'a> {
        Levels {
            spec,
            in_let,
            ranks,
            lambdas: Vec::new(),
            lambda_ids: HashMap::new(),
            ids: HashMap::new(),
            keys: Vec::new(),
            cases: Vec::new(),
            waiting: BinaryHeap::new(),
            left: MAX_WORK,
            case: 0,
            file: FileId::default(),
            rank: 0,
            names: Vec::new(),
            is_early: false,
            is_partial: false,
        }
    }

    /// The level of `term`, with constants for the parameters and bound names that are around it, and
    /// for the arguments of an operator. `None` if something in it is not allowed there, or if there
    /// are too many cases. That does not happen for the terms of [`Spec::defs`].
    pub fn level(&mut self, term: &'a Term) -> Option<Level> {
        self.left = MAX_WORK;
        self.rank = self.ranks.len();
        let lambda = match &*term.kind {
            TermKind::Lambda(names, body) => self.lambda(term, names, body),
            _ => self.lambda(term, &[], term),
        };
        let case = self.plain(What::Lambda(lambda));
        if self.work().is_err() {
            // Some cases are not finished.
            let (in_let, ranks) = (&mut self.in_let, &mut self.ranks);
            *self = Levels::with(self.spec, std::mem::take(in_let), std::mem::take(ranks));
            return None;
        }
        let case = &self.cases[case];
        case.wrong.is_none().then_some(case.level)
    }

    /// The case where all is constant.
    fn plain(&mut self, what: What) -> usize {
        self.id(Key {
            what,
            operators: Rc::new([]),
            values: Values::Constant,
        })
    }

    fn id(&mut self, key: Key) -> usize {
        if let Some(id) = self.ids.get(&key) {
            return *id;
        }
        let id = self.keys.len();
        let key = Rc::new(key);
        self.ids.insert(key.clone(), id);
        self.keys.push(key);
        self.cases.push(Case::default());
        self.wait(id);
        id
    }

    fn wait(&mut self, id: usize) {
        if !std::mem::replace(&mut self.cases[id].is_waiting, true) {
            self.waiting.push(Reverse(self.turn(id)));
        }
    }

    fn turn(&self, id: usize) -> Turn {
        match self.keys[id].what {
            What::Def(def) => (self.ranks[def.at()], Reverse(0), id),
            What::Lambda(at) => (self.lambdas[at].rank, Reverse(at + 1), id),
        }
    }

    fn work(&mut self) -> Result<()> {
        while let Some(Reverse((_, _, id))) = self.waiting.pop() {
            self.cases[id].is_waiting = false;
            if self.cases[id].wrong.is_some() {
                continue;
            }
            let key = self.keys[id].clone();
            let Some(Lambda {
                names,
                body,
                file,
                rank,
            }) = self.parts(key.what)
            else {
                continue;
            };
            self.case = id;
            self.file = file;
            self.rank = rank;
            self.names = key.operators.to_vec();
            match key.values {
                Values::Constant => {}
                Values::One(name, level) => self.names.push((name, Shape::value(level))),
                Values::All(level) => {
                    let all = names.iter().map(|name| (*name, Shape::value(level)));
                    self.names.extend(all);
                }
            }
            self.names.sort_unstable_by_key(|(name, _)| *name);
            (self.is_early, self.is_partial) = (false, false);
            let found = self.level_of(body);
            if self.left == 0 {
                let message = "this model is too large for Qedo".to_string();
                let help = "very many ways to use its definitions would have to be checked";
                let problem = problem_at(self.spec, file, body.span, message, help);
                return Err(Box::new(problem));
            }
            // What is wrong can still depend on cases that come before.
            let next = self.waiting.peek();
            let is_early = next.is_some_and(|Reverse(next)| *next < self.turn(id));
            if self.is_partial || found.is_err() && is_early {
                self.wait(id);
                continue;
            }
            let case = &mut self.cases[id];
            match found {
                Ok(level) if level <= case.level => continue,
                Ok(level) => case.level = level,
                Err(wrong) if key.is_constant() && matches!(key.what, What::Def(_)) => {
                    return Err(Box::new(problem(self.spec, wrong)));
                }
                Err(wrong) => case.wrong = Some(wrong),
            }
            let mut used_by: Vec<_> = case.used_by.iter().copied().collect();
            used_by.sort_unstable();
            for id in used_by {
                self.wait(id);
            }
        }
        Ok(())
    }

    /// `None` for what has no body.
    fn parts(&self, what: What) -> Option<Lambda<'a>> {
        let def = match what {
            What::Lambda(at) => return Some(self.lambdas[at]),
            What::Def(def) => &self.spec.defs[def.at()],
        };
        match &def.body {
            FlatBody::Term(body) => Some(Lambda {
                names: &def.params,
                body,
                file: def.place.expect("a term has a place").file,
                rank: match what {
                    What::Def(def) => self.ranks[def.at()],
                    What::Lambda(_) => unreachable!("see above"),
                },
            }),
            _ => None,
        }
    }

    /// How many arguments a parameter takes.
    fn takes(&self, id: LocalId) -> usize {
        self.spec.locals[id.at()].args
    }

    fn shape_of(&self, id: LocalId) -> Shape {
        match self.names.binary_search_by_key(&id, |(name, _)| *name) {
            Ok(at) => self.names[at].1.clone(),
            Err(_) => Shape::constant(self.takes(id)),
        }
    }

    /// The level of `what` with these arguments, each with its place. Others are constant. All
    /// values may have a level instead.
    fn result(
        &mut self,
        what: What,
        args: &[(usize, Shape)],
        all: Level,
    ) -> std::result::Result<Level, Blame> {
        let own = self.parts(what).expect("this has a body").names;
        let sees_names = match what {
            What::Def(def) => self.in_let.contains(&def),
            What::Lambda(_) => true,
        };
        let args = args.iter().map(|(at, shape)| (Some(*at), own[*at], shape));
        let mut given: Vec<_> = args.collect();
        // Not the parameters of a use of `what` around this one.
        let around = self.names.iter().filter(|(name, _)| !own.contains(name));
        if sees_names {
            given.extend(around.map(|(name, shape)| (None, *name, shape)));
        }
        // Constant ones would only make more cases.
        given.retain(|(_, _, shape)| **shape != Shape::constant(shape.args.len()));
        let mut operators = Vec::new();
        let mut values = Vec::new();
        for (at, name, shape) in given {
            match shape.args.is_empty() {
                true => values.push((at, Values::One(name, shape.level))),
                false => operators.push((at, (name, shape.clone()))),
            }
        }
        if all > Level::Constant {
            values.push((None, Values::All(all)));
        }
        operators.sort_unstable_by_key(|(_, (name, _))| *name);
        let named: Rc<[Named]> = operators.iter().map(|(_, named)| named.clone()).collect();
        let cost = (values.len() + 1) * (named.len() + 1);
        self.left = self.left.saturating_sub(cost);
        let mut level = match self.one(what, &named, Values::Constant) {
            Ok(level) => level,
            Err(wrong) => return Err(self.blame(what, &operators, wrong)),
        };
        for (at, values) in values {
            let one = self.one(what, &named, values);
            level = level.max(one.map_err(|wrong| (at, wrong))?);
        }
        Ok(level)
    }

    /// The level that is known so far. The case that is looked at will be looked at again when it
    /// changes.
    fn one(&mut self, what: What, operators: &Rc<[Named]>, values: Values) -> Found<Level> {
        let id = self.id(Key {
            what,
            operators: operators.clone(),
            values,
        });
        if self.cases[id].is_waiting && self.turn(id) < self.turn(self.case) {
            self.is_early = true;
        }
        let case = &mut self.cases[id];
        case.used_by.insert(self.case);
        case.wrong.map_or(Ok(case.level), Err)
    }

    /// Which of the operators is the reason for `wrong`: one that is wrong alone, else most likely
    /// one with the highest level.
    fn blame(&mut self, what: What, operators: &[(Option<usize>, Named)], wrong: Wrong) -> Blame {
        self.left = self.left.saturating_sub(operators.len());
        for (at, named) in operators {
            if let Err(wrong) = self.one(what, &[named.clone()].into(), Values::Constant) {
                return (*at, wrong);
            }
        }
        let highest = operators.iter().max_by_key(|(_, (_, shape))| shape.level);
        (highest.and_then(|(at, _)| *at), wrong)
    }

    // --- terms ---

    fn wrong(&self, term: &Term, level: Level, role: Role) -> Wrong {
        Wrong {
            file: self.file,
            span: term.span,
            level,
            role,
        }
    }

    /// The level of `term`, which may have at most the level `most`.
    fn at_most(&mut self, most: Level, role: Role, term: &'a Term) -> Found<Level> {
        let level = self.level_of(term)?;
        self.is_at_most(most, role, term, level)
    }

    fn is_at_most(&self, most: Level, role: Role, term: &Term, level: Level) -> Found<Level> {
        match level <= most {
            true => Ok(level),
            false => Err(self.wrong(term, level, role)),
        }
    }

    fn is_value(&self, term: &Term, level: Level) -> Found<Level> {
        self.is_at_most(Level::Step, Role::Value, term, level)
    }

    /// The highest level of `terms`, which are values.
    fn values(&mut self, terms: impl IntoIterator<Item = &'a Term>) -> Found<Level> {
        let mut level = Level::Constant;
        for term in terms {
            let own = self.level_of(term)?;
            level = level.max(self.is_value(term, own)?);
        }
        Ok(level)
    }

    /// The highest level of `terms`.
    fn formulas(&mut self, terms: impl IntoIterator<Item = &'a Term>) -> Found<Level> {
        let mut level = Level::Constant;
        for term in terms {
            level = level.max(self.level_of(term)?);
        }
        Ok(level)
    }

    fn level_of(&mut self, term: &'a Term) -> Found<Level> {
        let mut done = Vec::new();
        for part in row(term).into_iter().rev() {
            if self.left == 0 {
                // This ends the work, see there.
                return Err(self.wrong(part, Level::Constant, Role::Value));
            }
            self.left -= 1;
            let level = match &*part.kind {
                TermKind::Op(op, args) => {
                    let levels = done.split_off(done.len() - args.len());
                    self.op(op, args, &levels)?
                }
                TermKind::Index(base, args) => {
                    let level = done.pop().expect("a row has the base first");
                    self.is_value(base, level)?.max(self.values(args)?)
                }
                TermKind::Field(base, _) => {
                    let level = done.pop().expect("a row has the base first");
                    self.is_value(base, level)?
                }
                TermKind::Free { .. } => done.pop().expect("a row has the body first"),
                _ => self.other(part)?,
            };
            done.push(level);
        }
        Ok(done.pop().expect("a row has a term"))
    }

    /// The level of a term that is no row.
    fn other(&mut self, term: &'a Term) -> Found<Level> {
        match &*term.kind {
            TermKind::Number(_) | TermKind::String(_) | TermKind::Word(_) => Ok(Level::Constant),
            TermKind::Symbol(id, args) => match self.spec.symbols[id.at()].variable {
                true => Ok(Level::State),
                false => self.formulas(args),
            },
            TermKind::Local(id, args) => {
                let shape = self.shape_of(*id);
                let mut level = shape.level;
                for (at, arg) in args.iter().enumerate() {
                    let own = self.level_of(arg)?;
                    level = level.max(match shape.result(at, own) {
                        Some(level) => level,
                        None => {
                            let role = Role::Argument(Of::Local(*id));
                            return Err(self.wrong(arg, own, role));
                        }
                    });
                }
                Ok(level)
            }
            TermKind::Use { def, args, .. } => self.call(*def, args),
            TermKind::Lambda(..) => unreachable!("only an argument is a `LAMBDA`"),
            TermKind::Op(..)
            | TermKind::Index(..)
            | TermKind::Field(..)
            | TermKind::Free { .. } => unreachable!("this is a row"),
            TermKind::List { items, .. } => self.formulas(items),
            TermKind::If(parts) => self.formulas(parts),
            TermKind::Case { arms, other } => {
                let arms = arms.iter().flat_map(|(test, value)| [test, value]);
                self.formulas(arms.chain(other))
            }
            // Its definitions are looked at where something uses them, and once with constants. So a
            // mistake that needs an argument is not found in one that nothing uses.
            TermKind::Let { body, .. } => self.level_of(body),
            TermKind::Quantified { bounds, body, .. }
            | TermKind::Function {
                bounds,
                value: body,
                ..
            } => {
                let sets = self.values(bounds.iter().map(|bound| &bound.set))?;
                Ok(sets.max(self.level_of(body)?))
            }
            TermKind::Unbounded {
                temporal: true,
                body,
                ..
            } => {
                self.level_of(body)?;
                Ok(Level::Behavior)
            }
            TermKind::Unbounded { body, .. } => self.level_of(body),
            TermKind::Record(fields) => self.formulas(fields.iter().map(|(_, value)| value)),
            TermKind::Except { base, changes } => {
                let base = self.values([base])?;
                let mut level = base;
                for change in changes {
                    let mut old = base;
                    for step in &change.path {
                        if let Step::Index(args) = step {
                            old = old.max(self.values(args)?);
                        }
                    }
                    let before = self.names.clone();
                    self.names.push((change.old, Shape::value(old)));
                    self.names.sort_unstable_by_key(|(name, _)| *name);
                    let value = self.level_of(&change.value);
                    self.names = before;
                    let value = value?;
                    self.is_value(&change.value, value)?;
                    level = level.max(old).max(value);
                }
                Ok(level)
            }
            TermKind::Action { action, sub, .. } => {
                self.at_most(Level::Step, Role::Step, action)?;
                self.at_most(Level::State, Role::Sub, sub)?;
                Ok(Level::Step)
            }
            TermKind::Fair { action, sub, .. } => {
                self.at_most(Level::Step, Role::Step, action)?;
                self.at_most(Level::State, Role::Sub, sub)?;
                Ok(Level::Behavior)
            }
            TermKind::Product(_)
            | TermKind::Choose { .. }
            | TermKind::Set(_)
            | TermKind::Filter { .. }
            | TermKind::Each { .. }
            | TermKind::Tuple(_)
            | TermKind::Functions(..)
            | TermKind::Records(_) => self.values(term.kind.inside()),
        }
    }

    fn op(&self, op: &'static Op, args: &[Term], levels: &[Level]) -> Found<Level> {
        let level = levels.iter().copied().max().unwrap_or_default();
        let (most, result) = of_op(op, level);
        for (arg, level) in args.iter().zip(levels) {
            self.is_at_most(most, Role::Operand(op), arg, *level)?;
        }
        Ok(result)
    }

    fn call(&mut self, def: DefId, args: &'a [Term]) -> Found<Level> {
        let flat = &self.spec.defs[def.at()];
        let mut shapes = Vec::new();
        match &flat.body {
            FlatBody::Given(_) => return self.values(args),
            FlatBody::Standard(takes) => {
                let mut level = Level::Constant;
                for (arg, takes) in args.iter().zip(*takes) {
                    let own = self.shape(arg, *takes)?.level;
                    level = level.max(self.is_value(arg, own)?);
                }
                return Ok(level);
            }
            FlatBody::Term(_) => {
                let before = std::mem::take(&mut self.is_early);
                for (at, (arg, name)) in args.iter().zip(&flat.params).enumerate() {
                    shapes.push((at, self.shape(arg, self.takes(*name))?));
                }
                // Operators that are not finished would only make cases that nothing needs later.
                if self.is_early && shapes.iter().any(|(_, shape)| !shape.args.is_empty()) {
                    self.is_partial = true;
                    return Ok(Level::Constant);
                }
                self.is_early |= before;
            }
        }
        let result = self.result(What::Def(def), &shapes, Level::Constant);
        result.map_err(|(at, wrong)| {
            let shape = shapes.iter().find(|(own, _)| Some(*own) == at);
            let Some((at, shape)) = shape else {
                return wrong;
            };
            let of = Of::Def(def, wrong.file, wrong.span);
            self.wrong(&args[*at], shape.level, Role::Argument(of))
        })
    }

    /// What the argument `term` for a parameter with `takes` arguments is.
    fn shape(&mut self, term: &'a Term, takes: usize) -> Found<Shape> {
        match takes {
            0 => Ok(Shape::value(self.level_of(term)?)),
            _ => self.operator(term, takes),
        }
    }

    /// The shape of an operator that is an argument: a name without arguments, or a `LAMBDA`.
    fn operator(&mut self, term: &'a Term, takes: usize) -> Found<Shape> {
        let level = self.apply(term, None, Level::Constant)?;
        let mut shape = Shape {
            level,
            args: Vec::new(),
        };
        for at in 0..rows(takes) {
            let mut row = [Some(level); 4];
            for own in &ALL[1..] {
                let at = (rows(takes) == takes).then_some(at);
                row[*own as usize] = self.apply(term, at, *own).ok();
            }
            shape.args.push(row);
        }
        Ok(shape)
    }

    /// The level of the operator `term` where the argument `at` has the level `own` and others are
    /// constant, or all have it.
    fn apply(&mut self, term: &'a Term, at: Option<usize>, own: Level) -> Found<Level> {
        let unknown = self.wrong(term, own, Role::Argument(Of::Unknown));
        let what = match &*term.kind {
            TermKind::Lambda(names, body) => What::Lambda(self.lambda(term, names, body)),
            TermKind::Use { def, .. } => match &self.spec.defs[def.at()].body {
                FlatBody::Term(_) => What::Def(*def),
                _ if own == Level::Behavior => return Err(unknown),
                _ => return Ok(own),
            },
            TermKind::Local(id, _) => {
                let shape = self.shape_of(*id);
                let result = match at {
                    Some(at) => shape.result(at, own),
                    None => shape.args.iter().try_fold(shape.level, |highest, row| {
                        row[own as usize].map(|level| level.max(highest))
                    }),
                };
                return result.ok_or(unknown);
            }
            TermKind::Op(op, _) => {
                let (most, result) = of_op(op, own);
                return if own <= most {
                    Ok(result)
                } else {
                    Err(unknown)
                };
            }
            TermKind::Symbol(..) => return Ok(own),
            _ => unreachable!("this is no operator"),
        };
        let result = match at {
            Some(at) => self.result(what, &[(at, Shape::value(own))], Level::Constant),
            None => self.result(what, &[], own),
        };
        result.map_err(|(_, wrong)| wrong)
    }

    fn lambda(&mut self, term: &'a Term, names: &'a [LocalId], body: &'a Term) -> usize {
        let next = self.lambdas.len();
        let id = *self
            .lambda_ids
            .entry(Rc::as_ptr(&term.kind))
            .or_insert(next);
        if id == next {
            self.lambdas.push(Lambda {
                names,
                body,
                file: self.file,
                rank: self.rank,
            });
        }
        id
    }
}

/// The highest level that operands of `op` may have, and the level of the result if `level` is that
/// of the highest operand.
fn of_op(op: &Op, level: Level) -> (Level, Level) {
    match op.name {
        "'" | "UNCHANGED" => (Level::State, Level::Step),
        "ENABLED" => (Level::Step, Level::State),
        "[]" | "<>" | "~>" | "-+->" => (Level::Behavior, Level::Behavior),
        "~" | "/\\" | "\\/" | "=>" | "<=>" => (Level::Behavior, level),
        _ => (Level::Step, level),
    }
}

/// As [`Term::row`], but goes on inside of [`TermKind::Free`].
fn row(term: &Term) -> Vec<&Term> {
    let mut row = Vec::new();
    let mut waiting = vec![term];
    while let Some(term) = waiting.pop() {
        row.push(term);
        match &*term.kind {
            TermKind::Op(_, operands) => waiting.extend(operands),
            TermKind::Index(inner, _)
            | TermKind::Field(inner, _)
            | TermKind::Free { body: inner, .. } => waiting.push(inner),
            _ => {}
        }
    }
    row
}

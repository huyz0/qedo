//! The questions a proof asks a solver, and what the answers mean.

use crate::data::{Example, Named};
use crate::division;
use crate::example;
use crate::expr::{sort, Cx, Duty, Env, State, Total, Values, R};
use crate::model::{Model, Name, Stop};
use crate::smt;
use crate::step::{Path, System};
use crate::value::Ty;
use qedo_core::ast::{BinaryOp, Expr, ExprKind as E, QuantKind, TypeDef, TypeExpr, UnaryOp as U};
use qedo_core::Span;
use std::collections::{BTreeMap, BTreeSet};
use web_time::{Duration, Instant};

/// What a solver says about one script.
#[derive(Clone, Debug, PartialEq)]
pub enum Answer {
    Unsat,
    /// Satisfiable, with the value of each term the script asks for.
    Sat(String),
    /// Undecided, with the reason.
    Unknown(String),
}

#[derive(Clone, Debug)]
pub struct Limits {
    /// The largest value of a constant in the search for an example.
    pub size: i64,
    /// Values of constants to search too, such as those that `check:` names.
    pub named: Vec<BTreeMap<String, i64>>,
    /// Once choosing from `named` and writing the questions about examples have
    /// taken this long together, the rest of `named` is left out.
    pub writing: Duration,
    /// A question about an example with more bytes than this stays without an
    /// answer. The solver has no time limit while it reads one.
    pub text: usize,
    /// How long the solver looks for an answer to one question. `ask` sees to
    /// that. Here it only says whether a first try can be shorter.
    pub question: Duration,
    /// Asks about each rule whether it holds at the start, and whether steps keep
    /// it if all rules about single states hold before them, also those that are
    /// not proved. So the rules are proved only if the report says that of every
    /// one of them. A rule that is skipped does not help the others. Nothing is
    /// said about errors in steps and about steps that are always possible.
    pub together: Option<Together>,
}

/// Which rules a question about all of them together is about, by name.
#[derive(Clone, Debug, Default)]
pub struct Together {
    /// Rules that are left out, so the others cannot need them.
    pub without: BTreeSet<String>,
    /// Rules that need no question, because they were proved with the same other
    /// rules before. The report says that they are proved, if they are covered.
    pub proved: BTreeSet<String>,
}

impl Default for Limits {
    fn default() -> Self {
        Limits {
            size: 3,
            named: vec![],
            writing: Duration::from_secs(10),
            text: 16 << 20,
            question: Duration::MAX,
            together: None,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Verdict {
    Proved,
    /// An initial state breaks the rule.
    Broken(Example),
    /// A step from a state that follows all rules breaks this one. The state
    /// may never occur.
    NotInductive(Example),
    /// No answer, with the reason.
    Unknown(String),
    /// The proof does not cover the rule.
    Skipped(String),
}

#[derive(Clone, Debug)]
pub struct Outcome {
    pub name: String,
    pub verdict: Verdict,
}

#[derive(Clone, Debug)]
pub struct Report {
    pub rules: Vec<Outcome>,
    /// The constants that stand for any number.
    pub swept: Vec<String>,
}

impl Report {
    pub fn proved(&self) -> bool {
        let covered = |o: &&Outcome| !matches!(o.verdict, Verdict::Skipped(_));
        let mut rules = self.rules.iter().filter(covered).peekable();
        rules.peek().is_some() && rules.all(|o| o.verdict == Verdict::Proved)
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    /// About the first state only.
    Start,
    /// About one state.
    State,
    /// About a state and the one before it.
    Step,
}

struct Rule<'a> {
    name: Named<'a>,
    /// Its position among the verdicts.
    at: usize,
    formula: Expr,
    kind: Kind,
    /// Whether the initial states do not count, only steps.
    conserved: bool,
}

/// How many questions go to the solver at once.
const BATCH: usize = 32;

/// Settings for a second search for an example. Z3 5 gives up on some questions
/// about long lists and deadlocks that these settings answer: its older solver
/// for numbers, and no settings that it chooses by itself. It is fast where it
/// helps, so [`crate::Z3`] gives it little time.
pub const OTHER_SEARCH: &str =
    "(set-option :smt.arith.solver 2)\n(set-option :smt.auto_config false)\n";

/// How to ask questions.
#[derive(Clone, Copy)]
enum Way {
    Plain,
    /// With little time for those that divide by a number that is not known.
    Quick,
    /// With [`OTHER_SEARCH`].
    Other,
}

/// Why the solver was not asked. Other settings do not make a question shorter.
const TOO_LONG: &str = "the question is too long";

/// The largest value in a size that the limits name. The solver has few answers
/// for larger ones, and a rule about each three members gets very long.
const LARGEST: u64 = 12;
/// How many of these sizes are compared with `assume`.
const MOST_NAMED: usize = 100;
/// The time for the question whether the proved rules imply another one. It has
/// no step in it, so most answers take much less.
const FOLLOWS: Duration = Duration::from_secs(2);

/// The time for a question with facts about members that differ in one part.
const APART: Duration = Duration::from_secs(2);

/// The most facts of this kind in one question.
const MOST_APART: usize = 8;
/// The result about runtime errors.
pub const NO_FAILURE: &str = "no step fails";
/// The result about deadlocks.
pub const NO_DEADLOCK: &str = "a step is always possible";

pub fn conserved(e: &Expr) -> bool {
    match &e.kind {
        E::Quantifier {
            kind: QuantKind::ForEach,
            body,
            ..
        } => conserved(body),
        E::Unary { op, .. } => *op == U::Conserved,
        _ => false,
    }
}

/// The condition a rule puts on the states, or why it has none.
pub fn condition(e: &Expr) -> Result<Expr, &'static str> {
    let boxed = |op, operand: &Expr| {
        let kind = E::Unary {
            op,
            operand: Box::new(operand.clone()),
        };
        Expr::new(kind, operand.span)
    };
    match &e.kind {
        E::Quantifier {
            kind: QuantKind::ForEach,
            names,
            domain,
            filter,
            body,
        } => Ok(Expr::new(
            E::Quantifier {
                kind: QuantKind::All,
                names: names.clone(),
                domain: domain.clone(),
                filter: filter.clone(),
                body: Box::new(condition(body)?),
            },
            e.span,
        )),
        E::Unary { op, operand } => match (op, &operand.kind) {
            (
                U::Always,
                E::Unary {
                    op: U::Possible, ..
                },
            ) => Err("what is always possible"),
            (_, E::Seq { .. } | E::Message { .. }) => Err("event patterns"),
            (U::Always, _) if temporal(operand) => Err("what happens over time"),
            (U::Always, _) => Ok((**operand).clone()),
            (U::Never, _) if temporal(operand) => Err("what happens over time"),
            (U::Never, _) => Ok(boxed(U::Not, operand)),
            (U::Conserved, _) => Ok(Expr::new(
                E::Binary {
                    op: BinaryOp::Eq,
                    lhs: operand.clone(),
                    rhs: Box::new(boxed(U::Was, operand)),
                },
                e.span,
            )),
            (U::Possible, _) => Err("what is possible"),
            (U::Neg | U::Not | U::Was, _) if !temporal(operand) => Ok(e.clone()),
            _ => Err("what happens over time"),
        },
        _ if temporal(e) => Err("what happens over time"),
        _ => Ok(e.clone()),
    }
}

/// A formula without `always` is about the first state.
pub fn at_start(e: &Expr) -> bool {
    match &e.kind {
        E::Quantifier {
            kind: QuantKind::ForEach,
            body,
            ..
        } => at_start(body),
        E::Unary { op, .. } => matches!(op, U::Neg | U::Not | U::Was | U::Enabled),
        _ => true,
    }
}

fn temporal(e: &Expr) -> bool {
    match &e.kind {
        E::Unary { op, operand } => {
            matches!(
                op,
                U::Always | U::Eventually | U::Never | U::Possible | U::Next
            ) || temporal(operand)
        }
        E::Binary { op, lhs, rhs } => {
            matches!(op, BinaryOp::Until | BinaryOp::LeadsTo) || temporal(lhs) || temporal(rhs)
        }
        _ => false,
    }
}

/// One question: whether some values satisfy `parts`.
#[derive(Clone)]
pub struct Question {
    pub parts: Vec<String>,
    /// The path the question is about.
    pub path: Option<Path>,
    /// What goes wrong in the example, if it is not a rule.
    pub error: Option<String>,
    /// Whether the assumptions about constants are left out.
    sizes_only: bool,
    /// The most time for it, if it is less than for others.
    limit: Option<Duration>,
    /// Whether it comes with facts about members that differ in one part.
    apart: bool,
    /// Its number, and how many there are for the same part of the proof. The
    /// same place is the same question, with or without lists.
    place: (usize, usize),
}

fn error(duty: &Duty) -> Option<String> {
    Some(format!("{}: {}", duty.place, duty.why))
}

impl Question {
    pub fn about(parts: Vec<String>) -> Self {
        Question {
            parts,
            path: None,
            error: None,
            sizes_only: false,
            limit: None,
            apart: false,
            place: (0, 1),
        }
    }

    /// A script for it, with its limit.
    fn within(&self, script: String) -> String {
        match self.limit {
            Some(time) => smt::within(time, &script),
            None => script,
        }
    }
}

/// A question about the part with this position, with its answer.
type Answered = (usize, Question, Answer);

/// A model of one size, or of every size.
pub struct Proof<'a> {
    pub cx: Cx<'a>,
    pub sys: System<'a>,
    pub now: State,
    /// What the constants and types allow.
    pub facts: Vec<String>,
    /// How many of them do not come from an assumption.
    sizes: usize,
    /// Whether an assumption about constants can have an error.
    errors: Vec<Question>,
}

impl<'a> Proof<'a> {
    pub fn new(m: &'a Model<'a>, fixed: BTreeMap<String, i64>) -> R<Self> {
        let mut cx = Cx::new(m, fixed);
        let sys = System::new(&mut cx)?;
        let now = sys.state();
        let mut facts = vec![];
        for a in 0..m.actors.len() {
            // An actor has at least one copy.
            if let Some((lo, hi)) = cx.copies(a)?.range {
                facts.push(smt::less("<=", &lo, &hi));
            }
        }
        for t in types(m) {
            // A type that nothing uses need not be supported.
            let _ = cx.size_facts(t, &mut facts);
        }
        let sizes = facts.len();
        let mut errors = vec![];
        let empty = State::new();
        for e in &m.assumes {
            // An assumption about constants alone holds in every state.
            cx.duties.clear();
            if let Ok(term) = cx.truth(&Env::new(&empty), e) {
                // With an error in it, the model has no states either. The
                // checker looks at the assumptions in order.
                let duties = std::mem::take(&mut cx.duties);
                for duty in &duties {
                    let mut parts = facts[sizes..].to_vec();
                    parts.push(smt::not(&duty.cond));
                    errors.push(Question {
                        error: error(duty),
                        sizes_only: true,
                        ..Question::about(parts)
                    });
                }
                facts.extend(duties.into_iter().map(|d| d.sure));
                facts.push(term);
            }
        }
        cx.duties.clear();
        Ok(Proof {
            cx,
            sys,
            now,
            facts,
            sizes,
            errors,
        })
    }

    /// What holds in every state that a question is about.
    fn facts(&self, q: &Question) -> &[String] {
        match q.sizes_only {
            true => &self.facts[..self.sizes],
            false => &self.facts,
        }
    }

    /// The condition that a rule is false or hits an error.
    fn breaks(&mut self, rule: &Expr, state: &State) -> R<String> {
        self.cx.duties.clear();
        let term = self.cx.truth(&Env::new(state), rule)?;
        let duties: Vec<_> = self.cx.duties.drain(..).map(|d| d.sure).collect();
        Ok(smt::not(&smt::and(duties.iter().chain([&term]))))
    }

    /// The rule as a term, with what it relies on.
    pub fn rule(&mut self, rule: &Expr, state: &State, before: Option<&State>) -> R<String> {
        let mut env = Env::new(state);
        env.before = before;
        let start = self.cx.duties.len();
        let term = self.cx.truth(&env, rule)?;
        let duties = self.cx.duties.split_off(start);
        let duties: Vec<_> = duties.into_iter().map(|d| d.cond).collect();
        self.cx.written += term.len();
        Ok(smt::and(duties.iter().chain([&term])))
    }

    /// Whether a question has no count or sum that the solver knows only
    /// some facts about.
    fn exact(&self, q: &Question) -> bool {
        self.totals(q).is_empty()
    }

    /// Whether a term has a count or sum whose value the solver does not know.
    pub fn has_total(&self, term: &str) -> bool {
        self.cx.totals.iter().any(|t| term.contains(&t.name))
    }

    /// The counts and sums in a question, or in what holds in every state.
    fn totals(&self, q: &Question) -> Vec<&Total> {
        let parts = self.facts(q).iter().chain(&q.parts).cloned();
        mentioned(&self.cx.totals, &Question::about(parts.collect()))
    }

    /// A script for a question. `find` prefers to find values over a proof
    /// that there are none, and prints them.
    fn script(&self, q: &Question, find: bool) -> String {
        let mut out = self.head(find);
        let used = self.totals(q);
        let mut totals = lemmas(&used, q);
        if q.apart {
            totals.extend(members_apart(&used, q));
        }
        for name in &self.cx.m.swept {
            if !self.cx.fixed.contains_key(*name) {
                out.push_str(&format!("(declare-const c_{name} Int)\n"));
            }
        }
        for slot in &self.sys.slots {
            let (name, sort) = (&self.now[&slot.key], slot.sort(&self.cx));
            out.push_str(&format!("(declare-const {name} {sort})\n"));
        }
        if let Some(path) = &q.path {
            for (name, sort) in symbols(&self.cx, path) {
                out.push_str(&format!("(declare-const {name} {sort})\n"));
            }
        }
        self.built(&mut out);
        for total in &used {
            out.push_str(&format!("(declare-const {} Int)\n", total.name));
        }
        for part in self.facts(q).iter().chain(&q.parts).chain(&totals) {
            if part != "true" {
                out.push_str(&format!("(assert {part})\n"));
            }
        }
        let ask = match find {
            true => example::terms(self, q),
            false => vec![],
        };
        self.ask(&mut out, ask);
        out
    }

    /// The start of every script.
    pub fn head(&self, find: bool) -> String {
        let mut out = String::from("(set-option :produce-models true)\n(set-logic ALL)\n");
        // Matching patterns helps with proofs only. Without it, the solver
        // builds a model and checks the quantifiers against that.
        out.push_str(&format!("(set-option :smt.ematching {})\n", !find));
        out.push_str(&declarations(&self.cx));
        out
    }

    /// Old versions of Z3 can only build a tuple or list of a type that some
    /// constant has.
    pub fn built(&self, out: &mut String) {
        let have: BTreeSet<_> = self.sys.slots.iter().map(|s| s.sort(&self.cx)).collect();
        for (i, sort) in self.cx.built.difference(&have).enumerate() {
            out.push_str(&format!("(declare-const built!{i} {sort})\n"));
        }
    }

    /// The end of a script, which asks for the values of some terms.
    pub fn ask(&self, out: &mut String, mut ask: example::Terms) {
        let before_shown = out.len();
        // The solver gives no value for a term that binds a name, so a constant
        // stands for it.
        let mut conditions: Vec<String> = vec![];
        for (term, _) in &mut ask {
            if self.has_total(term) {
                *term = "0".into();
            }
        }
        for (i, (term, sort)) in ask.iter_mut().enumerate() {
            let lifted = smt::lift(term, &mut conditions);
            *term = lifted;
            if term.contains("(lambda ") {
                out.push_str(&format!("(declare-const shown!{i} {sort})\n"));
                let shown = format!("shown!{i}");
                out.push_str(&match sort.as_str() {
                    "Bool" => same_condition(&shown, term),
                    _ => format!("(assert (= {shown} {term}))\n"),
                });
                *term = shown;
            }
        }
        // Before the constants that use them.
        let named = conditions.iter().enumerate().map(|(i, condition)| {
            let name = smt::condition(i);
            let same = same_condition(&name, condition);
            format!("(declare-const {name} Bool)\n{same}")
        });
        out.insert_str(before_shown, &named.collect::<String>());
        out.push_str("(check-sat)\n");
        if !ask.is_empty() {
            let terms: Vec<_> = ask.into_iter().map(|(term, _)| term).collect();
            out.push_str(&format!("(get-value ({}))\n", terms.join(" ")));
        }
    }
}

/// Says that a constant has the value of a condition. With `=`, the solver
/// would put the condition back in its place.
fn same_condition(name: &str, condition: &str) -> String {
    let same = smt::or([
        smt::and([name, condition]),
        smt::and([smt::not(name), smt::not(condition)]),
    ]);
    format!("(assert {same})\n")
}

/// Every type that the model writes down for its variables, channels,
/// parameters of actions and other types.
fn types<'m>(m: &'m Model) -> Vec<&'m TypeExpr> {
    let mut all = vec![];
    for name in m.names.values() {
        match name {
            Name::Type(TypeDef::Alias(t), _) => all.push(t),
            Name::Type(TypeDef::Record(fields), _) => all.extend(fields.iter().map(|f| &f.ty)),
            Name::Type(TypeDef::Union(variants), _) => {
                let fields = variants.iter().flat_map(|v| &v.fields);
                all.extend(fields.map(|f| &f.ty));
            }
            _ => {}
        }
    }
    let own = m.actors.iter().flat_map(|a| &a.vars);
    all.extend(m.vars.iter().map(|v| &v.ty));
    all.extend(own.map(|v| &v.ty));
    all.extend(m.channels.iter().map(|c| c.message));
    let own = m.actors.iter().flat_map(|a| &a.actions);
    let params = m.actions.iter().chain(own).flat_map(|a| &a.params);
    all.extend(params.map(|p| &p.ty));
    all
}

/// The copy that takes the step, and its choices.
pub fn symbols(cx: &Cx, path: &Path) -> Vec<(String, String)> {
    let me = path.me.iter().map(|(_, me)| (me.clone(), "Int".to_owned()));
    let picks = path.picks.iter();
    me.chain(picks.map(|p| (p.symbol.clone(), sort(cx.m, &p.ty))))
        .collect()
}

/// A complete path can run for some copy and some choices. Bind them
/// locally so they do not become free choices of the clock or deadlock query.
pub(crate) fn enabled(cx: &Cx, path: &Path) -> R<String> {
    let mut can = smt::and(&path.cond);
    let whole = Question::about(vec![can.clone()]);
    let totals = mentioned(&cx.totals, &whole);
    for (name, sort) in symbols(cx, path) {
        if totals.iter().any(|t| t.value.contains(&name)) {
            let what = "a count or sum of any size that depends on the choice of a step";
            return cx.stop(Span::default(), what);
        }
        can = crate::expr::exists(&name, &sort, &can);
    }
    Ok(can)
}

fn declarations(cx: &Cx) -> String {
    let mut out = String::from(
        "(declare-datatypes ((Opt 1)) ((par (T) ((none) (some (val T))))))\n\
         (declare-datatypes ((Lst 1)) ((par (T) ((lst (len Int) (items (Array Int T)))))))\n",
    );
    for n in 1..=crate::expr::WIDEST {
        let params: Vec<_> = (0..n).map(|i| format!("T{i}")).collect();
        let fields: Vec<_> = (0..n).map(|i| format!("(at{i}of{n} T{i})")).collect();
        out.push_str(&format!(
            "(declare-datatypes ((Tup{n} {n})) ((par ({}) ((tup{n} {})))))\n",
            params.join(" "),
            fields.join(" ")
        ));
    }
    // A type can only use the ones it names, so declare those first.
    let mut done = BTreeSet::new();
    for at in 0..cx.m.types.len() {
        declare(cx, at, &mut done, &mut out);
    }
    out
}

fn declare(cx: &Cx, at: usize, done: &mut BTreeSet<usize>, out: &mut String) {
    let (name, def) = cx.m.types[at];
    let variants: Vec<(&str, usize)> = match def {
        TypeDef::Record(_) => vec![(name, 0)],
        TypeDef::Union(vs) if vs.iter().any(|v| !v.fields.is_empty()) => vs
            .iter()
            .enumerate()
            .map(|(i, v)| (v.name.name.as_str(), i))
            .collect(),
        _ => return,
    };
    if !done.insert(at) {
        return;
    }
    let mut text = String::new();
    for (constructor, i) in variants {
        // Resolving a type can add names for bound variables.
        let mut own = Cx::new(cx.m, cx.fixed.clone());
        let types = own.field_types(at, i).unwrap_or_default();
        let mut fields = String::new();
        for (f, ty) in cx.m.fields(at, i).iter().zip(&types) {
            uses(ty, &mut |t| declare(cx, t, done, out));
            fields.push_str(&format!(
                " (f!{constructor}!{} {})",
                f.name.name,
                sort(cx.m, ty)
            ));
        }
        text.push_str(&format!("(C_{constructor}{fields})"));
    }
    out.push_str(&format!("(declare-datatypes ((T_{name} 0)) (({text})))\n"));
}

/// Calls a function for each record or union inside a type.
fn uses(ty: &Ty, found: &mut dyn FnMut(usize)) {
    match ty {
        Ty::Record(at) | Ty::Union(at) => found(*at),
        Ty::Opt(t) | Ty::Set(t) | Ty::List(t, _) => uses(t, found),
        Ty::Map(k, v) => {
            uses(k, found);
            uses(v, found);
        }
        Ty::Tuple(ts) => ts.iter().for_each(|t| uses(t, found)),
        _ => {}
    }
}

/// The counts and sums in a question, and those that they depend on. Each
/// can only depend on earlier ones.
fn mentioned<'t>(totals: &'t [Total], q: &Question) -> Vec<&'t Total> {
    let mut used: Vec<&Total> = vec![];
    for t in totals.iter().rev() {
        let values = used.iter().map(|other| &other.value);
        if q.parts
            .iter()
            .chain(values)
            .any(|text| text.contains(&t.name))
        {
            used.push(t);
        }
    }
    used.reverse();
    used
}

/// True facts about the counts and sums a question mentions. They are over
/// finite sets, so a change at a few positions changes them by as much.
fn lemmas(used: &[&Total], q: &Question) -> Vec<String> {
    let mut out = vec![];
    let at = |t: &Total, x: &str| t.value.replace(&t.var, x);
    let forall = |t: &Total, body: String| crate::expr::forall(&t.var, &t.sort, &body);
    for t in used {
        let mut points: Vec<String> = vec![];
        let touched = q.path.iter().flat_map(|p| &p.touched);
        for (_, term) in touched.filter(|(sort, _)| *sort == t.sort) {
            if !points.contains(term) && points.len() < 4 {
                points.push(term.clone());
            }
        }
        // Models often treat the first copy or place in a special way.
        points.extend(t.range.iter().map(|(lo, _)| lo.clone()));
        points.dedup();
        // Each position counts once, even if two names stand for it.
        let new: Vec<String> = (0..points.len())
            .map(|i| {
                let same = points[..i].iter().map(|p| smt::eq(p, &points[i]));
                smt::not(&smt::or(same))
            })
            .collect();
        let some: Vec<String> = points
            .iter()
            .zip(&new)
            .map(|(p, new)| smt::ite(new, &at(t, p), "0"))
            .collect();
        let positive = forall(t, smt::less("<=", "0", &t.value));
        let zero = forall(t, smt::eq(&t.value, "0"));
        let away = smt::and(points.iter().map(|p| smt::not(&smt::eq(&t.var, p))));
        let rest = forall(t, smt::implies(&away, &smt::eq(&t.value, "0")));
        let least = smt::less("<=", &smt::sum(&some), &t.name);
        out.push(smt::implies(&positive, &least));
        out.push(smt::implies(
            &positive,
            &smt::eq(&smt::eq(&t.name, "0"), &zero),
        ));
        out.push(smt::implies(&zero, &smt::eq(&t.name, "0")));
        out.push(smt::implies(&rest, &smt::eq(&t.name, &smt::sum(&some))));
        if let Some((lo, hi)) = &t.range {
            let size = range_size(lo, hi);
            let inside = smt::between(lo, &t.var, hi);
            let first = at(t, lo);
            let same = forall(t, smt::implies(&inside, &smt::eq(&t.value, &first)));
            let product = smt::math("*", &first, &size);
            out.push(smt::implies(&same, &smt::eq(&t.name, &product)));
            if t.count {
                out.push(smt::less("<=", &t.name, &size));
                let all = forall(t, smt::implies(&inside, &smt::eq(&t.value, "1")));
                out.push(smt::eq(&smt::eq(&t.name, &size), &all));
            }
        }
        for other in used {
            if other.name == t.name || other.sort != t.sort {
                continue;
            }
            let theirs = other.value.replace(&other.var, &t.var);
            // Two majorities share a member.
            if let (true, true, Some((lo, hi)), true) =
                (t.count, other.count, &t.range, t.range == other.range)
            {
                let size = range_size(lo, hi);
                let both = smt::and([smt::eq(&t.value, "1"), smt::eq(&theirs, "1")]);
                let shared = crate::expr::exists(&t.var, &t.sort, &both);
                let many = smt::less(">", &smt::math("+", &t.name, &other.name), &size);
                out.push(smt::implies(&many, &shared));
            }
            let same = forall(t, smt::implies(&away, &smt::eq(&t.value, &theirs)));
            let change: Vec<String> = points
                .iter()
                .zip(&new)
                .map(|(p, new)| {
                    let change = smt::math("-", &at(other, p), &at(t, p));
                    smt::ite(new, &change, "0")
                })
                .collect();
            let moved = smt::math("+", &t.name, &smt::sum(&change));
            out.push(smt::implies(&same, &smt::eq(&other.name, &moved)));
        }
    }
    out
}

/// More true facts about counts. The solver can take long with them, so only a
/// question without another proof has them, and only about parts where some
/// formula compares two members. If none does, they are about all parts, but
/// only for the counts in the step and in the last part of the question. In any
/// case, those counts come first.
fn members_apart(used: &[&Total], q: &Question) -> Vec<String> {
    let conditions = q.path.iter().flat_map(|path| &path.cond);
    let about: Vec<&String> = conditions.chain(q.parts.last()).collect();
    let named = |t: &&&Total| about.iter().any(|text| text.contains(&t.name));
    let (first, rest): (Vec<&Total>, Vec<&Total>) = used.iter().partition(named);
    let near = first
        .iter()
        .flat_map(|t| t.parts.iter().map(move |part| (*t, part)));
    let near: Vec<_> = near.collect();
    let far = rest
        .iter()
        .flat_map(|t| t.parts.iter().map(move |part| (*t, part)));
    let mut facts: Vec<_> = near.iter().copied().chain(far).collect();
    facts.retain(|(t, (part, _))| q.parts.iter().any(|text| compares(text, t, part)));
    if facts.is_empty() {
        facts = near;
    }
    facts.truncate(MOST_APART);
    let facts = facts.into_iter();
    let facts = facts.map(|(t, (part, values))| one_each(t, part, values));
    facts.collect()
}

/// Whether a formula compares this part of two different bound names, as in
/// `(= (at0of2 b!1!) (at0of2 b!2!))`. The comparison of two whole members has
/// one of each of their parts, which says nothing about a single one.
fn compares(text: &str, t: &Total, part: &str) -> bool {
    let Some((of, end)) = part.split_once(&t.var) else {
        return false;
    };
    let (first, second) = (format!("(= {of}b!"), format!("{end} {of}b!"));
    text.match_indices(&first).any(|(at, _)| {
        let rest = &text[at + first.len()..];
        let names = rest.split_once(&second).and_then(|(one, rest)| {
            let (two, rest) = rest.split_once('!')?;
            let one = one.strip_suffix('!')?;
            rest.starts_with(end).then_some((one, two))
        });
        let number = |name: &str| name.bytes().all(|c| c.is_ascii_digit());
        let Some((one, two)) = names.filter(|(one, two)| number(one) && number(two)) else {
            return false;
        };
        let same = |term: &str| {
            let of = |name: &str| term.replace(&t.var, &format!("b!{name}!"));
            smt::eq(&of(one), &of(two))
        };
        let whole = smt::and(t.terms.iter().map(|term| same(term)));
        let start = whole.find(&same(part)).and_then(|i| at.checked_sub(i));
        let in_whole = start.is_some_and(|start| text[start..].starts_with(&whole));
        one != two && (t.terms.len() == 1 || !in_whole)
    })
}

/// If no two members have the same value in one part, there are as many members
/// as values that some member has there.
fn one_each(t: &Total, part: &str, values: &Values) -> String {
    let forall = |body: &str| crate::expr::forall(&t.var, &t.sort, body);
    let other = format!("{}other!", t.var);
    let of = |text: &str| text.replace(&t.var, &other);
    let member = smt::eq(&t.value, "1");
    let both = smt::and([&member, &of(&member), &smt::eq(part, &of(part))]);
    let same = smt::implies(&both, &smt::eq(&t.var, &other));
    let differ = forall(&crate::expr::forall(&other, &t.sort, &same));
    let some = |value: &str| {
        let has = smt::and([&member, &smt::eq(part, value)]);
        crate::expr::exists(&t.var, &t.sort, &has)
    };
    let (known, count) = match values {
        Values::Each(values) => {
            let each = values.iter().map(|v| smt::ite(&some(v), "1", "0"));
            let count = smt::eq(&t.name, &smt::sum(&each.collect::<Vec<_>>()));
            (smt::or(values.iter().map(|v| smt::eq(part, v))), count)
        }
        Values::Range(lo, hi) => {
            let value = format!("{}value!", t.var);
            let size = range_size(lo, hi);
            let inside = smt::between(lo, &value, hi);
            let all = smt::implies(&inside, &some(&value));
            let all = crate::expr::forall(&value, "Int", &all);
            let full = smt::eq(&smt::eq(&t.name, &size), &all);
            let most = smt::less("<=", &t.name, &size);
            (smt::between(lo, part, hi), smt::and([most, full]))
        }
    };
    let known = forall(&smt::implies(&member, &known));
    smt::implies(&smt::and([differ, known]), &count)
}

/// How many numbers a range has.
fn range_size(lo: &str, hi: &str) -> String {
    let size = smt::math("+", &smt::math("-", hi, lo), "1");
    smt::ite(&smt::less("<=", lo, hi), &size, "0")
}

/// Proves what it can of a model. `ask` runs a batch of scripts and returns
/// the answer to each. `confirm` says whether an example of an initial state
/// that breaks a rule is real. The formulas can allow more than a run does.
pub fn prove(
    src: &str,
    ast: &qedo_core::ast::Model,
    limits: Limits,
    ask: &mut dyn FnMut(&[String]) -> std::io::Result<Vec<Answer>>,
    confirm: &mut dyn FnMut(Named, &Example) -> bool,
) -> std::io::Result<Result<Report, (String, usize)>> {
    let model = match Model::new(src, ast) {
        Ok(m) => m,
        Err(Stop { why, line }) => return Ok(Err((why, line))),
    };
    let mut search = Search {
        m: &model,
        limits,
        ask,
        confirm,
        error: None,
        writing: Duration::ZERO,
        named: None,
        cut: false,
        skipped: false,
    };
    let result = search.run();
    if let Some(e) = search.error {
        return Err(e);
    }
    Ok(result.map_err(|Stop { why, line }| (why, line)))
}

struct Search<'s, 'a> {
    m: &'a Model<'a>,
    limits: Limits,
    ask: &'s mut dyn FnMut(&[String]) -> std::io::Result<Vec<Answer>>,
    confirm: &'s mut dyn FnMut(Named, &Example) -> bool,
    error: Option<std::io::Error>,
    /// How long choosing sizes and writing the questions about examples has
    /// taken.
    writing: Duration,
    /// The result of [`Search::named`], which can take long.
    named: Option<Vec<BTreeMap<String, i64>>>,
    /// Whether there was no time to choose all of them.
    cut: bool,
    /// Whether any was left out that no `assume` excludes for sure.
    skipped: bool,
}

/// What a rule is checked against.
#[derive(Clone, Copy)]
enum Part<'r> {
    Start(&'r Rule<'r>),
    Step(&'r Rule<'r>),
    /// Whether the rules that are known imply this one, without a step.
    Follows(&'r Rule<'r>),
    Failure,
    Deadlock,
}

impl Part<'_> {
    /// Why there is no proof, if the solver found no example.
    fn no_example(&self) -> String {
        let why = match self {
            Part::Start(_) => NO_START,
            _ => NO_EXAMPLE,
        };
        why.into()
    }
}

/// Why a rule has no proof, if the solver found no example.
const NO_EXAMPLE: &str = "it may fail, but no example at a small size does";

/// The same for an initial state. Then no step is looked at.
const NO_START: &str = "it may fail at the start, but no example at a small size does";

/// The same if the solver was not asked about every size or had no answer.
const NO_ANSWER: &str = "it may fail, but the search for an example has no answer at some sizes";

/// The same if the solver does not know the value of a count or sum.
const INEXACT: &str = "it can fail for some counts of a large set, perhaps not for its real count";

impl<'a> Search<'_, 'a> {
    fn ask(&mut self, scripts: &[String]) -> Vec<Answer> {
        if self.error.is_none() {
            match (self.ask)(scripts) {
                Ok(answers) => return answers,
                Err(e) => self.error = Some(e),
            }
        }
        vec![Answer::Unknown("the solver failed".into()); scripts.len()]
    }

    /// Asks the scripts with at most this many bytes.
    fn ask_short(&mut self, scripts: Vec<String>, most: usize) -> Vec<Answer> {
        let short = |script: &String| most.checked_sub(script.len()).is_some();
        let asked: Vec<_> = scripts.iter().map(short).collect();
        let scripts: Vec<_> = scripts.into_iter().filter(short).collect();
        let mut answers = self.ask(&scripts).into_iter();
        let answer = |asked: bool| {
            let answer = asked.then(|| answers.next()).flatten();
            answer.unwrap_or_else(|| Answer::Unknown(TOO_LONG.into()))
        };
        asked.into_iter().map(answer).collect()
    }

    fn run(&mut self) -> R<Report> {
        let mut proof = Proof::new(self.m, BTreeMap::new())?;
        self.can_start()?;
        let together = self.limits.together.clone();
        // Two rules can have the same name, so a rule is known by its position.
        let mut verdicts: Vec<(String, Option<Verdict>)> = vec![];
        let mut rules = vec![];
        for (name, source) in &self.m.rules {
            let skip = |why: String| Some(Verdict::Skipped(why));
            let verdict = match condition(source) {
                _ if together
                    .as_ref()
                    .is_some_and(|of| of.without.contains(*name)) =>
                {
                    skip("it is left out".into())
                }
                Err(what) => skip(format!("a proof by induction does not cover {what}")),
                Ok(formula) => {
                    proof.cx.was = false;
                    let now = proof.now.clone();
                    match proof.rule(&formula, &now, None) {
                        Err(stop) => skip(format!("{} (line {})", stop.why, stop.line)),
                        Ok(_) => {
                            rules.push(Rule {
                                name: Named {
                                    name,
                                    span: Some(source.span),
                                },
                                at: verdicts.len(),
                                formula,
                                conserved: conserved(source),
                                kind: match proof.cx.was {
                                    _ if at_start(source) => Kind::Start,
                                    true => Kind::Step,
                                    false => Kind::State,
                                },
                            });
                            None
                        }
                    }
                }
            };
            verdicts.push(((*name).into(), verdict));
        }
        for name in &self.m.monitors {
            let why = "a proof by induction does not cover monitors".into();
            verdicts.push(((*name).into(), Some(Verdict::Skipped(why))));
        }
        // The rules that need no question any more.
        let mut settled = BTreeSet::new();
        for rule in &rules {
            let name = rule.name.name;
            if together.as_ref().is_some_and(|of| of.proved.contains(name)) {
                verdicts[rule.at].1 = Some(Verdict::Proved);
                settled.insert(rule.at);
            }
        }
        // Whether the others can use a rule with this verdict.
        let helps = |verdict: &Verdict| match verdict {
            Verdict::Proved => true,
            Verdict::Skipped(_) => false,
            _ => together.is_some(),
        };
        // The rules that may be inductive together: those that hold at the start,
        // and with `together` also the others. Rules about the start are here too,
        // but are not used for anything.
        let first = |r: &&Rule| !r.conserved && !settled.contains(&r.at);
        let (first, mut kept): (Vec<&Rule>, Vec<_>) = rules.iter().partition(first);
        let starts: Vec<_> = first.iter().map(|r| Part::Start(r)).collect();
        for (rule, verdict) in first.iter().zip(self.check(&mut proof, &starts, &[])?) {
            if helps(&verdict) {
                kept.push(rule);
            }
            if rule.kind == Kind::Start || verdict != Verdict::Proved {
                verdicts[rule.at].1 = Some(verdict);
                settled.insert(rule.at);
            }
        }
        // The rules without a proof, with the rules that could help each. One may
        // get a proof once a rule is proved that could not help before.
        let mut open: Vec<(&Rule, BTreeSet<usize>)> = vec![];
        loop {
            kept.sort_by_key(|r| r.at);
            let states = kept.iter().filter(|r| r.kind == Kind::State);
            let states: Vec<&Rule> = states.copied().collect();
            let asked = states.iter().filter(|r| !settled.contains(&r.at));
            let asked: Vec<&Rule> = asked.copied().collect();
            let steps: Vec<_> = asked.iter().map(|r| Part::Step(r)).collect();
            let checked = self.check(&mut proof, &steps, &states)?;
            let mut failed = false;
            for (rule, verdict) in asked.iter().zip(checked) {
                if !helps(&verdict) {
                    failed = true;
                    kept.retain(|r| r.at != rule.at);
                    if !matches!(verdict, Verdict::Skipped(_)) {
                        open.push((rule, states.iter().map(|r| r.at).collect()));
                    }
                }
                // Without an answer again, the first reason says as much.
                match (&verdicts[rule.at].1, &verdict) {
                    (Some(Verdict::Unknown(_)), Verdict::Unknown(_)) => {}
                    _ => verdicts[rule.at].1 = Some(verdict),
                }
            }
            if failed {
                continue;
            }
            // Those that are left are proved, also without any that come later.
            settled.extend(states.iter().map(|r| r.at));
            // An example shows that the proved rules do not imply a rule.
            let unknown = open.iter().map(|(rule, _)| *rule);
            let unknown = unknown.filter(|r| matches!(verdicts[r.at].1, Some(Verdict::Unknown(_))));
            let unknown: Vec<&Rule> = unknown.collect();
            let follow = self.follow(&mut proof, &unknown, &states);
            let known = states.iter().map(|r| r.at).chain(follow.iter().copied());
            let known: BTreeSet<usize> = known.collect();
            for at in follow {
                verdicts[at].1 = Some(Verdict::Proved);
                settled.insert(at);
            }
            // With nothing new to help it, a rule would get the same answer.
            let again = |(rule, helped): &(&Rule, BTreeSet<usize>)| {
                known.contains(&rule.at) || !known.is_subset(helped)
            };
            let (again, rest): (Vec<_>, _) = open.into_iter().partition(again);
            open = rest;
            if again.is_empty() {
                break;
            }
            kept.extend(again.into_iter().map(|(rule, _)| rule));
        }
        let steps = kept.iter().filter(|r| r.kind == Kind::Step);
        let steps = steps.filter(|r| !settled.contains(&r.at));
        let mut rest: Vec<_> = steps.map(|r| (r.at, Part::Step(r))).collect();
        let mut add = |name: &str, verdict| {
            verdicts.push((name.into(), verdict));
            verdicts.len() - 1
        };
        if together.is_none() {
            // A monitor runs with every step, and can fail there.
            match self.m.monitors.is_empty() {
                true => rest.push((add(NO_FAILURE, None), Part::Failure)),
                false => {
                    let why = "a proof by induction does not cover monitors, which can fail";
                    add(NO_FAILURE, Some(Verdict::Skipped(why.into())));
                }
            }
            if self.m.deadlock {
                rest.push((add(NO_DEADLOCK, None), Part::Deadlock));
            }
        }
        let parts: Vec<_> = rest.iter().map(|(_, part)| *part).collect();
        let checked = self.check(&mut proof, &parts, &kept)?;
        for ((at, _), verdict) in rest.iter().zip(checked) {
            verdicts[*at].1 = Some(verdict);
        }
        Ok(Report {
            rules: verdicts
                .into_iter()
                .filter_map(|(name, verdict)| {
                    let verdict = verdict?;
                    Some(Outcome { name, verdict })
                })
                .collect(),
            swept: self.m.swept.iter().map(|s| (*s).to_owned()).collect(),
        })
    }

    /// Which of the rules without an answer the proved ones imply, by position.
    /// What is true in every state that occurs implies only what is true there
    /// too. The solver may see that although it finds no proof with a step: there
    /// the proved rules are only known before the step, and the rule is about the
    /// state after it.
    fn follow(&mut self, proof: &mut Proof, rules: &[&Rule], known: &[&Rule]) -> Vec<usize> {
        let parts: Vec<_> = rules.iter().map(|r| Part::Follows(r)).collect();
        let mut asked = vec![];
        for (i, part) in parts.iter().enumerate() {
            // One that cannot be asked stays without an answer.
            let questions = questions(proof, *part, known, false).unwrap_or_default();
            asked.extend(questions.into_iter().map(|q| (i, q)));
        }
        let answers = self.settle(proof, &parts, known, asked, false);
        let proved = answers.iter().filter(|a| a.2 == Answer::Unsat);
        proved.map(|a| rules[a.0].at).collect()
    }

    /// The question whether there is an initial state at one size.
    fn start(&self, fixed: &BTreeMap<String, i64>) -> R<String> {
        let mut proof = Proof::new(self.m, fixed.clone())?;
        let now = proof.now.clone();
        let start = proof.sys.initial(&mut proof.cx, &now)?;
        Ok(proof.script(&Question::about(vec![start]), true))
    }

    /// Whether one of the questions about a start is not answered with no.
    fn may_start(&mut self, scripts: Vec<String>) -> bool {
        let answers = self.ask_short(scripts, self.limits.text);
        answers.iter().any(|a| *a != Answer::Unsat)
    }

    /// A model without initial states would follow every rule.
    fn can_start(&mut self) -> R<()> {
        let sizes = small(&self.m.swept, self.limits.size);
        let scripts = sizes.iter().map(|fixed| self.start(fixed));
        let scripts = scripts.collect::<R<Vec<_>>>()?;
        if self.may_start(scripts) {
            return Ok(());
        }
        let named = self.named();
        let mut scripts = vec![];
        for size in named {
            // One that is left out can have an initial state.
            if self.late() {
                return Ok(());
            }
            match self.timed(|search| search.start(&size)) {
                Ok(script) => scripts.push(script),
                Err(_) => return Ok(()),
            }
        }
        if self.may_start(scripts) || self.skipped {
            return Ok(());
        }
        Err(Stop {
            why: "the model has no initial state at a small size".into(),
            line: 1,
        })
    }

    /// The smallest combinations that the limits name and that [`small`] does not
    /// have, without those that an `assume` excludes.
    fn named(&mut self) -> Vec<BTreeMap<String, i64>> {
        if let Some(named) = &self.named {
            return named.clone();
        }
        let names = &self.m.swept;
        let small = small(names, self.limits.size);
        let fits = |sizes: &&BTreeMap<_, i64>| {
            let whole = names.iter().all(|name| sizes.contains_key(*name));
            whole && sizes.values().all(|n| n.unsigned_abs() <= LARGEST)
        };
        let all: BTreeSet<_> = self.limits.named.iter().filter(fits).cloned().collect();
        self.skipped = !self.limits.named.iter().all(|sizes| fits(&sizes));
        let mut all: Vec<_> = all.into_iter().filter(|s| !small.contains(s)).collect();
        all.sort_by_key(|sizes| sizes.values().map(|n| n.unsigned_abs()).sum::<u64>());
        let mut named = vec![];
        for (i, sizes) in all.into_iter().enumerate() {
            self.cut = self.late();
            if named.len() == 8 || self.cut || i == MOST_NAMED {
                self.skipped = true;
                break;
            }
            // With numbers for the constants, a condition on them is only a value.
            match self.at(&sizes) {
                Ok(proof) if proof.facts.iter().any(|fact| fact == "false") => {}
                Ok(_) => named.push(sizes),
                Err(_) => self.skipped = true,
            }
        }
        self.named = Some(named.clone());
        named
    }

    /// The start of the proof at a size that the limits name.
    fn at(&mut self, sizes: &BTreeMap<String, i64>) -> R<Proof<'a>> {
        self.timed(|search| Proof::new(search.m, sizes.clone()))
    }

    /// Counts the time that this takes as time to write questions.
    fn timed<T>(&mut self, write: impl FnOnce(&Self) -> T) -> T {
        let start = Instant::now();
        let written = write(self);
        self.writing += start.elapsed();
        written
    }

    /// Whether there is no time for more of the sizes that the limits name.
    fn late(&self) -> bool {
        self.limits.writing.checked_sub(self.writing).is_none()
    }

    /// Checks parts of the proof for every size, and looks for an example at
    /// small sizes for those that do not succeed.
    fn check(&mut self, proof: &mut Proof<'a>, parts: &[Part], known: &[&Rule]) -> R<Vec<Verdict>> {
        let mut verdicts = vec![Verdict::Proved; parts.len()];
        let mut asked = vec![];
        for (i, part) in parts.iter().enumerate() {
            match questions(proof, *part, known, false) {
                Ok(questions) => asked.extend(questions.into_iter().map(|q| (i, q))),
                Err(stop) => {
                    let why = format!("{} (line {})", stop.why, stop.line);
                    verdicts[i] = Verdict::Skipped(why);
                }
            }
        }
        // The parts without a proof, with the steps that are to blame.
        let mut open: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
        for (i, q, answer) in self.settle(proof, parts, known, asked, false) {
            if answer == Answer::Unsat || matches!(verdicts[i], Verdict::Skipped(_)) {
                continue;
            }
            verdicts[i] = Verdict::Unknown(match answer {
                Answer::Unknown(why) => why,
                _ => parts[i].no_example(),
            });
            open.entry(i).or_default().insert(step(&q).to_owned());
        }
        // The parts with a size that has no answer.
        let mut unanswered = BTreeSet::new();
        for fixed in small(&self.m.swept, self.limits.size) {
            if open.is_empty() || self.error.is_some() {
                return Ok(verdicts);
            }
            let mut size = Proof::new(self.m, fixed)?;
            let found = &mut verdicts;
            self.look(&mut size, parts, known, &mut open, &mut unanswered, found);
        }
        if open.is_empty() {
            return Ok(verdicts);
        }
        let named = self.named();
        if self.cut {
            unanswered.extend(open.keys());
        }
        for fixed in named {
            if self.late() {
                unanswered.extend(open.keys());
            }
            if self.late() || open.is_empty() || self.error.is_some() {
                break;
            }
            let mut size = self.at(&fixed)?;
            let found = &mut verdicts;
            let unknown = self.look(&mut size, parts, known, &mut open, &mut unanswered, found);
            // One that takes all of its time does so once, not at each size.
            open.retain(|i, _| !unknown.contains(i));
        }
        for i in unanswered {
            if verdicts[i] == Verdict::Unknown(parts[i].no_example()) {
                verdicts[i] = Verdict::Unknown(NO_ANSWER.into());
            }
        }
        Ok(verdicts)
    }

    /// Looks for an example at one size for each part that is open. Returns
    /// those without an answer from the solver. Those with any question that has
    /// no answer become `unanswered`.
    fn look(
        &mut self,
        size: &mut Proof<'a>,
        parts: &[Part],
        known: &[&Rule],
        open: &mut BTreeMap<usize, BTreeSet<String>>,
        unanswered: &mut BTreeSet<usize>,
        verdicts: &mut [Verdict],
    ) -> BTreeSet<usize> {
        let (mut unknown, mut inexact) = (BTreeSet::new(), BTreeSet::new());
        let mut asked = vec![];
        for (i, steps) in &*open {
            let questions = self.timed(|_| questions(size, parts[*i], known, true));
            let Ok(questions) = questions else {
                unanswered.insert(*i);
                continue;
            };
            for q in questions.into_iter().filter(|q| steps.contains(step(q))) {
                // The solver knows facts about the count of a large set, not
                // its value, so what it finds can be impossible.
                match self.timed(|_| size.exact(&q)) {
                    true => asked.push((*i, q)),
                    false => {
                        inexact.insert(*i);
                    }
                }
            }
        }
        for (i, q, answer) in self.settle(size, parts, known, asked, true) {
            match answer {
                Answer::Unknown(_) => {
                    unknown.insert(i);
                }
                Answer::Sat(values) if open.contains_key(&i) => {
                    let shown = example::read_example(size, &q, &values);
                    verdicts[i] = match parts[i] {
                        Part::Start(rule) if !(self.confirm)(rule.name, &shown) => {
                            let why = "the checker does not confirm the example that was found";
                            verdicts[i] = Verdict::Unknown(why.into());
                            continue;
                        }
                        Part::Start(_) => Verdict::Broken(shown),
                        _ => Verdict::NotInductive(shown),
                    };
                    open.remove(&i);
                }
                _ => {}
            }
        }
        unanswered.extend(&unknown);
        for i in inexact {
            // Otherwise it is not known that it can fail for any count.
            if verdicts[i] == Verdict::Unknown(parts[i].no_example()) {
                verdicts[i] = Verdict::Unknown(INEXACT.into());
            }
        }
        unknown
    }

    /// Asks as [`Search::answers`] does, and once more in other ways where the
    /// solver has no answer. A list of the members of sets can help it. It can
    /// also take much longer with one, so the questions without lists come first.
    ///
    /// A question about a proof that divides by an unknown number has little
    /// time at first. Without an answer, the solver gets facts about divisions,
    /// then the question itself again.
    ///
    /// A question about a proof with a count of tuples or records can also get
    /// more facts about it.
    fn settle(
        &mut self,
        proof: &mut Proof,
        parts: &[Part],
        known: &[&Rule],
        asked: Vec<(usize, Question)>,
        find: bool,
    ) -> Vec<Answered> {
        let quick = !find && self.limits.question > division::FIRST;
        let first = if quick { Way::Quick } else { Way::Plain };
        let (mut out, mut left) = self.answers(proof, asked, find, first);
        if find {
            let open = unanswered(&out);
            let again = out.iter().filter(|a| open.contains(&(a.0, a.1.place)));
            let again = again.filter(|a| a.2 != Answer::Unknown(TOO_LONG.into()));
            let again = again.map(|a| (a.0, a.1.clone())).collect();
            replace(&mut out, self.answers(proof, again, find, Way::Other).0);
        }
        let (mut done, mut tried) = (0, BTreeSet::new());
        while !find && done < out.len() {
            // An example keeps the other questions of its part from a proof, so
            // the wrong ones go first.
            self.settle_counts(proof, &mut out, &mut tried, true);
            self.settle_divisions(proof, &mut out[done..], quick);
            // With more time for a division, there can be another example.
            self.settle_counts(proof, &mut out, &mut tried, true);
            self.settle_counts(proof, &mut out, &mut tried, false);
            done = out.len();
            // Without its example, the other questions of a part count again.
            let settled = with_example(&out);
            let (skip, ask) = left.into_iter().partition(|(i, _)| settled.contains(i));
            let (more, later) = self.answers(proof, ask, false, first);
            left = skip;
            left.extend(later);
            out.extend(more);
        }
        let open = unanswered(&out);
        let mut again = vec![];
        for i in open.iter().map(|(i, _)| *i).collect::<BTreeSet<_>>() {
            let write = |proof: &mut _| with_lists(proof, parts[i], known, find);
            let questions = match find {
                true => self.timed(|_| write(proof)),
                false => write(proof),
            };
            let questions = questions.unwrap_or_default();
            let questions = questions.into_iter().map(|q| (i, q));
            again.extend(questions.filter(|(i, q)| open.contains(&(*i, q.place))));
        }
        replace(&mut out, self.answers(proof, again, find, Way::Plain).0);
        out
    }

    /// Asks open questions that divide by an unknown number with facts about
    /// divisions. Those without a proof are asked again as they are, if they
    /// were only tried for a short time (`quick`).
    fn settle_divisions(&mut self, proof: &Proof, out: &mut [Answered], quick: bool) {
        let open: Vec<_> = open(out).collect();
        let asked: Vec<_> = open.iter().map(|n| &out[*n].1).collect();
        let proved = self.divided(proof, &asked);
        let mut again = vec![];
        for (n, proved) in open.into_iter().zip(proved) {
            match proved {
                Some(true) => out[n].2 = Answer::Unsat,
                Some(false) if quick => again.push((out[n].0, out[n].1.clone())),
                _ => {}
            }
        }
        replace(out, self.answers(proof, again, false, Way::Plain).0);
    }

    /// Asks questions without a proof again, with the facts of
    /// [`members_apart`]: those with an example, which can be impossible for the
    /// real count, or those without an answer. Each is `tried` only once.
    fn settle_counts(
        &mut self,
        proof: &Proof,
        out: &mut [Answered],
        tried: &mut BTreeSet<(usize, (usize, usize))>,
        examples: bool,
    ) {
        let has_facts = |q: &Question| proof.totals(q).iter().any(|t| !t.parts.is_empty());
        let mut without: Vec<_> = match examples {
            true => (0..out.len())
                .filter(|n| matches!(out[*n].2, Answer::Sat(_)))
                .collect(),
            false => open(out).collect(),
        };
        without.retain(|n| has_facts(&out[*n].1) && tried.insert((out[*n].0, out[*n].1.place)));
        let again = |n: usize| {
            let (i, q, _) = &out[n];
            let limit = q.limit.map_or(APART, |limit| limit.min(APART));
            let q = Question {
                apart: true,
                limit: Some(limit),
                ..q.clone()
            };
            (*i, q)
        };
        // A part with an example that stays has no proof, so its other examples
        // wait for the first one.
        let mut first = BTreeSet::new();
        let asked = without.into_iter().map(again);
        let (asked, wait): (Vec<_>, Vec<_>) =
            asked.partition(|(i, _)| !examples || first.insert(*i));
        let excluded = self.proofs(proof, asked);
        let wait = wait.into_iter();
        let wait = wait.filter(|(i, _)| excluded.iter().any(|a| a.0 == *i));
        let wait = wait.collect();
        replace(out, excluded);
        let excluded = self.proofs(proof, wait);
        replace(out, excluded);
    }

    /// Those of some questions that have a proof.
    fn proofs(&mut self, proof: &Proof, asked: Vec<(usize, Question)>) -> Vec<Answered> {
        let (mut answers, _) = self.answers(proof, asked, false, Way::Plain);
        answers.retain(|(_, _, answer)| *answer == Answer::Unsat);
        answers
    }

    /// Which of some questions have a proof with the facts of [`division`], or
    /// nothing for one that these say nothing about.
    fn divided(&mut self, proof: &Proof, asked: &[&Question]) -> Vec<Option<bool>> {
        let mut proved = vec![];
        for asked in asked.chunks(BATCH) {
            let write = |q: &&Question| {
                let script = division::with_facts(&proof.script(q, false));
                script.map(|script| q.within(script))
            };
            let scripts: Vec<_> = asked.iter().map(write).collect();
            let has_facts: Vec<_> = scripts.iter().map(Option::is_some).collect();
            let scripts: Vec<_> = scripts.into_iter().flatten().collect();
            let mut answers = self.ask(&scripts).into_iter();
            let next = |has: bool| has.then(|| answers.next() == Some(Answer::Unsat));
            proved.extend(has_facts.into_iter().map(next));
        }
        proved
    }

    /// Asks about each part until one of its questions is satisfiable.
    /// Returns the answers, and the questions that were not asked.
    fn answers(
        &mut self,
        proof: &Proof,
        mut questions: Vec<(usize, Question)>,
        find: bool,
        way: Way,
    ) -> (Vec<Answered>, Vec<(usize, Question)>) {
        let (mut out, mut left) = (vec![], vec![]);
        let mut settled = BTreeSet::new();
        while !questions.is_empty() {
            let rest = questions.split_off(questions.len().min(BATCH));
            let write = |(_, q): &(usize, Question)| {
                let script = proof.script(q, find);
                q.within(match way {
                    Way::Plain => script,
                    Way::Quick => division::quickly(script),
                    Way::Other => OTHER_SEARCH.to_owned() + &script,
                })
            };
            let write = || questions.iter().map(write).collect::<Vec<_>>();
            let scripts = match find {
                true => self.timed(|_| write()),
                false => write(),
            };
            let most = if find { self.limits.text } else { usize::MAX };
            for ((i, q), answer) in questions.into_iter().zip(self.ask_short(scripts, most)) {
                if matches!(answer, Answer::Sat(_)) {
                    settled.insert(i);
                }
                out.push((i, q, answer));
            }
            let (skip, open) = rest.into_iter().partition(|(i, _)| settled.contains(i));
            left.extend::<Vec<_>>(skip);
            questions = open;
        }
        (out, left)
    }
}

/// Where the questions are that have no answer, about parts that no other
/// question settles.
fn open(out: &[Answered]) -> impl Iterator<Item = usize> + '_ {
    let settled = with_example(out);
    let unknown = |n: &usize| matches!(out[*n].2, Answer::Unknown(_));
    (0..out.len()).filter(move |n| unknown(n) && !settled.contains(&out[*n].0))
}

/// The questions of [`open`], by part and place.
fn unanswered(out: &[Answered]) -> BTreeSet<(usize, (usize, usize))> {
    let open = open(out).map(|n| &out[n]);
    open.map(|(i, q, _)| (*i, q.place)).collect()
}

/// The parts with a question that has an example.
fn with_example(out: &[Answered]) -> BTreeSet<usize> {
    let sat = out.iter().filter(|a| matches!(a.2, Answer::Sat(_)));
    sat.map(|a| a.0).collect()
}

/// Puts later answers in the place of those that the same questions had.
fn replace(out: &mut [Answered], later: Vec<Answered>) {
    for (i, q, answer) in later {
        let same = |a: &&mut Answered| (a.0, a.1.place) == (i, q.place);
        if let Some(old) = out.iter_mut().find(same) {
            *old = (i, q, answer);
        }
    }
}

/// The step that a question is about.
fn step(q: &Question) -> &str {
    q.path.as_ref().map_or("", |path| &path.name)
}

/// Each combination of small values, the smallest first.
fn small(names: &[&str], most: i64) -> Vec<BTreeMap<String, i64>> {
    let mut all = vec![BTreeMap::new()];
    for name in names {
        let mut next = vec![];
        for old in &all {
            for n in 0..=most {
                let mut new: BTreeMap<String, i64> = old.clone();
                new.insert((*name).into(), n);
                next.push(new);
            }
        }
        all = next;
    }
    all.sort_by_key(|sizes| sizes.values().sum::<i64>());
    all.truncate(40);
    all
}

/// The same questions as those of [`questions`], with lists of the members of
/// sets where it only assumes their type. Nothing if there is no such list.
fn with_lists(proof: &mut Proof, part: Part, known: &[&Rule], find: bool) -> R<Vec<Question>> {
    (proof.cx.lists, proof.cx.listed) = (true, false);
    let questions = questions(proof, part, known, find);
    proof.cx.lists = false;
    Ok(if proof.cx.listed { questions? } else { vec![] })
}

/// What must be impossible for a part of the proof to hold.
fn questions(proof: &mut Proof, part: Part, known: &[&Rule], find: bool) -> R<Vec<Question>> {
    let mut out = translate(proof, part, known, find)?;
    let count = out.len();
    for (i, question) in out.iter_mut().enumerate() {
        question.place = (i, count);
    }
    Ok(out)
}

fn translate(proof: &mut Proof, part: Part, known: &[&Rule], find: bool) -> R<Vec<Question>> {
    let now = proof.now.clone();
    // A rule that is not covered can leave some behind.
    proof.cx.duties.clear();
    proof.cx.written = 0;
    proof.cx.find = find;
    if let Part::Start(rule) = part {
        let start = proof.sys.initial(&mut proof.cx, &now)?;
        let duties = proof.cx.duties.drain(..).map(|d| d.sure);
        let start = smt::and(duties.chain([start]));
        // An example must break the rule, not only the proof.
        let breaks = match find {
            true => proof.breaks(&rule.formula, &now)?,
            false => smt::not(&proof.rule(&rule.formula, &now, None)?),
        };
        return Ok(vec![Question::about(vec![start, breaks])]);
    }
    let mut before = vec![proof.sys.domain(&mut proof.cx, &now)?];
    for rule in known.iter().filter(|r| r.kind == Kind::State) {
        before.push(proof.rule(&rule.formula, &now, None)?);
    }
    proof.cx.duties.clear();
    if let Part::Follows(rule) = part {
        let holds = proof.rule(&rule.formula, &now, None)?;
        before.push(smt::not(&holds));
        return Ok(vec![Question {
            limit: Some(FOLLOWS),
            ..Question::about(before)
        }]);
    }
    proof.cx.strict = matches!(part, Part::Deadlock);
    let (paths, checks) = proof.sys.steps(&mut proof.cx, &now)?;
    let question = |path: Path, last: String| {
        let mut parts = before.clone();
        parts.extend(path.cond.iter().cloned());
        parts.push(last);
        Question {
            path: Some(path),
            ..Question::about(parts)
        }
    };
    let mut out = vec![];
    match part {
        Part::Start(_) | Part::Follows(_) => {}
        Part::Step(rule) => {
            let holds = proof.rule(&rule.formula, &now, Some(&now))?;
            // A count or sum is only a name in the rule.
            let whole = Question::about(vec![holds.clone()]);
            let totals = mentioned(&proof.cx.totals, &whole).into_iter();
            let texts: Vec<_> = totals.map(|t| t.value.clone()).chain([holds]).collect();
            let reads = |symbol: &String| texts.iter().any(|text| text.contains(symbol));
            let read = now.iter().filter(|(_, symbol)| reads(symbol));
            let read: Vec<_> = read.collect();
            for path in paths {
                let after = path.state.clone();
                // A step that changes nothing the rule reads cannot break it.
                let same = read.iter().all(|(key, symbol)| after[*key] == **symbol);
                if same && rule.kind == Kind::State {
                    continue;
                }
                let holds = proof.rule(&rule.formula, &after, Some(&now))?;
                if holds != "true" {
                    out.push(question(path, smt::not(&holds)));
                }
            }
        }
        Part::Failure => {
            out.extend(proof.errors.iter().cloned());
            proof.sys.initial(&mut proof.cx, &now)?;
            for duty in std::mem::take(&mut proof.cx.duties) {
                out.push(Question {
                    error: error(&duty),
                    ..Question::about(vec![smt::not(&duty.cond)])
                });
            }
            for check in checks {
                out.push(Question {
                    error: error(&check.duty),
                    ..question(check.path, smt::not(&check.duty.cond))
                });
            }
        }
        Part::Deadlock => {
            let mut parts = before.clone();
            let ended = proof.sys.ended(&mut proof.cx, &now)?;
            parts.push(smt::not(&ended));
            for path in paths {
                let can = enabled(&proof.cx, &path)?;
                parts.push(smt::not(&can));
            }
            out.push(Question::about(parts));
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parts_that_two_members_have() {
        let total = Total {
            name: "total!0!".into(),
            sort: "(Tup2 Int Int)".into(),
            var: "b!7!".into(),
            value: "(ite (select v.q b!7!) 1 0)".into(),
            range: None,
            count: true,
            parts: vec![],
            terms: vec!["(at0of2 b!7!)".into(), "(at1of2 b!7!)".into()],
        };
        let compares = |text: &str| compares(text, &total, "(at0of2 b!7!)");
        for text in [
            "(= (at0of2 b!1!) (at0of2 b!2!))",
            "(and (= (at0of2 b!1!) (at0of2 b!2!)) (= (at1of2 b!1!) (at1of2 b!3!)))",
            "(or (= (at0of2 b!1!) x) (not (= (at0of2 b!12!) (at0of2 b!2!))))",
        ] {
            assert!(compares(text), "{text}");
        }
        for text in [
            "(= (at0of2 b!1!) (at0of2 b!1!))",
            "(= (at1of2 b!1!) (at1of2 b!2!))",
            "(= (at0of2 b!1!) (at1of2 b!2!))",
            "(= (at0of2 b!1!) x)",
            "(= (at0of2 b!1!) (+ (at0of2 b!2!) 1))",
            "(= (at0of2 b!1!) y) (f (at0of2 b!2!))",
            "(= (at0of2 b!1!) (at0of2 b!2!x))",
            "(= (at0of2 b!1!) y) (= (g b!3!) (at0of2 b!2!))",
            "(= (at0of2 b!1!) (at0of2 b!x!))",
            "(and (= (at0of2 b!1!) (at0of2 b!2!)) (= (at1of2 b!1!) (at1of2 b!2!)))",
        ] {
            assert!(!compares(text), "{text}");
        }
    }

    #[test]
    fn the_length_of_rules() {
        let src = "var x: 0..1 = 0\naction Go:\n    x = 1\n";
        let ast = qedo_core::parse(src).model;
        let model = Model::new(src, &ast).expect("a model");
        let mut proof = Proof::new(&model, BTreeMap::new()).expect("a proof");
        let now = proof.now.clone();
        let rule = Expr {
            kind: E::Bool(true),
            span: Span::default(),
        };
        proof.cx.written = 10;
        proof.rule(&rule, &now, None).expect("a rule");
        assert_eq!(proof.cx.written, 10 + "true".len());
    }
}

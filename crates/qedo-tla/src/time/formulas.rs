//! Writes out the definitions that speak of time, so that each part that is left is about one state
//! or one step.

use super::*;
use crate::flat::{Behavior, FlatBody};
use crate::write_out::{Goal, Writer, MAX_DEPTH};

/// How many names in a row may stand for a step in `<<A>>_v`.
const MAX_NAMES: usize = 1000;

/// The formulas that the `.cfg` file names. [`FormulaKind::Steps`] and [`FormulaKind::Once`] may be
/// anywhere in them.
pub struct Written {
    pub behavior: Option<Formula>,
    pub properties: Vec<Formula>,
}

pub fn rules(spec: &mut Spec) -> Result<Written> {
    let specification = match &spec.behavior {
        Behavior::Specification(rule) => Some(rule.def),
        _ => None,
    };
    let properties: Vec<_> = spec.properties.iter().map(|rule| rule.def).collect();
    let mut writer = Writer::new(spec, Goal::Time);
    let behavior = specification.map(|def| writer.rule(def)).transpose()?;
    let properties = properties.into_iter().map(|def| writer.rule(def));
    let properties = properties.collect::<Result<_>>()?;
    Ok(Written {
        behavior,
        properties,
    })
}

impl Writer<'_> {
    fn rule(&mut self, def: DefId) -> Result<Formula> {
        let place = place_of(self.spec, def);
        self.file = place.file;
        let kind = TermKind::Use {
            path: Vec::new(),
            def,
            args: Vec::new(),
        };
        self.formula(&Term::new(kind, place.span), true)
    }

    // --- formulas ---

    /// `top`: only `/\` and `\A` are around it.
    fn formula(&mut self, term: &Term, top: bool) -> Result<Formula> {
        self.spend(1, term.span)?;
        if self.depth == MAX_DEPTH {
            let message = "this is too deep inside other formulas";
            return self.problem(term.span, message, "make the formula simpler");
        }
        self.depth += 1;
        let formula = self.any_formula(term, top)?;
        self.depth -= 1;
        Ok(formula)
    }

    fn any_formula(&mut self, term: &Term, top: bool) -> Result<Formula> {
        let place = self.place(term.span);
        if !self.is_marked(term)? {
            let part = self.part(term)?;
            return Ok(Formula {
                name: self.name_of(term),
                kind: FormulaKind::State(part),
                place,
            });
        }
        let kind = match &*term.kind {
            TermKind::Use { def, args, .. } => {
                // `Assert(P, "no")` and the like
                if !matches!(self.spec.defs[def.at()].body, FlatBody::Term(_)) {
                    return self.not_here(term);
                }
                let mut formula = self.inside(*def, args, term.span, |writer, body| {
                    writer.formula(body, top)
                })?;
                formula.name = formula.name.or_else(|| self.name_of(term));
                return Ok(formula);
            }
            TermKind::Let { defs, body, .. } => {
                self.lets.push(defs.clone());
                let formula = self.formula(body, top)?;
                self.lets.pop();
                return Ok(formula);
            }
            TermKind::List { and, .. } => self.joined(term, *and, top)?,
            TermKind::Op(op, operands) => match (op.name, &operands[..]) {
                ("=>", [a, b]) if top && self.is_specification(a) => return self.formula(b, true),
                _ => self.operator(term, op.name, operands, top)?,
            },
            TermKind::If([test, then, other]) => {
                let test = self.formula(test, false)?;
                let then = self.formula(then, false)?;
                FormulaKind::If(Box::new([test, then, self.formula(other, false)?]))
            }
            TermKind::Quantified { all, bounds, body } => {
                let bounds = self.bounds(bounds, term.span)?;
                FormulaKind::Each {
                    all: *all,
                    bounds,
                    body: Box::new(self.formula(body, top && *all)?),
                }
            }
            TermKind::Fair {
                strong,
                sub,
                action,
            } => self.fair(*strong, action, sub, &[], place)?,
            TermKind::Free { defs, body } => match &*body.kind {
                TermKind::Fair {
                    strong,
                    sub,
                    action,
                } => self.fair(*strong, action, sub, defs, place)?,
                _ => return self.not_here(term),
            },
            TermKind::Unbounded { temporal: true, .. } => {
                let help = "TLC cannot check it either";
                let message = "Qedo cannot check hidden variables, `\\EE` and `\\AA`";
                return self.problem(term.span, message, help);
            }
            TermKind::Unbounded { .. } => {
                let message = "Qedo cannot go through all values here";
                let help = "say from which set they are, as in `\\A x \\in S : …`";
                return self.problem(term.span, message, help);
            }
            _ => return self.not_here(term),
        };
        Ok(Formula {
            kind,
            place,
            name: None,
        })
    }

    /// The operators have a function of their own, so that [`Self::any_formula`] needs less stack.
    fn operator(
        &mut self,
        term: &Term,
        name: &str,
        operands: &[Term],
        top: bool,
    ) -> Result<FormulaKind> {
        Ok(match (name, operands) {
            ("/\\", _) => self.joined(term, true, top)?,
            ("\\/", _) => self.joined(term, false, top)?,
            ("~", [a]) => FormulaKind::Not(Box::new(self.formula(a, false)?)),
            ("=>", [a, b]) => FormulaKind::Implies(self.both(a, b)?),
            ("~>", [a, b]) => FormulaKind::LeadsTo(self.both(a, b)?),
            ("[]", [a]) => match self.act(a, false)? {
                Some(act) => FormulaKind::Steps(act),
                None => always(self.formula(a, false)?),
            },
            ("<>", [a]) => match self.act(a, true)? {
                Some(act) => FormulaKind::Once(act),
                None => eventually(self.formula(a, false)?),
            },
            ("<=>" | "-+->", _) => {
                let message = format!("Qedo cannot check `{name}` between formulas");
                let help = match name {
                    "<=>" => "write it as `(A => B) /\\ (B => A)`",
                    _ => "TLC cannot check it either",
                };
                return self.problem(term.span, message, help);
            }
            _ => return self.not_here(term),
        })
    }

    fn not_here<T>(&self, term: &Term) -> Result<T> {
        let message = "Qedo cannot check a formula about time inside this";
        let help = "`[]`, `<>`, `~>`, `WF` and `SF` can be inside `/\\`, `\\/`, `~`, `=>`, \
                    `IF`, `LET`, and `\\A` and `\\E` with a set";
        self.problem(term.span, message, help)
    }

    fn both(&mut self, a: &Term, b: &Term) -> Result<Box<[Formula; 2]>> {
        let a = self.formula(a, false)?;
        Ok(Box::new([a, self.formula(b, false)?]))
    }

    /// All parts of `a /\ b /\ c`, which may be a longer row than the stack is deep.
    fn joined(&mut self, term: &Term, and: bool, top: bool) -> Result<FormulaKind> {
        let mut waiting = vec![term];
        let mut parts = Vec::new();
        while let Some(term) = waiting.pop() {
            match &*term.kind {
                TermKind::List { and: this, items } if *this == and => {
                    waiting.extend(items.iter().rev());
                }
                TermKind::Op(op, operands) if op.name == ["\\/", "/\\"][usize::from(and)] => {
                    waiting.extend(operands.iter().rev());
                }
                _ => parts.push(self.formula(term, and && top)?),
            }
        }
        Ok(match and {
            true => FormulaKind::And(parts),
            false => FormulaKind::Or(parts),
        })
    }

    fn is_specification(&self, term: &Term) -> bool {
        match (&*term.kind, &self.spec.behavior) {
            (TermKind::Use { def, .. }, Behavior::Specification(rule)) => *def == rule.def,
            _ => false,
        }
    }

    fn fair(
        &mut self,
        strong: bool,
        action: &Term,
        sub: &Term,
        free: &[DefId],
        place: Place,
    ) -> Result<FormulaKind> {
        let act = self.parts(action, sub)?;
        let step = TermKind::Action {
            changes: true,
            action: act.action.term.clone(),
            sub: act.sub.term.clone(),
        };
        let step = Term::new(step, place.span);
        let enabled = crate::steps::op("ENABLED", vec![step], place.span);
        Ok(FormulaKind::Fair(Fair {
            strong,
            enabled: Part {
                file: act.action.file,
                term: enabled,
            },
            act,
            free: free.to_vec(),
            place,
        }))
    }

    fn parts(&mut self, action: &Term, sub: &Term) -> Result<Act> {
        Ok(Act {
            action: self.part(action)?,
            sub: self.part(sub)?,
        })
    }

    /// `[A]_v`, or `<<A>>_v` with `changes`, if `term` is one or a name for one.
    fn act(&mut self, term: &Term, changes: bool) -> Result<Option<Act>> {
        if !self.is_act(term, changes) {
            return Ok(None);
        }
        self.spend(1, term.span)?;
        match &*term.kind {
            TermKind::Action { action, sub, .. } => self.parts(action, sub).map(Some),
            TermKind::Let { defs, body, .. } => {
                self.lets.push(defs.clone());
                let act = self.act(body, changes)?;
                self.lets.pop();
                Ok(act)
            }
            TermKind::Use { def, args, .. } => {
                self.inside(*def, args, term.span, |writer, body| {
                    writer.act(body, changes)
                })
            }
            _ => Ok(None),
        }
    }

    /// Whether [`Self::act`] finds something. If not, `term` can still be read as a formula.
    fn is_act(&self, term: &Term, changes: bool) -> bool {
        let mut term = term;
        // The parameters of the definitions around `term`, with their arguments.
        let mut given: Vec<Given> = Vec::new();
        // The last one in `given` whose names `term` can use.
        let mut around = None;
        // What `term` is used with, if it is the argument for an operator, and the `around` of that.
        let mut applied: (&[Term], Option<usize>) = (&[], None);
        for _ in 0..MAX_NAMES {
            let (params, (args, names), body) = match &*term.kind {
                TermKind::Action { changes: this, .. } => return *this == changes,
                TermKind::Let { body, .. } => {
                    term = body;
                    continue;
                }
                TermKind::Use { def, args, .. } => {
                    let flat = &self.spec.defs[def.at()];
                    let FlatBody::Term(body) = &flat.body else {
                        return false;
                    };
                    // An operator without arguments here gets those that it is used with.
                    let args = match args.is_empty() && !flat.params.is_empty() {
                        true => applied,
                        false => (&args[..], around),
                    };
                    (&flat.params, args, body)
                }
                TermKind::Lambda(params, body) => (params, applied, body),
                TermKind::Local(id, args) => {
                    // An operator may be handed on by its name alone.
                    if !args.is_empty() {
                        applied = (args, around);
                    }
                    let mut found = None;
                    while let (Some(at), None) = (around, found) {
                        let one = &given[at];
                        around = one.around;
                        found = one.params.iter().position(|param| param == id);
                        if let Some(place) = found {
                            let Some(value) = one.args.get(place) else {
                                return false;
                            };
                            term = value;
                            around = one.names;
                        }
                    }
                    if found.is_none() {
                        return false;
                    }
                    continue;
                }
                _ => return false,
            };
            term = body;
            if !params.is_empty() {
                given.push(Given {
                    params,
                    args,
                    names,
                    around,
                });
                around = Some(given.len() - 1);
            }
        }
        false
    }

    fn bounds(&mut self, bounds: &[Bound], span: Span) -> Result<Bounds> {
        let mut read = Vec::new();
        for bound in bounds {
            if self.is_marked(&bound.set)? {
                return self.not_here(&bound.set);
            }
            read.push(Bound {
                names: bound.names.clone(),
                set: self.part(&bound.set)?.term,
            });
        }
        Ok(Bounds {
            file: self.file,
            span,
            bounds: read.into(),
        })
    }
}

fn always(body: Formula) -> FormulaKind {
    match body.kind {
        FormulaKind::Once(act) => FormulaKind::Often(act),
        kind @ FormulaKind::Steps(_) => kind,
        kind if is_same_later(&kind) => kind,
        kind => FormulaKind::Always(Box::new(Formula { kind, ..body })),
    }
}

fn eventually(body: Formula) -> FormulaKind {
    match body.kind {
        FormulaKind::Steps(act) => FormulaKind::AtLast(act),
        kind @ FormulaKind::Once(_) => kind,
        kind if is_same_later(&kind) => kind,
        kind => FormulaKind::Eventually(Box::new(Formula { kind, ..body })),
    }
}

/// Whether it is true at one time of a behaviour just if it is true at all times.
fn is_same_later(kind: &FormulaKind) -> bool {
    use FormulaKind::*;
    matches!(kind, Often(_) | AtLast(_) | Fair(_))
}

/// A definition with arguments, for `is_act`. The numbers are places in the list of these.
struct Given<'t> {
    params: &'t [LocalId],
    args: &'t [Term],
    /// The one whose names `args` can use, with those around it.
    names: Option<usize>,
    /// The next one whose names the body can use.
    around: Option<usize>,
}

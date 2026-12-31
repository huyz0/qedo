//! Lower hierarchical states to an actor-local position and guarded steps.
//! Each subtree occupies a contiguous interval of leaf positions.
use super::{PResult, Parser};
use crate::ast::*;
use crate::lexer::TokenKind as T;
use crate::Span;

struct State {
    name: Ident,
    path: Vec<usize>,
    first: i64,
    last: i64,
    enter: Block,
    exit: Block,
    steps: Vec<ActorItem>,
}

fn number(n: i64, span: Span) -> Expr {
    Expr {
        kind: ExprKind::Int(n),
        span,
    }
}
fn position(span: Span) -> Ident {
    Ident {
        name: "state".into(),
        span,
    }
}
fn active(first: i64, last: i64, span: Span) -> Expr {
    let binary = |op, lhs, rhs| Expr {
        kind: ExprKind::Binary {
            op,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        },
        span,
    };
    let here = Expr {
        kind: ExprKind::Name(position(span)),
        span,
    };
    if first == last {
        binary(BinaryOp::Eq, here, number(first, span))
    } else {
        binary(
            BinaryOp::In,
            here,
            binary(BinaryOp::Range, number(first, span), number(last, span)),
        )
    }
}
fn move_to(n: i64, span: Span) -> Stmt {
    Stmt {
        kind: StmtKind::Assign {
            target: Expr {
                kind: ExprKind::Name(position(span)),
                span,
            },
            op: AssignOp::Set,
            value: number(n, span),
        },
        span,
    }
}
fn destination(s: &Stmt) -> Option<&Expr> {
    match &s.kind {
        StmtKind::Assign {
            target: Expr {
                kind: ExprKind::Name(n),
                ..
            },
            value,
            ..
        } if n.name == "state" => Some(value),
        _ => None,
    }
}

/// The generated position must not be assigned like an ordinary variable:
/// that would bypass the exit and entry hooks.
fn position_write(body: &[Stmt]) -> Option<Span> {
    body.iter().find_map(|s| match &s.kind {
        StmtKind::If {
            branches,
            otherwise,
        } => branches
            .iter()
            .map(|(_, b)| b)
            .chain(otherwise)
            .find_map(|b| position_write(b)),
        StmtKind::Match { cases, .. } => cases.iter().find_map(|c| position_write(&c.body)),
        StmtKind::For { body, .. } | StmtKind::Loop(body) => position_write(body),
        _ => destination(s).map(|_| s.span),
    })
}

/// Items declared outside state blocks, including those supplied by a role.
pub(crate) fn incompatible_with_states(items: &[ActorItem]) -> Option<(Span, &'static str)> {
    for item in items {
        let body = match item {
            ActorItem::Process { span, .. } => {
                return Some((*span, "use either state blocks or a process in one actor"))
            }
            ActorItem::Action(a) => &a.body,
            ActorItem::Handler(h) => &h.body,
            _ => continue,
        };
        if let Some(at) = position_write(body) {
            return Some((at, "put the transition inside a state block"));
        }
    }
    None
}

impl Parser<'_> {
    fn read_state(
        &mut self,
        states: &mut Vec<State>,
        mut path: Vec<usize>,
        next: &mut i64,
    ) -> PResult<()> {
        self.bump();
        let name = self.ident("a state name")?;
        if states.iter().any(|s| s.name.name == name.name) {
            return Err(self.error(name.span, "state names must be unique in an actor"));
        }
        self.expect(T::Colon, "after a state name")?;
        let i = states.len();
        path.push(i);
        states.push(State {
            name,
            path: path.clone(),
            first: *next,
            last: *next,
            enter: vec![],
            exit: vec![],
            steps: vec![],
        });
        self.block("state", |p| {
            if p.at_word("state") {
                return p.nested(|p| p.read_state(states, path.clone(), next));
            }
            if p.at(T::On)
                && (p.nth_is_word(1, "enter") || p.nth_is_word(1, "exit"))
                && p.nth(2) == T::Colon
            {
                p.bump();
                let enter = p.at_word("enter");
                let span = p.span();
                p.bump();
                p.bump();
                let hook = if enter {
                    &mut states[i].enter
                } else {
                    &mut states[i].exit
                };
                if !hook.is_empty() {
                    return Err(p.error(span, "duplicate state hook"));
                }
                *hook = p.block("state hook", Self::stmt)?;
                if let Some(at) = position_write(hook) {
                    return Err(p.error(at, "a state hook cannot change state"));
                }
                return Ok(());
            }
            match p.actor_item()? {
                step @ (ActorItem::Action(_) | ActorItem::Handler(_)) => states[i].steps.push(step),
                _ => {
                    return Err(p.error(
                        states[i].name.span,
                        "a state contains actions, handlers, hooks or nested states",
                    ))
                }
            }
            Ok(())
        })?;
        if *next == states[i].first {
            *next += 1
        }
        states[i].last = *next - 1;
        Ok(())
    }

    pub(super) fn stateful_body(&mut self) -> PResult<(Vec<ActorItem>, bool)> {
        let mut items = vec![];
        let mut states = vec![];
        let mut next = 1;
        self.block("actor", |p| {
            if p.at_word("state") {
                p.read_state(&mut states, vec![], &mut next)
            } else {
                items.push(p.actor_item()?);
                Ok(())
            }
        })?;
        if states.is_empty() {
            return Ok((items, false));
        }
        let span = states[0].name.span;
        if let Some((at, message)) = incompatible_with_states(&items) {
            return Err(self.error(at, message));
        }
        let leaves: Vec<_> = states
            .iter()
            .enumerate()
            .filter(|(i, s)| {
                states
                    .get(i + 1)
                    .is_none_or(|t| t.path.len() <= s.path.len())
            })
            .map(|(_, s)| s)
            .collect();
        let mut initial = vec![];
        for &id in &leaves[0].path {
            initial.extend(states[id].enter.clone());
        }
        let start = i64::from(initial.is_empty());
        items.push(ActorItem::Var(VarDecl {
            name: position(span),
            ty: TypeExpr {
                kind: TypeKind::Range {
                    lo: Box::new(number(start, span)),
                    hi: Box::new(number(next - 1, span)),
                },
                span,
            },
            init: Some(Init::Value(number(start, span))),
            span,
        }));
        if !initial.is_empty() {
            let mut body = vec![
                Stmt {
                    kind: StmtKind::When(active(0, 0, span)),
                    span,
                },
                move_to(1, span),
            ];
            body.extend(initial);
            items.push(ActorItem::Action(ActionDecl {
                name: Ident {
                    name: "EnterInitial".into(),
                    span,
                },
                params: vec![],
                modifiers: vec![],
                body,
                span,
            }));
        }
        for state in &states {
            for mut step in state.steps.clone() {
                let body = match &mut step {
                    ActorItem::Action(a) => &mut a.body,
                    ActorItem::Handler(h) => &mut h.body,
                    _ => unreachable!(),
                };
                let span = state.name.span;
                body.insert(
                    0,
                    Stmt {
                        kind: StmtKind::When(active(state.first, state.last, span)),
                        span,
                    },
                );
                let transition = body
                    .last()
                    .and_then(destination)
                    .is_some()
                    .then(|| body.pop().unwrap());
                if let Some(at) = position_write(body) {
                    return Err(self.error(
                        at,
                        "a state transition must end the step outside any branches or loops",
                    ));
                }
                if let Some(last) = transition {
                    if !matches!(
                        last.kind,
                        StmtKind::Assign {
                            op: AssignOp::Set,
                            ..
                        }
                    ) {
                        return Err(self.error(last.span, "write `state = Target` to change state"));
                    }
                    let e = destination(&last).unwrap();
                    let ExprKind::Name(n) = &e.kind else {
                        return Err(self.error(e.span, "expected a target state name"));
                    };
                    let Some(target) = states.iter().find(|s| s.name.name == n.name) else {
                        return Err(
                            self.error(n.span, format!("unknown target state `{}`", n.name))
                        );
                    };
                    let to = leaves[(target.first - 1) as usize];
                    let mut branches = vec![];
                    for from in &leaves[(state.first - 1) as usize..state.last as usize] {
                        let common = from
                            .path
                            .iter()
                            .zip(&to.path)
                            .take_while(|(a, b)| a == b)
                            .count()
                            .min(target.path.len() - 1);
                        let mut effects = vec![];
                        for &id in from.path[common..].iter().rev() {
                            effects.extend(states[id].exit.clone())
                        }
                        effects.push(move_to(target.first, last.span));
                        for &id in &to.path[common..] {
                            effects.extend(states[id].enter.clone())
                        }
                        branches.push((active(from.first, from.first, span), effects));
                    }
                    body.push(Stmt {
                        span: last.span,
                        kind: StmtKind::If {
                            branches,
                            otherwise: None,
                        },
                    });
                }
                items.push(step);
            }
        }
        Ok((items, true))
    }
}

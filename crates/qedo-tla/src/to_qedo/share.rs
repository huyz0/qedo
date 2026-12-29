//! Values of `LET` that TLC computes once.
//!
//! A name of a `LET` is a definition in Qedo, which computes its value at each use. In a recursion
//! that doubles the work at each level, so such a value gets a name in the text:
//! `[h + 1 if h > 0 else h for h in [Pow(n - 1)]][0]`. This is only done where the value is needed
//! in any case: computing it could end with a mistake, or never.

use super::code::*;
use super::expr::Writer;
use super::model::Parts;
use std::rc::Rc;

/// How many values in one text are looked at.
const MAX_VALUES: usize = 200;

/// Some values that have a name in the text around.
type Known = Vec<(Code, Rc<str>)>;

impl Writer<'_> {
    pub fn share_values(&mut self, parts: &mut Parts) {
        let costly = self.costly();
        if !costly.contains(&true) {
            return;
        }
        let share = Share {
            writer: self,
            costly,
        };
        let bodies = self.defs.iter().map(|def| def.body.as_ref());
        let bodies = bodies.map(|body| body.map(|body| share.all(body)));
        let bodies: Vec<_> = bodies.collect();
        let same = |def: usize| self.defs[def].same.unwrap_or(def);
        let own = |code: &Code| share.all(&code.with_defs(&same));
        for (.., first) in &mut parts.variables {
            *first = first.as_ref().map(own);
        }
        for (_, code, _) in parts.once.iter_mut().chain(&mut parts.always) {
            *code = own(code);
        }
        for (def, body) in self.defs.iter_mut().zip(bodies) {
            def.body = body;
        }
    }

    /// Whether each definition is the value of a name and uses a recursion.
    fn costly(&self) -> Vec<bool> {
        let all = self.in_recursion(&|_| true);
        // Those that use themselves with no parameter between have no value.
        let endless = self.in_recursion(&|def| self.defs[def].is_value);
        let all = all.into_iter().zip(endless).zip(&self.defs);
        all.map(|((all, endless), def)| def.is_value && all && !endless)
            .collect()
    }

    /// Whether each definition uses a recursion, if only those that `is_there` tells count.
    fn in_recursion(&self, is_there: &dyn Fn(usize) -> bool) -> Vec<bool> {
        let mut users = vec![Vec::new(); self.defs.len()];
        let mut counts = vec![0; self.defs.len()];
        for (at, def) in self.defs.iter().enumerate() {
            let mut waiting: Vec<_> = def.body.iter().filter(|_| is_there(at)).collect();
            while let Some(code) = waiting.pop() {
                waiting.extend(code.inside());
                if let Node::Def(Callee::Def(used), _) = &**code {
                    users[*used].push(at);
                    counts[at] += 1;
                }
            }
        }
        // Those that use none, then those that use only these, and so on. The others use a
        // recursion.
        let mut waiting: Vec<_> = (0..counts.len()).filter(|at| counts[*at] == 0).collect();
        while let Some(at) = waiting.pop() {
            for user in std::mem::take(&mut users[at]) {
                counts[user] -= 1;
                if counts[user] == 0 {
                    waiting.push(user);
                }
            }
        }
        counts.into_iter().map(|count| count > 0).collect()
    }
}

struct Share<'b, 'a> {
    writer: &'b Writer<'a>,
    costly: Vec<bool>,
}

impl Share<'_, '_> {
    fn all(&self, code: &Code) -> Code {
        let mut code = code.clone();
        // A value that is used once and uses others stands for itself, so that these can be shared
        // with the rest of the text.
        for _ in 0..MAX_VALUES {
            let calls = self.calls(&code);
            let once = calls.iter().find_map(|call| {
                let body = self.body(call).filter(|body| self.has_calls(body))?;
                (occurrences(&code, call) == 1).then_some((call, body))
            });
            let Some((call, body)) = once else {
                break;
            };
            code = replace(&code, call, &body);
        }
        self.share(&code, &Vec::new(), false)
    }

    /// `code`, in which the values in `known` have names. With `is_filled` it is a loop that has
    /// something to go through.
    fn share(&self, code: &Code, known: &Known, is_filled: bool) -> Code {
        let code = named(code, known);
        if !self.is_costly(&code) {
            return code;
        }
        if let Node::Row(op @ (Op::And | Op::Or | Op::Implies), items) = &*code {
            // `a and h and h + 1` needs `h` only from the second part on.
            let calls = self.calls(&code);
            let mut firsts = calls.iter().filter_map(|call| {
                let first = items.iter().position(|item| uses(item, call) > 0)?;
                let rest = Rc::new(Node::Row(*op, items[first..].to_vec()));
                (first > 0 && self.is_place(call, &rest, &[], false)).then_some((first, rest))
            });
            if let Some((first, rest)) = firsts.next() {
                let mut items = items[..first].to_vec();
                items.push(rest);
                let row = Node::Row(*op, items);
                return Rc::new(row.with(&mut |inner| self.share(inner, known, false)));
            }
        }
        if let (false, Some((test, none))) = (is_filled, guard(&code)) {
            let mut calls = self.calls(&code).into_iter();
            if calls.any(|call| {
                !self.is_place(&call, &code, &[], false) && self.is_place(&call, &code, &[], true)
            }) {
                return choice(test, self.share(&code, known, true), none);
            }
        }
        // The values that get a name here.
        let (mut own, mut core): (Known, _) = (Vec::new(), code);
        let mut values: Vec<Code> = Vec::new();
        for _ in 0..MAX_VALUES {
            let mut calls = self.calls(&core);
            calls.extend(values.iter().flat_map(|value| self.calls(value)));
            let mut calls = calls.into_iter();
            let Some(call) = calls.find(|call| self.is_place(call, &core, &values, is_filled))
            else {
                break;
            };
            let Node::Def(Callee::Def(def), _) = &*call else {
                unreachable!("only a definition is costly");
            };
            let value = self.body(&call).unwrap_or_else(|| call.clone());
            let value = named(&named(&value, known), &own);
            let word = super::names::clean(&self.writer.defs[*def].name);
            let names: Vec<_> = known
                .iter()
                .chain(&own)
                .map(|(_, name)| local(name))
                .collect();
            let around: Vec<_> = values.iter().chain([&core, &value]).chain(&names).collect();
            let name = self.writer.locals.fresh(&word, &around);
            let last = [(call.clone(), name.clone())];
            core = named(&core, &last);
            for value in &mut values {
                *value = named(value, &last);
            }
            values.push(value);
            own.push((call, name));
        }
        let known: Known = known.iter().chain(&own).cloned().collect();
        core = Rc::new(core.with(&mut |inner| self.share(inner, &known, false)));
        let values = values.iter().zip(&own).map(|(value, (_, name))| {
            // It may be the call itself. The name is still taken.
            let others = known.iter().map(|(call, other)| match other == name {
                true => (local(name), name.clone()),
                false => (call.clone(), other.clone()),
            });
            self.share(value, &others.collect(), false)
        });
        let values: Vec<_> = values.collect();
        let names = own.into_iter().map(|(_, name)| name);
        let mut rest: Vec<_> = names.zip(values).collect();
        // A name stands outside of those whose values use it.
        while !rest.is_empty() {
            let is_last = |(name, _): &(Rc<str>, Code)| {
                let mut values = rest.iter().map(|(_, value)| value);
                !values.any(|value| value.uses(name))
            };
            let last = rest.iter().position(is_last);
            let (name, value) = rest.remove(last.expect("no value uses itself"));
            core = with_value(&name, value, core);
        }
        core
    }

    /// Whether `call` should get a name around `code`, which is computed together with `values`.
    fn is_place(&self, call: &Code, code: &Code, values: &[Code], is_filled: bool) -> bool {
        let all = || values.iter().chain([code]);
        let count: usize = all().map(|code| occurrences(code, call)).sum();
        // One part that has all of them is a better place, but not the inside of a loop.
        let mut parts: Vec<_> = values.iter().collect();
        match &**code {
            Node::Each(_, _, _, loops) | Node::Find(_, loops, _) if !is_one_value(loops) => {
                parts.push(&loops[0].set);
            }
            _ => parts.extend(code.inside()),
        }
        if parts.iter().any(|part| occurrences(part, call) == count) {
            return false;
        }
        let has_more = || self.body(call).is_some_and(|body| self.has_calls(&body));
        let is_needed = all().map(|code| uses(code, call)).sum::<usize>() > 1;
        let is_certain = is_certain(code, call, is_filled)
            || values.iter().any(|value| is_certain(value, call, false));
        is_certain && (is_needed || (count > 1 && has_more()))
    }

    /// Whether there is any costly value in `code`.
    fn is_costly(&self, code: &Code) -> bool {
        let is_one = matches!(&**code, Node::Def(Callee::Def(def), _) if self.costly[*def]);
        is_one || code.inside().into_iter().any(|inner| self.is_costly(inner))
    }

    /// The costly values in `code` that no loop in it changes.
    fn calls(&self, code: &Code) -> Vec<Code> {
        fn find(share: &Share, code: &Code, names: &mut Vec<Rc<str>>, all: &mut Vec<Code>) {
            if let Node::Def(Callee::Def(def), _) = &**code {
                let is_free = !names.iter().any(|name| code.uses(name));
                if share.costly[*def] && is_free && !all.contains(code) {
                    all.push(code.clone());
                }
            }
            let count = names.len();
            if let Node::Each(_, _, _, loops) | Node::Find(_, loops, _) = &**code {
                names.extend(loops.iter().flat_map(|own| own.names.iter().cloned()));
            }
            for inner in code.inside() {
                find(share, inner, names, all);
            }
            names.truncate(count);
        }
        let mut all = Vec::new();
        find(self, code, &mut Vec::new(), &mut all);
        all
    }

    fn has_calls(&self, code: &Code) -> bool {
        !self.calls(code).is_empty()
    }

    /// The text of the definition with these arguments.
    fn body(&self, call: &Code) -> Option<Code> {
        let Node::Def(Callee::Def(def), args) = &**call else {
            return None;
        };
        let def = &self.writer.defs[*def];
        let body = def.body.as_ref()?;
        let names = def.params.iter().map(|(name, _)| name.clone());
        body.with_values(&names.zip(args.iter().cloned()).collect())
    }
}

/// Whether the loop only gives a name to a value, see [`with_value`].
fn is_one_value(loops: &[Loop]) -> bool {
    matches!(loops, [one] if one.test.is_none()
        && matches!(&*one.set, Node::List(items) if items.len() == 1))
}

fn replace(code: &Code, call: &Code, other: &Code) -> Code {
    if code == call {
        return other.clone();
    }
    Rc::new(code.with(&mut |inner| replace(inner, call, other)))
}

fn occurrences(code: &Code, call: &Code) -> usize {
    if code == call {
        return 1;
    }
    let all = code.inside().into_iter();
    all.map(|inner| occurrences(inner, call)).sum()
}

/// How often `code` computes `call`, where 2 stands for any larger number.
fn uses(code: &Code, call: &Code) -> usize {
    if code == call {
        return 1;
    }
    let count = match &**code {
        Node::If([yes, test, no]) => uses(test, call) + uses(yes, call).max(uses(no, call)),
        Node::Each(_, _, _, loops) | Node::Find(_, loops, _) => {
            let first = uses(&loops[0].set, call);
            let all = code.inside().into_iter();
            let all: usize = all.map(|inner| uses(inner, call)).sum();
            match is_one_value(loops) || all == first {
                true => all,
                false => 2,
            }
        }
        _ => {
            let all = code.inside().into_iter();
            all.map(|inner| uses(inner, call)).sum()
        }
    };
    count.min(2)
}

/// `code` with these names.
fn named(code: &Code, names: &[(Code, Rc<str>)]) -> Code {
    names.iter().fold(code.clone(), |code, (call, name)| {
        replace(&code, call, &local(name))
    })
}

/// For a loop that can have nothing to go through: the condition that it has something, and its
/// value if not.
fn guard(code: &Code) -> Option<(Code, Code)> {
    let (loops, none) = match &**code {
        Node::Each(Group::Set, _, _, loops) => (loops, Node::Set(Vec::new())),
        Node::Each(Group::List, _, _, loops) => (loops, Node::List(Vec::new())),
        Node::Each(Group::Map, _, _, loops) => (loops, Node::Map(Vec::new())),
        Node::Find("all", loops, _) => (loops, Node::Bool(true)),
        Node::Find("some", loops, _) => (loops, Node::Bool(false)),
        _ => return None,
    };
    let set = &loops[0].set;
    let len = call("len", vec![set.clone()]);
    is_cheap(set).then(|| (row(Op::Greater, len, int(0)), Rc::new(none)))
}

/// Whether it costs nothing to compute this twice.
fn is_cheap(set: &Code) -> bool {
    match &**set {
        Node::Row(Op::To, parts) | Node::Call("keys" | "range" | "len", parts) => {
            parts.iter().all(is_cheap)
        }
        _ => is_short(set),
    }
}

/// Whether it is clear that there is something to go through.
fn has_members(set: &Code) -> bool {
    let Node::Row(Op::To, ends) = &**set else {
        return false;
    };
    matches!((&*ends[0], &*ends[1]), (Node::Int(first), Node::Int(last)) if first <= last)
}

/// Whether `code` cannot be computed without `call`. With `is_filled` it is a loop that has something
/// to go through.
fn is_certain(code: &Code, call: &Code, is_filled: bool) -> bool {
    if code == call {
        return true;
    }
    let is = |code: &Code| is_certain(code, call, false);
    match &**code {
        Node::Row(Op::And | Op::Or | Op::Implies, items) => is(&items[0]),
        Node::If([yes, test, no]) => is(test) || (is(yes) && is(no)),
        Node::Each(_, _, _, loops) | Node::Find(_, loops, _) => {
            // `choose` has no value for an empty set.
            let is_filled = is_filled
                || is_one_value(loops)
                || has_members(&loops[0].set)
                || matches!(&**code, Node::Find("choose", ..));
            is(&loops[0].set)
                || (is_filled
                    && match (&loops[..], &**code) {
                        ([one], _) if one.test.is_some() => one.test.iter().any(is),
                        ([_], Node::Each(_, key, value, _)) => key.iter().any(is) || is(value),
                        ([_], Node::Find(_, _, body)) => is(body),
                        _ => false,
                    })
        }
        _ => code.inside().into_iter().any(is),
    }
}

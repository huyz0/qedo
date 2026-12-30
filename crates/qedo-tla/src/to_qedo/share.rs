//! Values of `LET` that TLC computes once.
//!
//! A name of a `LET` is a definition in Qedo, which computes its value at each use. In a recursion
//! that doubles the work at each level, so such a value gets a name in the text:
//! `[h + 1 if h > 0 else h for h in [Pow(n - 1)]][0]`.
//!
//! TLC computes a value when it needs it, and Qedo at once. A value that is not needed in any case
//! could end with a mistake, or never. So it is computed under the condition that something needs
//! it: `[n == 0 or h[0] > 1 for h in [[Pow(n - 1)] if n != 0 else []]][0]`.
//!
//! Texts of definitions are put into each other here. So that no loop catches a name of another
//! text, each loop gets names of its own first, such as `x#7`, and readable ones at the end.

use super::code::*;
use super::expr::Writer;
use super::model::Parts;
use super::names::clean;
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

/// How many parts of expressions are looked at for all texts together. After that they stay as they
/// are. The model of a person needs far less than a tenth of this.
const MAX_WORK: usize = 1_000_000;

/// Texts do not get longer than this, as Qedo has a limit. Then they stay as they are too.
const MAX_SIZE: usize = 1200;

/// Longer conditions for a value are not written.
const MAX_CONDITION: usize = 100;

/// Values that have a name in the text around, and how they are written there.
type Known = Vec<(Code, Code)>;

/// Calls and how often something computes them, where 2 stands for any larger number.
type Counts = Vec<(Code, usize)>;

/// Values for names.
type Names = HashMap<Rc<str>, Code>;

/// When the texts of calls need a value, if that can be written.
type Needs = HashMap<Code, Option<Code>>;

impl Writer<'_> {
    pub fn share_values(&mut self, parts: &mut Parts) {
        // Those that use themselves with nothing but such definitions between cannot be put in
        // place of their name.
        let is_value = |def: usize| self.defs[def].is_value;
        let is_inside = |def: usize| is_value(def) || self.defs[def].is_inside;
        let [is_endless_value, is_endless] =
            [self.in_recursion(&is_value), self.in_recursion(&is_inside)];
        let is_costly = self.in_recursion(&|_| true);
        // A recursion through both needs only its values in the text, not the rest.
        let is_open = |def: usize| {
            let is_free = is_value(def) && !is_endless_value[def];
            is_costly[def] && (is_free || is_inside(def) && !is_endless[def])
        };
        let is_open: Vec<_> = (0..self.defs.len()).map(is_open).collect();
        if !is_open.contains(&true) {
            return;
        }
        let share = Share {
            writer: self,
            is_open,
            is_costly,
            count: Cell::new(0),
            work: Cell::new(0),
            same: RefCell::default(),
            bodies: RefCell::default(),
            counts: RefCell::default(),
            below: RefCell::default(),
        };
        let bodies = self.defs.iter().map(|def| def.body.as_ref());
        let bodies: Vec<_> = bodies
            .map(|body| body.map(|body| share.all(body)))
            .collect();
        let same = |def: usize| self.defs[def].same.unwrap_or(def);
        let own = |code: &Code| share.all(&code.with_defs(&same));
        for code in parts.codes() {
            *code = own(code);
        }
        for (def, body) in self.defs.iter_mut().zip(bodies) {
            def.body = body;
        }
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
    /// Definitions of a `LET` that use a recursion. Their texts can stand in place of their names.
    is_open: Vec<bool>,
    /// All definitions that use a recursion.
    is_costly: Vec<bool>,
    /// For the names of loops.
    count: Cell<usize>,
    work: Cell<usize>,
    /// The first call of those that only differ in the names of loops.
    same: RefCell<HashMap<Code, Code>>,
    /// The texts of calls.
    bodies: RefCell<HashMap<Code, Code>>,
    counts: RefCell<HashMap<Code, Counts>>,
    /// The calls that the text of a call needs, also through others.
    below: RefCell<HashMap<Code, Rc<Vec<Code>>>>,
}

impl Share<'_, '_> {
    fn all(&self, code: &Code) -> Code {
        let code = &self.all_before(code);
        if !self.has_open(code) {
            return code.clone();
        }
        let own = self.put(code, &HashMap::new());
        let found = self.share(&own, &Vec::new());
        let is_too_long = size(&found) > MAX_SIZE.max(size(code));
        if found == own || is_too_long || self.is_too_much() {
            return code.clone();
        }
        self.readable(&found, &HashMap::new())
    }

    /// `code`, where this is done in what is about the state before the step. The rest leaves that
    /// alone, since a name around it would have the value of the state that is there now.
    fn all_before(&self, code: &Code) -> Code {
        Rc::new(match &**code {
            Node::Was(inner) => Node::Was(self.all(inner)),
            _ => code.with(&mut |inner| self.all_before(inner)),
        })
    }

    /// Counts one part more. Once there are too many, nothing that is found counts any more, as it may
    /// not be complete.
    fn is_too_much(&self) -> bool {
        self.are_too_many(1)
    }

    fn are_too_many(&self, parts: usize) -> bool {
        self.work.set(self.work.get() + parts);
        self.work.get() > MAX_WORK
    }

    /// `code`, in which the values in `known` have names.
    fn share(&self, code: &Code, known: &Known) -> Code {
        if self.is_too_much() || !self.has_open(code) {
            return code.clone();
        }
        if self.is_call(code) {
            if let Some((_, name)) = known.iter().find(|(call, _)| call == code) {
                return name.clone();
            }
            let below = self.below(code);
            if known.iter().any(|(call, _)| below.contains(call)) {
                return self.share(&self.again(&self.body(code)), known);
            }
        }
        if let Some((call, need)) = self.next(code, known) {
            if let (Node::Row(op, items), false) = (&**code, *need == Node::Bool(true)) {
                // `a and h and h + 1` needs `h` only from the second part on.
                let first = items.iter().position(|item| self.needs(item, &call));
                if let Some(first @ 1..) = first {
                    let mut items = items.clone();
                    let rest = items.split_off(first);
                    items.push(Rc::new(Node::Row(*op, rest)));
                    return self.share(&Rc::new(Node::Row(*op, items)), known);
                }
            }
            // The condition looks at the set once more.
            if let (Some(set), false) = (first_set(code), *need == Node::Bool(true)) {
                if self.is_costly(set) {
                    let name = self.name("s");
                    let value = self.share(set, known);
                    let code = self.share(&with_first_set(code, local(&name)), known);
                    return with_name_for(&name, value, code);
                }
            }
            return self.with_name(code, &call, &need, known);
        }
        let (names, inner) = without_names(code.clone());
        if !names.is_empty() {
            // Where `inner` uses these names, its values have to stand inside of them.
            let names = names.into_iter().map(|own| Loop {
                set: self.share(&own.set, known),
                ..own
            });
            return with_names(names.collect(), self.share(&inner, known));
        }
        if !computes_all(code) {
            return Rc::new(code.with(&mut |inner| self.share(inner, known)));
        }
        // Names inside of it can stand around it, so that a chain of them is not deep.
        let mut loops = Vec::new();
        let inside = code.with(&mut |inner| {
            let (own, inner) = without_names(self.share(inner, known));
            loops.extend(own);
            inner
        });
        with_names(loops, Rc::new(inside))
    }

    /// `code` with a name for `call`, which it needs under a condition.
    fn with_name(&self, code: &Code, call: &Code, need: &Code, known: &Known) -> Code {
        let Node::Def(Callee::Def(def), _) = &**call else {
            unreachable!("only a definition is open");
        };
        let name = self.name(&clean(&self.writer.defs[*def].name));
        let value = self.share(&self.again(&self.body(call)), known);
        let is_certain = **need == Node::Bool(true);
        let own = match is_certain {
            true => local(&name),
            false => index(local(&name), int(0)),
        };
        let mut all = known.clone();
        all.push((call.clone(), own));
        let code = self.share(code, &all);
        let value = match is_certain {
            true => value,
            false => {
                let need = self.share(&self.again(need), known);
                let one = Rc::new(Node::List(vec![value]));
                choice(need, one, Rc::new(Node::List(Vec::new())))
            }
        };
        with_name_for(&name, value, code)
    }

    /// A call that should get a name around `code`, and when that needs it.
    fn next(&self, code: &Code, known: &Known) -> Option<(Code, Code)> {
        let is_known = |call: &Code| known.iter().any(|(own, _)| own == call);
        // How many different places compute each call. A call that only one other one uses gets its
        // name there.
        let mut counts: Counts = self.counts(code);
        let mut at = 0;
        while let Some((call, _)) = counts.get(at).cloned() {
            at += 1;
            if !is_known(&call) {
                for (inner, _) in self.counts_of(&call) {
                    add_count(&mut counts, &inner, 1);
                }
            }
        }
        let calls = counts.into_iter().filter(|(_, count)| *count > 1);
        let calls = calls.map(|(call, _)| call).filter(|call| !is_known(call));
        let mut calls: Vec<_> = calls.collect();
        // Those that others use come first.
        calls.sort_by_key(|call| self.below(call).len());
        calls.into_iter().find_map(|call| {
            if !self.is_place(&call, code) {
                return None;
            }
            let need = self.need(code, &call, known, &mut HashMap::new())?;
            (size(&need) <= MAX_CONDITION).then_some((call, need))
        })
    }

    /// Whether no part of `code` is a better place for the name of `call`.
    fn is_place(&self, call: &Code, code: &Code) -> bool {
        let (names, inner) = without_names(code.clone());
        if !names.is_empty() {
            let parts = names.iter().map(|own| &own.set).chain([&inner]);
            return parts.filter(|part| self.needs(part, call)).count() > 1;
        }
        let parts = code.inside().into_iter();
        let count = parts.filter(|part| self.needs(part, call)).count();
        let in_loop = first_set(code).is_some_and(|set| !self.needs(set, call));
        count > 1 || in_loop
    }

    fn is_call(&self, code: &Code) -> bool {
        matches!(&**code, Node::Def(Callee::Def(def), _) if self.is_open[*def])
    }

    /// Whether it uses a recursion.
    fn is_costly(&self, code: &Code) -> bool {
        let is_one = matches!(&**code, Node::Def(Callee::Def(def), _) if self.is_costly[*def]);
        is_one || code.inside().into_iter().any(|inner| self.is_costly(inner))
    }

    fn has_open(&self, code: &Code) -> bool {
        if let Node::Was(_) = &**code {
            return false;
        }
        self.is_call(code) || code.inside().into_iter().any(|inner| self.has_open(inner))
    }

    /// Whether `code` may compute `call`, also through others.
    fn needs(&self, code: &Code, call: &Code) -> bool {
        let counts = self.counts(code);
        let mut calls = counts.iter().map(|(own, _)| own);
        calls.any(|own| own == call || self.below(own).contains(call))
    }

    /// The calls in `code` that no loop in it changes.
    fn counts(&self, code: &Code) -> Counts {
        let mut all = Vec::new();
        if self.is_too_much() {
            return all;
        }
        if self.is_call(code) {
            all.push((code.clone(), 1));
        }
        match &**code {
            Node::Was(_) => {}
            Node::If([yes, test, no]) => {
                all = self.counts(yes);
                for (call, count) in self.counts(no) {
                    match all.iter_mut().find(|(own, _)| *own == call) {
                        Some((_, own)) => *own = count.max(*own),
                        None => all.push((call, count)),
                    }
                }
                for (call, count) in self.counts(test) {
                    add_count(&mut all, &call, count);
                }
            }
            Node::Each(_, _, _, loops) | Node::Find(_, loops, _) => {
                all = self.counts(&loops[0].set);
                let names: Vec<_> = loops.iter().flat_map(|own| &own.names).collect();
                let first = Rc::as_ptr(&loops[0].set);
                let parts = code.inside().into_iter();
                let parts = parts.filter(|part| Rc::as_ptr(part) != first);
                let mut waiting: Vec<_> = parts.flat_map(|part| self.counts(part)).collect();
                let is_once = loops.iter().all(is_one_value);
                while let Some((call, count)) = waiting.pop() {
                    if names.iter().any(|name| call.uses(name)) {
                        waiting.extend(self.counts_of(&call));
                    } else {
                        add_count(&mut all, &call, if is_once { count } else { 2 });
                    }
                }
            }
            _ => {
                for (call, count) in code.inside().into_iter().flat_map(|part| self.counts(part)) {
                    add_count(&mut all, &call, count);
                }
            }
        }
        all
    }

    /// The same for the text of a call.
    fn counts_of(&self, call: &Code) -> Counts {
        if let Some(found) = self.counts.borrow().get(call) {
            return found.clone();
        }
        let found = self.counts(&self.body(call));
        self.counts.borrow_mut().insert(call.clone(), found.clone());
        found
    }

    fn below(&self, call: &Code) -> Rc<Vec<Code>> {
        if let Some(found) = self.below.borrow().get(call) {
            return found.clone();
        }
        let mut all = Vec::new();
        for (inner, _) in self.counts_of(call) {
            for own in self.below(&inner).iter().chain([&inner]) {
                if self.are_too_many(all.len()) {
                    break;
                }
                if !all.contains(own) {
                    all.push(own.clone());
                }
            }
        }
        let all = Rc::new(all);
        self.below.borrow_mut().insert(call.clone(), all.clone());
        all
    }

    // --- when a value is needed ---

    /// The condition under which `code` computes `call`, if it can be written.
    fn need(&self, code: &Code, call: &Code, known: &Known, calls: &mut Needs) -> Option<Code> {
        if code == call {
            return Some(truth(true));
        }
        if self.is_too_much() {
            return Some(truth(false));
        }
        // It has a name, so nothing is computed here.
        if known.iter().any(|(own, _)| own == code) {
            return Some(truth(false));
        }
        if !self.needs(code, call) {
            return Some(truth(false));
        }
        let mut need = |code: &Code| self.need(code, call, known, calls);
        match &**code {
            Node::Row(op @ (Op::And | Op::Or | Op::Implies), items) => {
                let mut all = Some(truth(false));
                for item in items.iter().rev() {
                    let next = match op {
                        Op::Or => not(item),
                        _ => item.clone(),
                    };
                    all = any(need(item), behind(&next, all));
                }
                all
            }
            Node::If([yes, test, no]) => {
                let parts = match (need(yes), need(no)) {
                    (Some(yes), Some(no)) => Some(if_else(&yes, test, &no)),
                    _ => None,
                };
                any(need(test), parts)
            }
            Node::Each(_, key, value, loops) => {
                let key = key.as_ref().map_or(Some(truth(false)), &mut need);
                let inner = any(key, need(value));
                self.need_of_loops(loops, inner, call, known, false, calls)
            }
            Node::Find(_, loops, body) => {
                let inner = need(body);
                self.need_of_loops(loops, inner, call, known, true, calls)
            }
            _ => {
                let mut all = Some(truth(false));
                for part in code.inside() {
                    all = any(all, need(part));
                }
                if self.is_call(code) {
                    let found = match calls.get(code) {
                        Some(found) => found.clone(),
                        None => {
                            let found = self.need(&self.body(code), call, known, calls);
                            calls.insert(code.clone(), found.clone());
                            found
                        }
                    };
                    all = any(all, found);
                }
                all
            }
        }
    }

    /// The same for loops, if `inner` is the condition for what is inside of them. With `may_stop`
    /// they need not go through everything.
    fn need_of_loops(
        &self,
        loops: &[Loop],
        mut inner: Option<Code>,
        call: &Code,
        known: &Known,
        may_stop: bool,
        calls: &mut Needs,
    ) -> Option<Code> {
        for own in loops.iter().rev() {
            if let Some(test) = &own.test {
                inner = any(self.need(test, call, known, calls), behind(test, inner));
            }
            inner = inner.and_then(|inner| {
                let is_any = !own.names.iter().any(|name| inner.uses(name));
                if is_any {
                    return Some(both(&has_members(&own.set), &inner));
                }
                // It may stop before the member that needs the value.
                if may_stop {
                    return None;
                }
                let mut own = own.clone();
                own.test = None;
                Some(find("some", vec![own], inner))
            });
            inner = any(self.need(&own.set, call, known, calls), inner);
        }
        inner
    }

    // --- texts and names ---

    fn name(&self, word: &str) -> Rc<str> {
        self.count.set(self.count.get() + 1);
        format!("{}#{}", first_part(word), self.count.get()).into()
    }

    /// The text of the definition with the arguments of the call.
    fn body(&self, call: &Code) -> Code {
        if let Some(found) = self.bodies.borrow().get(call) {
            return found.clone();
        }
        let Node::Def(Callee::Def(def), args) = &**call else {
            unreachable!("only a definition is open");
        };
        let def = &self.writer.defs[*def];
        let mut names = HashMap::new();
        let mut values = Vec::new();
        for ((param, _), arg) in def.params.iter().zip(args) {
            // An argument that stands in the text can be compared with those of other calls.
            if self.is_costly(arg) {
                let name = self.name(param);
                names.insert(param.clone(), local(&name));
                values.push((name, arg));
            } else {
                names.insert(param.clone(), arg.clone());
            }
        }
        let body = def.body.as_ref().expect("it is written");
        let mut body = self.put(body, &names);
        for (name, value) in values {
            body = with_value(&name, value.clone(), body);
        }
        // The arguments may stand in it more than once.
        let body = self.again(&body);
        self.bodies.borrow_mut().insert(call.clone(), body.clone());
        body
    }

    /// The same with new names for its loops, as a text that stands in several places has.
    fn again(&self, code: &Code) -> Code {
        self.put(code, &HashMap::new())
    }

    /// `code` with other values for some names. All loops get new names, so none of them can catch
    /// a name in these values.
    fn put(&self, code: &Code, names: &Names) -> Code {
        self.is_too_much();
        if let Node::Local(own) = &**code {
            return names.get(own).unwrap_or(code).clone();
        }
        let found = with_loops(code, names, &mut |name| self.name(name), &|code, names| {
            self.put(code, names)
        });
        let Node::Def(..) = &*found else {
            return found;
        };
        // Calls that only differ in the names of loops are the same.
        let mut same = self.same.borrow_mut();
        same.entry(with_plain_names(&found, 0, &HashMap::new()))
            .or_insert(found)
            .clone()
    }

    /// `code` with names that a person would choose.
    fn readable(&self, code: &Code, names: &Names) -> Code {
        if let Node::Local(own) = &**code {
            return names.get(own).unwrap_or(code).clone();
        }
        let mut around = Vec::new();
        if matches!(&**code, Node::Each(..) | Node::Find(..)) {
            locals(code, &mut around);
            for own in &mut around {
                if let Node::Local(name) = &**own {
                    *own = names.get(name).unwrap_or(own).clone();
                }
            }
        }
        let mut name = |name: &Rc<str>| {
            let around_it: Vec<_> = around.iter().collect();
            let new = self.writer.locals.fresh(first_part(name), &around_it);
            around.push(local(&new));
            new
        };
        with_loops(code, names, &mut name, &|code, names| {
            self.readable(code, names)
        })
    }
}

fn first_part(name: &str) -> &str {
    name.split_once('#').map_or(name, |(word, _)| word)
}

/// `code` where the names of loops only say how deep they are.
fn with_plain_names(code: &Code, depth: usize, names: &Names) -> Code {
    if let Node::Local(own) = &**code {
        return names.get(own).unwrap_or(code).clone();
    }
    let mut next = depth;
    let mut name = |_: &Rc<str>| {
        next += 1;
        format!("#{next}").into()
    };
    let count = match &**code {
        Node::Each(_, _, _, loops) | Node::Find(_, loops, _) => {
            loops.iter().map(|own| own.names.len()).sum()
        }
        _ => 0,
    };
    with_loops(code, names, &mut name, &|code, names| {
        with_plain_names(code, depth + count, names)
    })
}

/// The parameters and names of loops that `code` looks at.
fn locals(code: &Code, all: &mut Vec<Code>) {
    if let Node::Local(_) = &**code {
        if !all.contains(code) {
            all.push(code.clone());
        }
    }
    code.inside()
        .into_iter()
        .for_each(|inner| locals(inner, all));
}

/// The same with a new name from `rename` for each loop directly in `code`, where `inside` changes
/// the parts. It gets the new values of the names that a part can see.
fn with_loops(
    code: &Code,
    names: &Names,
    rename: &mut dyn FnMut(&Rc<str>) -> Rc<str>,
    inside: &dyn Fn(&Code, &Names) -> Code,
) -> Code {
    let (Node::Each(_, _, _, loops) | Node::Find(_, loops, _)) = &**code else {
        return Rc::new(code.with(&mut |inner| inside(inner, names)));
    };
    let mut names = names.clone();
    let mut new_loops = Vec::new();
    for own in loops {
        // The set of a loop sees the names of those before it.
        let set = inside(&own.set, &names);
        let mut new_names = Vec::new();
        for name in &own.names {
            let new = rename(name);
            names.insert(name.clone(), local(&new));
            new_names.push(new);
        }
        new_loops.push(Loop {
            names: new_names,
            set,
            test: own.test.as_ref().map(|test| inside(test, &names)),
        });
    }
    Rc::new(match &**code {
        Node::Each(group, key, value, _) => {
            let key = key.as_ref().map(|key| inside(key, &names));
            Node::Each(*group, key, inside(value, &names), new_loops)
        }
        Node::Find(word, _, body) => Node::Find(word, new_loops, inside(body, &names)),
        _ => unreachable!("only these have loops"),
    })
}

fn add_count(all: &mut Counts, call: &Code, count: usize) {
    match all.iter_mut().find(|(own, _)| own == call) {
        Some((_, own)) => *own = (*own + count).min(2),
        None => all.push((call.clone(), count)),
    }
}

fn first_set(code: &Code) -> Option<&Code> {
    match &**code {
        Node::Each(_, _, _, loops) | Node::Find(_, loops, _) => Some(&loops[0].set),
        _ => None,
    }
}

fn with_first_set(code: &Code, set: Code) -> Code {
    let mut code = (**code).clone();
    if let Node::Each(_, _, _, loops) | Node::Find(_, loops, _) = &mut code {
        loops[0].set = set;
    }
    Rc::new(code)
}

fn size(code: &Code) -> usize {
    let parts = code.inside().into_iter();
    1 + parts.map(size).sum::<usize>()
}

/// `core` with a name for `value`, which is computed first.
fn with_name_for(name: &Rc<str>, value: Code, core: Code) -> Code {
    let (mut loops, value) = without_names(value);
    loops.push(over(name, Rc::new(Node::List(vec![value]))));
    with_names(loops, core)
}

/// `core` with these names around it, in one row with its own.
fn with_names(mut loops: Vec<Loop>, core: Code) -> Code {
    let (inner, core) = without_names(core);
    loops.extend(inner);
    if loops.is_empty() {
        return core;
    }
    index(each(Group::List, None, core, loops), int(0))
}

/// Whether all parts of `code` are computed in any case, once each.
fn computes_all(code: &Code) -> bool {
    let has_more = matches!(
        &**code,
        Node::If(_)
            | Node::Each(..)
            | Node::Find(..)
            | Node::Row(Op::And | Op::Or | Op::Implies, _)
    );
    !has_more
}

/// The names around `code`, and what is inside of them.
fn without_names(code: Code) -> (Vec<Loop>, Code) {
    if let Node::Index(list, at) = &*code {
        if let (Node::Each(Group::List, None, value, loops), Node::Int(0)) = (&**list, &**at) {
            if loops.iter().all(is_one_value) {
                return (loops.clone(), value.clone());
            }
        }
    }
    (Vec::new(), code)
}

/// Whether the loop only gives a name to a value.
fn is_one_value(own: &Loop) -> bool {
    own.test.is_none() && matches!(&*own.set, Node::List(items) if items.len() == 1)
}

// --- conditions ---

/// `a or b` for the needs of two parts that are both computed. It may be clear from one alone.
fn any(a: Option<Code>, b: Option<Code>) -> Option<Code> {
    let is_certain = |need: &Option<Code>| need.as_deref() == Some(&Node::Bool(true));
    if is_certain(&a) || is_certain(&b) {
        return Some(truth(true));
    }
    Some(either(&a?, &b?))
}

/// `test and b`
fn behind(test: &Code, b: Option<Code>) -> Option<Code> {
    match &**test {
        Node::Bool(false) => Some(truth(false)),
        _ => Some(both(test, &b?)),
    }
}

/// The condition that there is something to go through.
fn has_members(set: &Code) -> Code {
    let is_clear = match &**set {
        Node::Row(Op::To, ends) => {
            matches!((&*ends[0], &*ends[1]), (Node::Int(first), Node::Int(last)) if first <= last)
        }
        Node::List(items) | Node::Set(items) => !items.is_empty(),
        _ => false,
    };
    match is_clear {
        true => truth(true),
        false => row(Op::Greater, call("len", vec![set.clone()]), int(0)),
    }
}

/// `a and b`, where `b` only matters if `a` is true.
fn both(a: &Code, b: &Code) -> Code {
    match &**a {
        Node::Bool(false) => a.clone(),
        _ => match &*known_as(b, a, true) {
            Node::Bool(false) => truth(false),
            b => join(Op::And, vec![a.clone(), Rc::new(b.clone())]),
        },
    }
}

/// `a or b`, where `b` only matters if `a` is false.
fn either(a: &Code, b: &Code) -> Code {
    match &**a {
        Node::Bool(true) => a.clone(),
        _ => match &*known_as(b, a, false) {
            Node::Bool(true) => truth(true),
            b => join(Op::Or, vec![a.clone(), Rc::new(b.clone())]),
        },
    }
}

/// `yes if test else no` for conditions.
pub fn if_else(yes: &Code, test: &Code, no: &Code) -> Code {
    let (yes, no) = (known_as(yes, test, true), known_as(no, test, false));
    match (&*yes, &*no) {
        (Node::Bool(true), _) => either(test, &no),
        (Node::Bool(false), _) => both(&not(test), &no),
        (_, Node::Bool(true)) => either(&not(test), &yes),
        (_, Node::Bool(false)) => both(test, &yes),
        _ => choice(test.clone(), yes, no),
    }
}

/// `code` where it is known whether `test` is true.
fn known_as(code: &Code, test: &Code, is_true: bool) -> Code {
    if code == test {
        return truth(is_true);
    }
    if *code == not(test) {
        return truth(!is_true);
    }
    if let Node::Was(_) = &**code {
        return code.clone();
    }
    let found = Rc::new(code.with(&mut |inner| known_as(inner, test, is_true)));
    match &*found {
        Node::Row(op @ (Op::And | Op::Or), items) => {
            // What stands behind a part that decides is not looked at.
            let is_last = |item: &Code| **item == Node::Bool(*op == Op::Or);
            let items: Vec<_> = match items.iter().position(is_last) {
                Some(last) => items[..=last].to_vec(),
                None => items.clone(),
            };
            join(*op, items)
        }
        Node::Row(Op::Implies, items) => match (&*items[0], &*items[1]) {
            (Node::Bool(true), _) => items[1].clone(),
            (Node::Bool(false), _) | (_, Node::Bool(true)) => truth(true),
            _ => found,
        },
        Node::Not(inner) => not(inner),
        Node::If([yes, test, no]) => match &**test {
            Node::Bool(true) => yes.clone(),
            Node::Bool(false) => no.clone(),
            _ => choice(test.clone(), yes.clone(), no.clone()),
        },
        _ => found,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn name(name: &str) -> Code {
        local(&name.into())
    }

    fn both_ways(op: Op, a: &Code, b: &Code) -> Code {
        Rc::new(Node::Row(op, vec![a.clone(), b.clone()]))
    }

    fn if_then(yes: &Code, test: &Code, no: &Code) -> Code {
        Rc::new(Node::If([yes.clone(), test.clone(), no.clone()]))
    }

    /// What a condition says if `p`, `q` and `r` are these.
    fn value(code: &Code, names: [bool; 3]) -> bool {
        let of = |code: &Code| value(code, names);
        match &**code {
            Node::Bool(is_true) => *is_true,
            Node::Local(name) => {
                names[["p", "q", "r"]
                    .iter()
                    .position(|own| own == &&**name)
                    .unwrap()]
            }
            Node::Not(inner) => !of(inner),
            Node::Row(Op::And, items) => items.iter().all(of),
            Node::Row(Op::Or, items) => items.iter().any(of),
            Node::Row(Op::Implies, items) => !of(&items[0]) || of(&items[1]),
            Node::If([yes, test, no]) => of(if of(test) { yes } else { no }),
            _ => unreachable!("this is not made here"),
        }
    }

    const ALL: [[bool; 3]; 8] = {
        let mut all = [[false; 3]; 8];
        let mut at = 0;
        while at < 8 {
            all[at] = [at & 1 > 0, at & 2 > 0, at & 4 > 0];
            at += 1;
        }
        all
    };

    /// Conditions with up to this many operators in each other. The numbers decide which.
    fn random(seed: &mut u64, depth: usize) -> Code {
        *seed = seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        let pick = (*seed >> 33) as usize;
        if depth == 0 {
            return match pick % 10 {
                0 => truth(true),
                1 => truth(false),
                other => name(["p", "q", "r"][other % 3]),
            };
        }
        let mut next = || random(seed, depth - 1);
        let (a, b) = (next(), next());
        match pick % 6 {
            0 => both_ways(Op::And, &a, &b),
            1 => both_ways(Op::Or, &a, &b),
            2 => both_ways(Op::Implies, &a, &b),
            3 => Rc::new(Node::Not(a)),
            4 => if_then(&a, &b, &next()),
            _ => Rc::new(Node::Row(Op::Or, vec![a, b, next()])),
        }
    }

    #[test]
    fn conditions_keep_their_meaning() {
        let mut seed = 1;
        for _ in 0..5_000 {
            let [a, b, c] = [0; 3].map(|_| random(&mut seed, 2));
            for names in ALL {
                let [x, y, z] = [&a, &b, &c].map(|code| value(code, names));
                let shown = || format!("{a:?}\n{b:?}\n{c:?}\n{names:?}");
                assert_eq!(value(&both(&a, &b), names), x && y, "{}", shown());
                assert_eq!(value(&either(&a, &b), names), x || y, "{}", shown());
                let found = value(&if_else(&a, &b, &c), names);
                assert_eq!(found, if y { x } else { z }, "{}", shown());
                assert_eq!(value(&known_as(&a, &b, y), names), x, "{}", shown());
                let of = |code: &Code| Some(code.clone());
                assert_eq!(value(&any(of(&a), of(&b)).unwrap(), names), x || y);
                assert_eq!(value(&behind(&a, of(&b)).unwrap(), names), x && y);
            }
        }
    }

    #[test]
    fn conditions_are_short() {
        let [p, q, r] = ["p", "q", "r"].map(name);
        let [yes, no] = [true, false].map(truth);
        let three = Rc::new(Node::Row(Op::And, vec![q.clone(), p.clone(), r.clone()]));
        let not_p = not(&p);
        let and = |a: &Code, b: &Code| both_ways(Op::And, a, b);
        let or = |a: &Code, b: &Code| both_ways(Op::Or, a, b);
        let implies = |a: &Code, b: &Code| both_ways(Op::Implies, a, b);
        for (found, expected) in [
            (both(&no, &p), &no),
            (both(&yes, &p), &p),
            (both(&p, &yes), &p),
            (both(&p, &not_p), &no),
            (both(&p, &p), &p),
            (both(&p, &or(&p, &q)), &p),
            (either(&yes, &p), &yes),
            (either(&no, &p), &p),
            (either(&p, &no), &p),
            (either(&p, &not_p), &yes),
            (either(&p, &and(&p, &q)), &p),
            (if_else(&yes, &p, &q), &or(&p, &q)),
            (if_else(&no, &p, &q), &and(&not_p, &q)),
            (if_else(&q, &p, &yes), &or(&not_p, &q)),
            (if_else(&q, &p, &no), &and(&p, &q)),
            (if_else(&q, &p, &q), &q),
            (if_else(&q, &p, &r), &if_then(&q, &p, &r)),
            // All of it is known.
            (known_as(&p, &p, true), &yes),
            (known_as(&not_p, &p, true), &no),
            (known_as(&not_p, &p, false), &yes),
            // A part of it is.
            (known_as(&and(&q, &p), &p, true), &q),
            (known_as(&and(&p, &q), &p, false), &no),
            (known_as(&and(&q, &p), &p, false), &and(&q, &no)),
            (known_as(&three, &p, false), &and(&q, &no)),
            (known_as(&or(&q, &p), &p, false), &q),
            (known_as(&or(&p, &q), &p, true), &yes),
            (known_as(&or(&q, &p), &p, true), &or(&q, &yes)),
            (known_as(&implies(&p, &q), &p, true), &q),
            (known_as(&implies(&p, &q), &p, false), &yes),
            (known_as(&implies(&q, &p), &p, true), &yes),
            (known_as(&implies(&q, &p), &p, false), &implies(&q, &no)),
            (known_as(&not(&and(&p, &q)), &p, true), &not(&q)),
            (known_as(&not(&and(&p, &q)), &p, false), &yes),
            (known_as(&if_then(&q, &p, &r), &p, true), &q),
            (known_as(&if_then(&q, &p, &r), &p, false), &r),
            (
                known_as(&if_then(&p, &q, &r), &p, true),
                &if_then(&yes, &q, &r),
            ),
            (known_as(&if_then(&p, &q, &yes), &p, true), &yes),
            (behind(&p, Some(yes.clone())).unwrap(), &p),
        ] {
            assert_eq!(found, *expected);
        }
        // It is clear from one part alone, also if the other cannot be written.
        assert_eq!(any(None, Some(yes.clone())), Some(yes.clone()));
        assert_eq!(any(Some(yes.clone()), None), Some(yes));
        assert_eq!(any(None, Some(p.clone())), None);
        assert_eq!(behind(&no, None), Some(no));
        assert_eq!(behind(&p, None), None);
    }

    #[test]
    fn texts_are_measured_and_compared() {
        let [p, q] = ["p", "q"].map(name);
        assert_eq!(size(&p), 1);
        assert_eq!(size(&if_then(&p, &q, &both_ways(Op::And, &p, &q))), 6);

        // Only the depth of a loop counts, not its names.
        let some = |names: &[&str], body: Code| {
            let loops = names.iter().map(|name| over(&(*name).into(), int(1)));
            find("some", loops.collect(), body)
        };
        let plain = |code: &Code| with_plain_names(code, 0, &HashMap::new());
        let two = |a: &str, b: &str| {
            let inner = some(&[b], both_ways(Op::And, &name(a), &name(b)));
            plain(&both_ways(
                Op::And,
                &some(&[a], inner),
                &some(&[b], name(b)),
            ))
        };
        assert_eq!(two("x", "y"), two("y", "z"));
        let row = |a: &str, b: &str, first: &str| {
            let inner = both_ways(Op::And, &name(first), &name("z"));
            plain(&some(&[a, b], some(&["z"], inner)))
        };
        assert_eq!(row("x", "y", "x"), row("y", "x", "y"));
        assert_ne!(row("x", "y", "x"), row("x", "y", "y"));
        let deep = |last: &str| plain(&some(&["x"], some(&["y"], some(&["z"], name(last)))));
        assert_ne!(deep("y"), deep("z"));
        assert_ne!(deep("x"), deep("y"));
    }
}

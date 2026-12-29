//! What the operators of TLA+ and of its standard modules make of the types of their arguments.
//!
//! Each takes from an argument only the kinds that it can work on. TLC ends with a mistake for
//! others, or it never gets there. If nothing is left, the result is [`NOTHING`]. What may be
//! unknown gives something unknown.

use super::kind::*;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// Of sets with more members, the subsets are not kept as constants.
const MAX_SUBSETS: usize = 10;

/// A function with more keys has no type for each key.
const MAX_PARTS: usize = 100;

/// A step on the way to the part that `EXCEPT` changes: the type of the key.
pub type Path<'a> = &'a [TypeId];

fn members(set: &SetOf) -> Option<&BTreeSet<Constant>> {
    set.exact.as_deref()
}

/// The functions with these keys and a member of its set for each, if there are not too many.
fn every(places: &[(Constant, SetOf)]) -> Option<BTreeSet<Constant>> {
    let mut size = 1_usize;
    for (_, set) in places {
        // An empty set counts as one, as the functions of the others are listed first.
        size = size.checked_mul(members(set)?.len().max(1))?;
    }
    if size > MAX_MEMBERS {
        return None;
    }
    let mut all = vec![BTreeMap::new()];
    for (key, set) in places {
        let mut next = Vec::new();
        for function in all {
            for member in members(set).into_iter().flatten() {
                let mut function = function.clone();
                function.insert(key.clone(), member.clone());
                next.push(function);
            }
        }
        all = next;
    }
    let all = all.into_iter();
    Some(all.map(|own| Constant::Function(Rc::new(own))).collect())
}

/// The two numbers, if both are known.
fn numbers(a: Plain<i64>, b: Plain<i64>) -> Option<(i64, i64)> {
    match (a, b) {
        (Plain::One(a), Plain::One(b)) => Some((a, b)),
        _ => None,
    }
}

/// TLC has numbers of 32 bits.
fn fits(number: &i64) -> bool {
    i32::try_from(*number).is_ok()
}

impl Kinds {
    pub fn truth(&mut self) -> TypeId {
        self.bool(Plain::Any)
    }

    pub fn number(&mut self) -> TypeId {
        self.int(Plain::Any)
    }

    pub fn set_in(&self, id: TypeId) -> Option<SetOf> {
        self.get(id).set.clone()
    }

    pub fn function_in(&self, id: TypeId) -> Option<FunctionOf> {
        self.get(id).function.clone()
    }

    /// The type of the members of a set.
    pub fn member(&mut self, set: TypeId) -> TypeId {
        let of = self.get(set).set.as_ref().map_or(NOTHING, |set| set.of);
        self.pass(of, &[set])
    }

    /// `found`, which may also be unknown if one of `args` is.
    pub fn pass(&mut self, found: TypeId, args: &[TypeId]) -> TypeId {
        if !args.iter().any(|arg| self.get(*arg).is_unknown) {
            return found;
        }
        let unknown = self.unknown();
        self.join(found, unknown)
    }

    /// `f[key]`, and `r.key` with a string.
    pub fn apply(&mut self, function: TypeId, key: TypeId) -> TypeId {
        let found = match self.function_in(function) {
            None => NOTHING,
            Some(of) => match self.known(key).and_then(|key| self.parts(&of, &key)) {
                Some(parts) => self.all(&parts),
                None => of.value,
            },
        };
        self.pass(found, &[function])
    }

    /// The types that the value of `key` has, if they are known for each key.
    fn parts(&self, function: &FunctionOf, key: &Constant) -> Option<Vec<TypeId>> {
        if let (Some(tuple), Constant::Int(place)) = (&function.tuple, key) {
            let at = usize::try_from(place - 1).ok();
            return Some(
                at.and_then(|at| tuple.get(at))
                    .copied()
                    .into_iter()
                    .collect(),
            );
        }
        let shapes = function.shapes.as_ref()?;
        let Constant::Name(Name::String(name)) = key else {
            return None;
        };
        let part = |(names, values): (&Rc<[Rc<str>]>, &Rc<[TypeId]>)| {
            names.binary_search(name).ok().map(|at| values[at])
        };
        Some(shapes.iter().filter_map(part).collect())
    }

    /// `[f EXCEPT ![path] = value]`. A key that is not there changes nothing.
    pub fn except(&mut self, function: TypeId, path: Path, value: TypeId) -> TypeId {
        let Some((key, rest)) = path.split_first() else {
            return value;
        };
        let old = self.apply(function, *key);
        let new = self.except(old, rest, value);
        let Some(mut of) = self.function_in(function) else {
            return self.pass(NOTHING, &[function]);
        };
        // The place of a known key gets the new value. If it may be another key, it is not known
        // which one keeps the old value.
        let known = self.known(*key);
        let mut parts = |own: Constant, part: TypeId| match &known {
            Some(key) if *key == own => new,
            Some(_) => part,
            None => self.join(part, new),
        };
        of.tuple = of.tuple.map(|old| {
            let places = (1..).map(Constant::Int);
            places
                .zip(&*old)
                .map(|(own, part)| parts(own, *part))
                .collect()
        });
        of.shapes = of.shapes.map(|shapes| {
            let mut all = Shapes::new();
            for (names, values) in &*shapes {
                let fields = names.iter().zip(&**values);
                let fields = fields
                    .map(|(name, part)| parts(Constant::Name(Name::String(name.clone())), *part));
                all.insert(names.clone(), fields.collect());
            }
            Rc::new(all)
        });
        let all: Option<Vec<_>> = match (&of.tuple, &of.shapes) {
            (Some(tuple), _) => Some(tuple.to_vec()),
            (None, Some(shapes)) => Some(shapes.values().flat_map(|all| all.to_vec()).collect()),
            (None, None) => None,
        };
        of.value = match all {
            Some(all) => self.all(&all),
            None => self.join(of.value, new),
        };
        let found = self.function_of(of);
        self.pass(found, &[function])
    }

    /// A function with a known type for each key.
    fn with_keys(&mut self, parts: BTreeMap<Constant, TypeId>) -> TypeId {
        let places = (1..).map(Constant::Int);
        if parts.keys().zip(places).all(|(own, place)| *own == place) {
            let parts: Vec<_> = parts.into_values().collect();
            return self.tuple(&parts);
        }
        let name = |(key, part): (&Constant, &TypeId)| match key {
            Constant::Name(Name::String(name)) => Some((name.clone(), *part)),
            _ => None,
        };
        if let Some(fields) = parts.iter().map(name).collect::<Option<_>>() {
            return self.record(&fields);
        }
        let values: Vec<_> = parts.values().copied().collect();
        let value = self.all(&values);
        let from = self.exact(parts.into_keys().collect());
        let from = self.set_in(from).expect("it is a set");
        self.function(&from, value)
    }

    /// `key :> value`
    pub fn pair(&mut self, key: TypeId, value: TypeId) -> TypeId {
        if key == NOTHING {
            return NOTHING;
        }
        match self.known(key) {
            Some(key) => self.with_keys(BTreeMap::from([(key, value)])),
            None => {
                let from = SetOf {
                    of: key,
                    exact: None,
                    is_from_one: false,
                };
                self.function(&from, value)
            }
        }
    }

    /// `f @@ g`: all of `f`, and of `g` what `f` does not have.
    fn merge(&mut self, f: TypeId, g: TypeId) -> TypeId {
        let (Some(a), Some(b)) = (self.function_in(f), self.function_in(g)) else {
            return NOTHING;
        };
        if let (Some(own), Some(other)) = (&a.keys, &b.keys) {
            if own.len() + other.len() <= MAX_PARTS {
                let mut parts = BTreeMap::new();
                for (function, keys) in [(g, other), (f, own)] {
                    for key in &**keys {
                        let place = self.constant(key);
                        parts.insert(key.clone(), self.apply(function, place));
                    }
                }
                return self.with_keys(parts);
            }
        }
        let from = SetOf {
            of: self.join(a.key, b.key),
            exact: match (&a.keys, &b.keys) {
                (Some(a), Some(b)) => Some(Rc::new(a.union(b).cloned().collect())),
                _ => None,
            },
            is_from_one: a.is_list && b.is_list,
        };
        let value = self.join(a.value, b.value);
        self.function(&from, value)
    }

    /// `DOMAIN f`
    fn domain(&mut self, function: TypeId) -> TypeId {
        match self.function_in(function) {
            None => NOTHING,
            Some(of) => self.set_of(SetOf {
                of: of.key,
                exact: of.keys,
                is_from_one: of.is_list,
            }),
        }
    }

    /// `S \X T`
    fn product(&mut self, sets: &[TypeId]) -> TypeId {
        let Some(sets) = sets
            .iter()
            .map(|set| self.set_in(*set))
            .collect::<Option<Vec<_>>>()
        else {
            return NOTHING;
        };
        let parts: Vec<_> = sets.iter().map(|set| set.of).collect();
        let tuple = self.tuple(&parts);
        let places = (1..).map(Constant::Int);
        match every(&places.zip(sets).collect::<Vec<_>>()) {
            Some(all) => self.exact_like(all, tuple),
            None => self.set(tuple),
        }
    }

    /// `[a : S, b : T]`
    pub fn records(&mut self, fields: &[(Rc<str>, TypeId)]) -> TypeId {
        let sets: Vec<_> = fields.iter().map(|(_, set)| self.set_in(*set)).collect();
        let names = fields.iter().map(|(name, _)| name);
        let of = |set: &Option<SetOf>| set.as_ref().map_or(NOTHING, |set| set.of);
        let own = names.clone().cloned().zip(sets.iter().map(of)).collect();
        let record = self.record(&own);
        let places = names.zip(sets).map(|(name, set)| {
            let name = Name::String(name.clone());
            Some((Constant::Name(name), set?))
        });
        match places
            .collect::<Option<Vec<_>>>()
            .and_then(|all| every(&all))
        {
            Some(all) => self.exact_like(all, record),
            None => self.set(record),
        }
    }

    /// `{a, b}`
    pub fn literal(&mut self, items: &[TypeId]) -> TypeId {
        match items.iter().map(|item| self.known(*item)).collect() {
            Some(members) => {
                let like = self.all(items);
                self.exact_like(members, like)
            }
            None => {
                let of = self.all(items);
                self.set(of)
            }
        }
    }

    /// `[S -> T]`
    pub fn functions(&mut self, from: TypeId, into: TypeId) -> TypeId {
        let both = [from, into];
        let (Some(from), Some(into)) = (self.set_in(from), self.set_in(into)) else {
            return self.pass(NOTHING, &both);
        };
        let function = self.function(&from, into.of);
        let found = self.set(function);
        self.pass(found, &both)
    }

    fn numbers_in(&mut self, a: TypeId, b: TypeId) -> Option<(Plain<i64>, Plain<i64>)> {
        let (a, b) = (self.get(a).int, self.get(b).int);
        (a != Plain::No && b != Plain::No).then_some((a, b))
    }

    fn arithmetic(&mut self, name: &str, a: TypeId, b: TypeId) -> TypeId {
        let Some((a, b)) = self.numbers_in(a, b) else {
            return NOTHING;
        };
        let known = numbers(a, b).and_then(|(a, b)| match name {
            "+" => a.checked_add(b),
            "-" => a.checked_sub(b),
            "*" => a.checked_mul(b),
            "%" => (b > 0).then(|| a.rem_euclid(b)),
            // It rounds down.
            "\\div" => (b > 0).then(|| a.div_euclid(b)),
            _ => u32::try_from(b).ok().and_then(|b| a.checked_pow(b)),
        });
        match known.filter(fits) {
            Some(number) => self.int(Plain::One(number)),
            None => self.number(),
        }
    }

    fn range(&mut self, a: TypeId, b: TypeId) -> TypeId {
        let Some((a, b)) = self.numbers_in(a, b) else {
            return NOTHING;
        };
        match numbers(a, b) {
            // With one more than are kept, it is not taken for the whole set.
            Some((a, b)) => {
                let members = (a..=b).take(MAX_MEMBERS + 1).map(Constant::Int);
                self.exact(members.collect())
            }
            None => {
                let of = self.number();
                self.set_of(SetOf {
                    of,
                    exact: None,
                    is_from_one: a == Plain::One(1),
                })
            }
        }
    }

    fn sets(&mut self, name: &str, a: TypeId, b: TypeId) -> TypeId {
        let (Some(a), Some(b)) = (self.set_in(a), self.set_in(b)) else {
            return NOTHING;
        };
        let like = [a.of, b.of];
        if let (Some(a), Some(b)) = (members(&a), members(&b)) {
            let like = match name {
                "\\cup" => self.join(like[0], like[1]),
                _ => like[0],
            };
            let members = match name {
                "\\cup" => a.union(b).cloned().collect(),
                "\\cap" => a.intersection(b).cloned().collect(),
                _ => a.difference(b).cloned().collect(),
            };
            return self.exact_like(members, like);
        }
        let of = match name {
            "\\cup" => self.join(a.of, b.of),
            _ => a.of,
        };
        self.set(of)
    }

    fn subsets(&mut self, set: TypeId) -> TypeId {
        let Some(set) = self.set_in(set) else {
            return NOTHING;
        };
        match members(&set) {
            Some(members) if members.len() <= MAX_SUBSETS => {
                let mut all = vec![BTreeSet::new()];
                for member in members {
                    let more: Vec<_> = all
                        .iter()
                        .map(|set: &BTreeSet<Constant>| {
                            let mut set = set.clone();
                            set.insert(member.clone());
                            set
                        })
                        .collect();
                    all.extend(more);
                }
                let all = all.into_iter().map(|set| Constant::Set(Rc::new(set)));
                let like = self.set(set.of);
                self.exact_like(all.collect(), like)
            }
            _ => {
                let of = self.set(set.of);
                self.set(of)
            }
        }
    }

    fn union(&mut self, sets: TypeId) -> TypeId {
        let Some(outer) = self.set_in(sets) else {
            return NOTHING;
        };
        let inner = members(&outer).map(|sets| {
            let mut all = BTreeSet::new();
            for set in sets {
                if let Constant::Set(members) = set {
                    all.extend(members.iter().cloned());
                }
            }
            all
        });
        match inner {
            Some(all) => {
                let like = self.member(outer.of);
                self.exact_like(all, like)
            }
            None => {
                let of = self.member(outer.of);
                self.set(of)
            }
        }
    }

    /// `found`, and something unknown if the list that is the first of `args` may be a string: TLC
    /// also takes strings apart and puts them together.
    pub fn pass_text(&mut self, found: TypeId, args: &[TypeId]) -> TypeId {
        match args.first() {
            Some(list) if self.has_strings(*list) => {
                let unknown = self.unknown();
                self.join(found, unknown)
            }
            _ => found,
        }
    }

    /// Whether `TLCGet` gives a number for this.
    fn is_count(&self, id: TypeId) -> bool {
        let counts = [
            "level",
            "distinct",
            "queue",
            "generated",
            "diameter",
            "duration",
        ];
        match self.known(id) {
            Some(Constant::Name(Name::String(name))) => counts.contains(&&*name),
            _ => false,
        }
    }

    pub fn has_strings(&self, id: TypeId) -> bool {
        let is_string = |name: &Name| matches!(name, Name::String(_));
        self.get(id).names.iter().any(is_string)
    }

    /// `Append`, `Tail`, `SubSeq` or `\o`, for lists.
    fn lists(&mut self, name: &str, one: TypeId, two: TypeId) -> TypeId {
        let Some(of) = self.function_in(one) else {
            return NOTHING;
        };
        let more = match name {
            "Append" => two,
            "\\o" => match self.function_in(two) {
                Some(other) => other.value,
                None => return NOTHING,
            },
            _ => NOTHING,
        };
        let value = self.join(of.value, more);
        self.list(value)
    }

    /// An operator of the language, or of a standard module, whose arguments are all values.
    pub fn operator(&mut self, name: &str, args: &[TypeId]) -> TypeId {
        // To list the members of a large set again at each use takes long.
        if let Some(found) = self.results.get(name).and_then(|all| all.get(args)) {
            return *found;
        }
        let mut found = self.result(name, args);
        let truth = self.truth();
        if found != truth && name != "Print" {
            found = self.pass(found, args);
        }
        if ["Head", "Append", "Tail", "SubSeq", "\\o"].contains(&name) {
            found = self.pass_text(found, args);
        }
        let results = self.results.entry(name.into()).or_default();
        results.insert(args.to_vec(), found);
        found
    }

    fn result(&mut self, name: &str, args: &[TypeId]) -> TypeId {
        let one = args.first().copied().unwrap_or_default();
        let two = args.get(1).copied().unwrap_or_default();
        match name {
            "'" | "TLCEval" => one,
            "+" | "-" | "*" | "%" | "\\div" | "^" => self.arithmetic(name, one, two),
            "-." => {
                let zero = self.int(Plain::One(0));
                self.arithmetic("-", zero, one)
            }
            ".." => self.range(one, two),
            "\\cup" | "\\cap" | "\\" => self.sets(name, one, two),
            "\\X" => self.product(args),
            "SUBSET" => self.subsets(one),
            "UNION" => self.union(one),
            "DOMAIN" => self.domain(one),
            "=" | "#" | "~" | "/\\" | "\\/" | "=>" | "<=>" | "~>" | "-+->" | "[]" | "<>"
            | "ENABLED" | "UNCHANGED" | "\\in" | "\\notin" | "\\subseteq" | "<" | "<=" | ">"
            | ">=" | "\\cdot" | "IsFiniteSet" | "IsABag" | "BagIn" | "\\sqsubseteq" | "Assert"
            | "PrintT" | "TLCSet" => self.truth(),
            "Nat" | "Int" => {
                let of = self.number();
                self.set(of)
            }
            // Sequences: any function may be one.
            "Seq" => {
                let of = self.member(one);
                let list = self.list(of);
                self.set(list)
            }
            // Strings have a length too.
            "Len" if self.has_strings(one) => self.number(),
            "Len" => match self.function_in(one) {
                Some(of) => match of.keys {
                    Some(keys) => self.int(Plain::One(keys.len() as i64)),
                    None => self.number(),
                },
                None => NOTHING,
            },
            "Head" => {
                let first = self.int(Plain::One(1));
                self.apply(one, first)
            }
            "Append" | "Tail" | "SubSeq" | "\\o" => self.lists(name, one, two),
            "Cardinality" => match self.set_in(one) {
                None => NOTHING,
                Some(set) => match set.exact {
                    Some(members) => self.int(Plain::One(members.len() as i64)),
                    None => self.number(),
                },
            },
            // A bag is a function from its members to numbers.
            "BagToSet" => self.domain(one),
            "SetToBag" => match self.set_in(one) {
                None => NOTHING,
                Some(from) => {
                    let count = self.int(Plain::One(1));
                    self.function(&from, count)
                }
            },
            "EmptyBag" => self.tuple(&[]),
            "\\oplus" => match (self.function_in(one), self.function_in(two)) {
                (Some(_), Some(_)) => {
                    let all = self.merge(one, two);
                    self.counted(all, true)
                }
                _ => NOTHING,
            },
            "\\ominus" => self.counted(one, false),
            "BagUnion" => match self.set_in(one) {
                None => NOTHING,
                Some(bags) => {
                    let bag = self.counted(bags.of, false);
                    let empty = self.tuple(&[]);
                    self.join(bag, empty)
                }
            },
            "SubBag" => match self.function_in(one) {
                None => NOTHING,
                Some(_) => {
                    let bag = self.counted(one, false);
                    self.set(bag)
                }
            },
            "BagCardinality" | "CopiesIn" => self.number(),
            ":>" => self.pair(one, two),
            "@@" => self.merge(one, two),
            "Print" => two,
            "Permutations" => match self.set_in(one) {
                None => NOTHING,
                Some(from) => {
                    let one = self.function(&from, from.of);
                    self.set(one)
                }
            },
            "RandomElement" => self.member(one),
            "JavaTime" => self.number(),
            "TLCGet" if self.is_count(one) => self.number(),
            // `ToString`, `TLCGet` and others that Qedo has no values for.
            _ => self.unknown(),
        }
    }

    /// A bag with the members of `bag`, or with some of them.
    fn counted(&mut self, bag: TypeId, has_all: bool) -> TypeId {
        let Some(of) = self.function_in(bag) else {
            return NOTHING;
        };
        let count = self.number();
        let from = SetOf {
            of: of.key,
            exact: of.keys.filter(|_| has_all),
            is_from_one: of.is_list && has_all,
        };
        self.function(&from, count)
    }
}

//! What values a place may hold.
//!
//! TLA+ has no types, so a [`Type`] has one part for each kind of value, and several of them may
//! be there. Each fact in it is joined for itself. So it does not matter in which order values are
//! found.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;
use std::rc::Rc;

/// Sets with more members are not kept as constants.
pub const MAX_MEMBERS: usize = 10_000;

/// No type is deeper than this. In a finite model none has to be.
const MAX_DEPTH: usize = 20;

/// A string or a model value. `"a"` and the model value `a` are different.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Name {
    String(Rc<str>),
    Model(Rc<str>),
}

/// A value that is known.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Constant {
    Bool(bool),
    Int(i64),
    Name(Name),
    Set(Constants),
    /// Also tuples and records.
    Function(Rc<BTreeMap<Constant, Constant>>),
}

pub type Constants = Rc<BTreeSet<Constant>>;

/// The values of a kind that has no parts.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Plain<T> {
    #[default]
    No,
    /// Always this one.
    One(T),
    Any,
}

impl<T: PartialEq> Plain<T> {
    fn join(self, other: Plain<T>) -> Plain<T> {
        match (self, other) {
            (Plain::No, one) | (one, Plain::No) => one,
            (Plain::One(one), Plain::One(other)) if one == other => Plain::One(one),
            _ => Plain::Any,
        }
    }
}

/// A place in [`Kinds`]. Equal types have equal places.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TypeId(u32);

/// The type that no value has.
pub const NOTHING: TypeId = TypeId(0);

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Type {
    pub bool: Plain<bool>,
    pub int: Plain<i64>,
    pub names: Rc<BTreeSet<Name>>,
    pub set: Option<SetOf>,
    pub function: Option<FunctionOf>,
    /// Whether there may be values that Qedo has none for, such as text that is put together.
    pub is_unknown: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SetOf {
    pub of: TypeId,
    /// All members, if it is always the same set.
    pub exact: Option<Constants>,
    /// Whether it is always `1..n` for some `n`.
    pub is_from_one: bool,
}

/// Functions, and so also sequences, tuples and records.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FunctionOf {
    pub key: TypeId,
    pub value: TypeId,
    /// The domain, if it is always the same.
    pub keys: Option<Constants>,
    /// Whether the domain is always `1..n` for some `n`.
    pub is_list: bool,
    /// The type of each part, if the domain is always `1..n` with the same `n` and all parts are
    /// known, as in `<<1, 2>>`.
    pub tuple: Option<Rc<[TypeId]>>,
    /// If the domain is always a known set of strings: each such set, with the types of the values.
    pub shapes: Option<Rc<Shapes>>,
    /// Whether some of them are written as records, and not as `[x \in S |-> …]`.
    pub is_record: bool,
}

impl FunctionOf {
    /// The sets of fields, if all of these functions are records. A function without keys is none.
    pub fn records(&self) -> Option<&Rc<Shapes>> {
        let shapes = self.shapes.as_ref()?;
        (self.is_record && !shapes.contains_key(&[][..])).then_some(shapes)
    }
}

pub type Shapes = BTreeMap<Rc<[Rc<str>]>, Rc<[TypeId]>>;

/// All types that there are, each once.
#[derive(Debug)]
pub struct Kinds {
    all: Vec<Rc<Type>>,
    depths: Vec<usize>,
    ids: HashMap<Rc<Type>, TypeId>,
    joined: HashMap<(TypeId, TypeId), TypeId>,
    /// Whether something in them is written as a record.
    with_records: HashMap<TypeId, bool>,
    /// The results of operators, for each list of arguments.
    pub(super) results: HashMap<Box<str>, HashMap<Vec<TypeId>, TypeId>>,
    /// Whether a type was too deep. Something else stands for it.
    pub is_too_deep: bool,
}

impl Default for Kinds {
    fn default() -> Kinds {
        let nothing = Rc::new(Type::default());
        Kinds {
            all: vec![nothing.clone()],
            depths: vec![0],
            ids: HashMap::from([(nothing, NOTHING)]),
            joined: HashMap::new(),
            with_records: HashMap::new(),
            results: HashMap::new(),
            is_too_deep: false,
        }
    }
}

/// The fields of a record.
type Fields = BTreeMap<Rc<str>, TypeId>;

/// How to find out whether a value is of a kind.
pub enum Question {
    /// Whether it is one of these names.
    Names(BTreeSet<Name>),
    Bool,
    /// Whether this field has one of these names.
    Field(Rc<str>, BTreeSet<Name>),
    /// Whether it is a record with only the fields of this kind, which all others have too. These
    /// fields are looked at first, since others may have more names there.
    Fields(Vec<(Vec<Rc<str>>, BTreeSet<Name>)>),
}

impl Kinds {
    pub fn get(&self, id: TypeId) -> &Rc<Type> {
        &self.all[id.0 as usize]
    }

    fn id(&mut self, kind: Type) -> TypeId {
        if let Some(id) = self.ids.get(&kind) {
            return *id;
        }
        let mut inside = Vec::new();
        if let Some(set) = &kind.set {
            inside.push(set.of);
        }
        if let Some(function) = &kind.function {
            inside.extend([function.key, function.value]);
        }
        let depths = inside.iter().map(|id| self.depths[id.0 as usize] + 1);
        let depth = depths.max().unwrap_or(0);
        if depth > MAX_DEPTH {
            self.is_too_deep = true;
            return NOTHING;
        }
        let id = TypeId(self.all.len() as u32);
        let kind = Rc::new(kind);
        self.all.push(kind.clone());
        self.depths.push(depth);
        self.ids.insert(kind, id);
        id
    }

    pub fn bool(&mut self, bool: Plain<bool>) -> TypeId {
        self.id(Type {
            bool,
            ..Type::default()
        })
    }

    pub fn int(&mut self, int: Plain<i64>) -> TypeId {
        self.id(Type {
            int,
            ..Type::default()
        })
    }

    pub fn unknown(&mut self) -> TypeId {
        self.id(Type {
            is_unknown: true,
            ..Type::default()
        })
    }

    pub fn name(&mut self, name: Name) -> TypeId {
        self.id(Type {
            names: Rc::new(BTreeSet::from([name])),
            ..Type::default()
        })
    }

    /// Any sets of such members.
    pub fn set(&mut self, of: TypeId) -> TypeId {
        self.set_of(SetOf {
            of,
            exact: None,
            is_from_one: false,
        })
    }

    pub fn set_of(&mut self, set: SetOf) -> TypeId {
        self.id(Type {
            set: Some(set),
            ..Type::default()
        })
    }

    /// Always this set.
    pub fn exact(&mut self, members: BTreeSet<Constant>) -> TypeId {
        let kinds: Vec<_> = members.iter().map(|one| self.constant(one)).collect();
        let of = self.all(&kinds);
        let is_from_one = is_from_one(&members);
        let exact = (members.len() <= MAX_MEMBERS).then(|| Rc::new(members));
        self.set_of(SetOf {
            of,
            exact,
            is_from_one,
        })
    }

    /// Always this set, where the type of the terms for its members may know that they are records.
    pub fn exact_like(&mut self, members: BTreeSet<Constant>, like: TypeId) -> TypeId {
        let is_empty = members.is_empty();
        let found = self.exact(members);
        match self.get(found).set.clone() {
            Some(own) if !is_empty && own.of != like && self.has_records(like) => {
                self.set_of(SetOf { of: like, ..own })
            }
            _ => found,
        }
    }

    /// Whether something in it is written as a record.
    fn has_records(&mut self, id: TypeId) -> bool {
        if let Some(found) = self.with_records.get(&id) {
            return *found;
        }
        let kind = self.get(id).clone();
        let mut inside: Vec<_> = kind.set.iter().map(|set| set.of).collect();
        let mut found = false;
        if let Some(function) = &kind.function {
            found = function.is_record;
            inside.extend([function.key, function.value]);
        }
        let found = found || inside.into_iter().any(|id| self.has_records(id));
        self.with_records.insert(id, found);
        found
    }

    pub fn function_of(&mut self, function: FunctionOf) -> TypeId {
        self.id(Type {
            function: Some(function),
            ..Type::default()
        })
    }

    /// All functions from a set to such values.
    pub fn function(&mut self, from: &SetOf, value: TypeId) -> TypeId {
        if from.exact.as_ref().is_some_and(|keys| keys.is_empty()) {
            return self.tuple(&[]);
        }
        let strings = from.exact.as_ref().and_then(|keys| strings(keys));
        let shapes = strings.map(|names| {
            let values = vec![value; names.len()];
            Rc::new(Shapes::from([(names, values.into())]))
        });
        self.function_of(FunctionOf {
            key: from.of,
            value,
            keys: from.exact.clone(),
            is_list: from.is_from_one,
            tuple: None,
            shapes,
            is_record: false,
        })
    }

    pub fn list(&mut self, value: TypeId) -> TypeId {
        let key = self.int(Plain::Any);
        self.function_of(FunctionOf {
            key,
            value,
            keys: None,
            is_list: true,
            tuple: None,
            shapes: None,
            is_record: false,
        })
    }

    pub fn tuple(&mut self, parts: &[TypeId]) -> TypeId {
        let places = (1..=parts.len() as i64).map(Constant::Int);
        let keys: BTreeSet<_> = places.collect();
        let key = match parts.len() {
            0 => NOTHING,
            1 => self.int(Plain::One(1)),
            _ => self.int(Plain::Any),
        };
        let value = self.all(parts);
        let shapes = parts.is_empty().then(|| {
            let none: (Rc<[Rc<str>]>, Rc<[TypeId]>) = (Rc::new([]), Rc::new([]));
            Rc::new(Shapes::from([none]))
        });
        self.function_of(FunctionOf {
            key,
            value,
            keys: Some(Rc::new(keys)),
            is_list: true,
            tuple: Some(parts.into()),
            shapes,
            is_record: false,
        })
    }

    pub fn record(&mut self, fields: &Fields) -> TypeId {
        let names: Rc<[_]> = fields.keys().cloned().collect();
        let values: Rc<[_]> = fields.values().copied().collect();
        let strings = names.iter().map(|name| Name::String(name.clone()));
        let strings: BTreeSet<_> = strings.collect();
        let keys = strings.iter().cloned().map(Constant::Name).collect();
        let key = self.id(Type {
            names: Rc::new(strings),
            ..Type::default()
        });
        let value = self.all(&values);
        self.function_of(FunctionOf {
            key,
            value,
            keys: Some(Rc::new(keys)),
            is_list: false,
            tuple: None,
            shapes: Some(Rc::new(Shapes::from([(names, values)]))),
            is_record: true,
        })
    }

    /// The type of one value.
    pub fn constant(&mut self, value: &Constant) -> TypeId {
        match value {
            Constant::Bool(value) => self.bool(Plain::One(*value)),
            Constant::Int(value) => self.int(Plain::One(*value)),
            Constant::Name(name) => self.name(name.clone()),
            Constant::Set(members) => self.exact((**members).clone()),
            Constant::Function(function) => {
                let values = function.values().map(|value| self.constant(value));
                let values: Vec<_> = values.collect();
                let keys: BTreeSet<_> = function.keys().cloned().collect();
                if is_from_one(&keys) {
                    return self.tuple(&values);
                }
                let value = self.all(&values);
                // Nothing says how it is written, but only a record has values of several kinds.
                if let (Some(names), false) = (strings(&keys), self.is_plain(value)) {
                    let fields = names.iter().cloned().zip(values);
                    return self.record(&fields.collect());
                }
                let from = self.exact(keys);
                let from = self.get(from).set.clone().expect("it is a set");
                self.function(&from, value)
            }
        }
    }

    /// The kinds of values in a type that questions can tell apart, each with the question that is
    /// true for it and none of those after it. The last one needs none. Only one kind that cannot be asked for may be
    /// there, else this is the type itself.
    pub fn parts_to_ask(&mut self, of: TypeId) -> Vec<(TypeId, Question)> {
        let mut rest = (**self.get(of)).clone();
        let mut parts = Vec::new();
        let is_string = |name: &&Name| matches!(name, Name::String(_));
        let (strings, models): (BTreeSet<_>, BTreeSet<_>) = rest
            .names
            .iter()
            .cloned()
            .partition(|name| is_string(&name));
        for names in [strings, models] {
            if !names.is_empty() {
                let of = Type {
                    names: Rc::new(names.clone()),
                    ..Type::default()
                };
                parts.push((of, Question::Names(names)));
            }
        }
        rest.names = Rc::default();
        if rest.bool != Plain::No {
            let of = Type {
                bool: rest.bool,
                ..Type::default()
            };
            parts.push((of, Question::Bool));
            rest.bool = Plain::No;
        }
        let kinds = [
            rest.int != Plain::No,
            rest.set.is_some(),
            rest.function.is_some(),
        ];
        if kinds.into_iter().filter(|is_there| *is_there).count() > 1 {
            return vec![(of, Question::Bool)];
        }
        let parts = parts.into_iter();
        let mut parts: Vec<_> = parts
            .map(|(of, question)| (self.id(of), question))
            .collect();
        if let Some(shapes) = self.by_field(&rest) {
            for (fields, question) in shapes {
                parts.push((self.record(&fields), question));
            }
        } else if rest != Type::default() {
            parts.push((self.id(rest), Question::Bool));
        }
        parts
    }

    /// The same for the records in a type. A value of another kind is no record, so nothing asks for
    /// it.
    pub fn records_to_ask(&mut self, of: TypeId) -> Vec<(TypeId, Question)> {
        let only = Type {
            function: self.get(of).function.clone(),
            ..Type::default()
        };
        let only = self.id(only);
        self.parts_to_ask(only)
    }

    /// Records with several sets of fields, if questions can tell them apart.
    fn by_field(&self, of: &Type) -> Option<Vec<(Fields, Question)>> {
        let shapes = of.function.as_ref()?.records()?.iter();
        let mut rest: Vec<Fields> = shapes
            .map(|(names, parts)| names.iter().cloned().zip(parts.iter().copied()).collect())
            .collect();
        let mut all = Vec::new();
        while rest.len() > 1 {
            let mut found = (0..rest.len()).filter_map(|at| Some((at, self.question(at, &rest)?)));
            let (at, question) = found.next()?;
            drop(found);
            all.push((rest.remove(at), question));
        }
        all.push((rest.pop()?, Question::Bool));
        Some(all)
    }

    /// The question that is true for the records at `at`, and for no others of `all`.
    fn question(&self, at: usize, all: &[Fields]) -> Option<Question> {
        let others = || {
            let others = all.iter().enumerate().filter(|(other, _)| *other != at);
            others.map(|(_, fields)| fields)
        };
        for (name, of) in &all[at] {
            let Some(own) = self.only_names(*of) else {
                continue;
            };
            let is_apart = |fields: &Fields| {
                let other = fields.get(name).map(|of| self.get(*of));
                other.is_some_and(|other| other.names.is_disjoint(own))
            };
            if others().all(is_apart) {
                return Some(Question::Field(name.clone(), own.as_ref().clone()));
            }
        }
        let mut first = BTreeMap::new();
        for (name, of) in &all[at] {
            for fields in others() {
                self.guards(*fields.get(name)?, *of, vec![name.clone()], &mut first)?;
            }
        }
        Some(Question::Fields(first.into_iter().collect()))
    }

    // Reconstructing a record to test its shape must be safe even when the
    // other shape allows extra names in a nested record.
    fn guards(
        &self,
        other: TypeId,
        of: TypeId,
        path: Vec<Rc<str>>,
        tests: &mut BTreeMap<Vec<Rc<str>>, BTreeSet<Name>>,
    ) -> Option<()> {
        if self.is_inside(other, of) {
            return Some(());
        }
        if self.only_names(other).is_some() {
            tests.insert(path, self.only_names(of)?.as_ref().clone());
            return Some(());
        }
        let fields = |id| {
            let ty = self.get(id);
            if !self.is_plain(id) {
                return None;
            }
            let shapes = ty.function.as_ref()?.records()?;
            (shapes.len() == 1).then(|| shapes.first_key_value().unwrap())
        };
        let (keys, a) = fields(other)?;
        let (names, b) = fields(of)?;
        if keys != names {
            return None;
        }
        for ((x, y), name) in a.iter().zip(b.iter()).zip(keys.iter()) {
            let mut child = path.clone();
            child.push(name.clone());
            self.guards(*x, *y, child, tests)?;
        }
        Some(())
    }

    /// The names, if there are some and nothing else.
    fn only_names(&self, of: TypeId) -> Option<&Rc<BTreeSet<Name>>> {
        let own = self.get(of);
        let only = Type {
            names: own.names.clone(),
            ..Type::default()
        };
        (**own == only && !own.names.is_empty()).then_some(&own.names)
    }

    /// Whether the type that Qedo gets for `of` has all values of `other`.
    fn is_inside(&self, other: TypeId, of: TypeId) -> bool {
        let (a, b) = (self.get(other), self.get(of));
        let sets = match (&a.set, &b.set) {
            (Some(a), Some(b)) => self.is_inside(a.of, b.of),
            (a, _) => a.is_none(),
        };
        let functions = match (&a.function, &b.function) {
            (Some(a), Some(b)) => {
                // Without the values it says which keys there are.
                let rest = |of: &FunctionOf| FunctionOf {
                    value: NOTHING,
                    ..of.clone()
                };
                rest(a) == rest(b) && self.is_inside(a.value, b.value)
            }
            (a, _) => a.is_none(),
        };
        (a.bool == Plain::No || b.bool != Plain::No)
            && (a.int == Plain::No || b.int != Plain::No)
            && a.names.is_subset(&b.names)
            && sets
            && functions
    }

    /// Whether all its values are of one kind.
    fn is_plain(&self, id: TypeId) -> bool {
        let kind = self.get(id);
        let kinds = [
            kind.bool != Plain::No,
            kind.int != Plain::No,
            !kind.names.is_empty(),
            kind.set.is_some(),
            kind.function.is_some(),
            kind.is_unknown,
        ];
        kinds.into_iter().filter(|is_there| *is_there).count() <= 1
    }

    /// The value, if this is always the same one.
    pub fn known(&self, id: TypeId) -> Option<Constant> {
        let kind = self.get(id);
        let Type {
            bool,
            int,
            names,
            set,
            function,
            is_unknown,
        } = &**kind;
        if *is_unknown {
            return None;
        }
        let mut found = Vec::new();
        match bool {
            Plain::No => {}
            Plain::One(value) => found.push(Constant::Bool(*value)),
            Plain::Any => return None,
        }
        match int {
            Plain::No => {}
            Plain::One(value) => found.push(Constant::Int(*value)),
            Plain::Any => return None,
        }
        // Two of them are enough to see that there are several.
        found.extend(names.iter().take(2).cloned().map(Constant::Name));
        if let Some(set) = set {
            found.push(Constant::Set(set.exact.clone()?));
        }
        if let Some(function) = function {
            let keys = function.keys.as_ref()?;
            let one_shape = function.shapes.as_ref().filter(|shapes| shapes.len() == 1);
            let shape = one_shape.and_then(|shapes| shapes.values().next());
            let values: Vec<_> = match function.tuple.as_ref().or(shape) {
                // The keys of a record are in the order of its names.
                Some(parts) => parts
                    .iter()
                    .map(|part| self.known(*part))
                    .collect::<Option<_>>()?,
                None => {
                    let value = self.known(function.value)?;
                    vec![value; keys.len()]
                }
            };
            let pairs = keys.iter().cloned().zip(values);
            found.push(Constant::Function(Rc::new(pairs.collect())));
        }
        match found.len() {
            1 => found.pop(),
            _ => None,
        }
    }

    pub fn all(&mut self, kinds: &[TypeId]) -> TypeId {
        // By halves, as to add thousands of names one by one copies them each time.
        match kinds {
            [] => NOTHING,
            [one] => *one,
            _ => {
                let (a, b) = kinds.split_at(kinds.len() / 2);
                let (a, b) = (self.all(a), self.all(b));
                self.join(a, b)
            }
        }
    }

    /// The type of what has one of these types.
    pub fn join(&mut self, one: TypeId, other: TypeId) -> TypeId {
        if one == other {
            return one;
        }
        let pair = (one.min(other), one.max(other));
        if let Some(id) = self.joined.get(&pair) {
            return *id;
        }
        let (a, b) = (self.get(one).clone(), self.get(other).clone());
        let set = match (&a.set, &b.set) {
            (Some(a), Some(b)) => Some(SetOf {
                of: self.join(a.of, b.of),
                exact: same(&a.exact, &b.exact),
                is_from_one: a.is_from_one && b.is_from_one,
            }),
            (a, b) => a.clone().or(b.clone()),
        };
        let function = match (&a.function, &b.function) {
            (Some(a), Some(b)) => Some(self.join_functions(a, b)),
            (a, b) => a.clone().or(b.clone()),
        };
        let names = match a.names.is_superset(&b.names) {
            true => a.names.clone(),
            false => Rc::new(a.names.union(&b.names).cloned().collect()),
        };
        let id = self.id(Type {
            bool: a.bool.join(b.bool),
            int: a.int.join(b.int),
            names,
            set,
            function,
            is_unknown: a.is_unknown || b.is_unknown,
        });
        self.joined.insert(pair, id);
        id
    }

    fn join_functions(&mut self, a: &FunctionOf, b: &FunctionOf) -> FunctionOf {
        let tuple = match (&a.tuple, &b.tuple) {
            (Some(a), Some(b)) if a.len() == b.len() => Some(self.each(a, b)),
            _ => None,
        };
        let shapes = match (&a.shapes, &b.shapes) {
            (Some(a), Some(b)) => {
                let mut all = (**a).clone();
                for (names, values) in &**b {
                    let joined = match all.get(names) {
                        Some(own) => self.each(own, values),
                        None => values.clone(),
                    };
                    all.insert(names.clone(), joined);
                }
                Some(Rc::new(all))
            }
            _ => None,
        };
        FunctionOf {
            key: self.join(a.key, b.key),
            value: self.join(a.value, b.value),
            keys: same(&a.keys, &b.keys),
            is_list: a.is_list && b.is_list,
            tuple,
            shapes,
            is_record: a.is_record || b.is_record,
        }
    }

    fn each(&mut self, a: &[TypeId], b: &[TypeId]) -> Rc<[TypeId]> {
        let pairs = a.iter().zip(b);
        pairs.map(|(a, b)| self.join(*a, *b)).collect()
    }
}

impl fmt::Display for Constant {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let list = |items: Vec<String>| items.join(", ");
        match self {
            Constant::Bool(value) => write!(f, "{}", if *value { "TRUE" } else { "FALSE" }),
            Constant::Int(value) => write!(f, "{value}"),
            Constant::Name(Name::String(text)) => write!(f, "\"{text}\""),
            Constant::Name(Name::Model(name)) => write!(f, "{name}"),
            Constant::Set(members) => {
                write!(
                    f,
                    "{{{}}}",
                    list(members.iter().map(Constant::to_string).collect())
                )
            }
            Constant::Function(function) => {
                let pairs = function
                    .iter()
                    .map(|(key, value)| format!("{key} :> {value}"));
                write!(f, "({})", list(pairs.collect()))
            }
        }
    }
}

impl Kinds {
    /// For tests: all that is known.
    pub fn show(&self, id: TypeId) -> String {
        let Type {
            bool,
            int,
            names,
            set,
            function,
            is_unknown,
        } = &**self.get(id);
        let mut all = Vec::new();
        match bool {
            Plain::No => {}
            Plain::One(value) => all.push(Constant::Bool(*value).to_string()),
            Plain::Any => all.push("bool".to_string()),
        }
        match int {
            Plain::No => {}
            Plain::One(value) => all.push(value.to_string()),
            Plain::Any => all.push("int".to_string()),
        }
        all.extend(
            names
                .iter()
                .map(|name| Constant::Name(name.clone()).to_string()),
        );
        let domain = |of: TypeId, exact: &Option<Constants>, is_from_one: bool| match exact {
            Some(members) if members.len() <= 5 => Constant::Set(members.clone()).to_string(),
            Some(members) => format!("{} members of {}", members.len(), self.show(of)),
            None if is_from_one => "1..n".to_string(),
            None => format!("some of ({})", self.show(of)),
        };
        if let Some(set) = set {
            all.push(match &set.exact {
                None if !set.is_from_one => format!("set of ({})", self.show(set.of)),
                _ => format!("set {}", domain(set.of, &set.exact, set.is_from_one)),
            });
        }
        if let Some(function) = function {
            let parts = |parts: &[TypeId]| -> Vec<String> {
                parts.iter().map(|part| self.show(*part)).collect()
            };
            let from = domain(function.key, &function.keys, function.is_list);
            if let Some(tuple) = &function.tuple {
                all.push(format!("<<{}>>", parts(tuple).join(", ")));
            } else if let Some(shapes) = &function.shapes {
                for (names, values) in &**shapes {
                    let fields = names.iter().zip(parts(values));
                    let fields: Vec<_> = fields
                        .map(|(name, part)| format!("{name}: {part}"))
                        .collect();
                    all.push(format!("[{}]", fields.join(", ")));
                }
            } else if function.is_list && function.keys.is_none() {
                all.push(format!("list of ({})", self.show(function.value)));
            } else {
                all.push(format!("map {from} to ({})", self.show(function.value)));
            }
        }
        if *is_unknown {
            all.push("unknown".to_string());
        }
        match all.is_empty() {
            true => "nothing".to_string(),
            false => all.join(" | "),
        }
    }
}

fn same(a: &Option<Constants>, b: &Option<Constants>) -> Option<Constants> {
    a.clone().filter(|_| a == b)
}

fn is_from_one(members: &BTreeSet<Constant>) -> bool {
    let places = (1..).map(Constant::Int);
    members.iter().zip(places).all(|(own, place)| *own == place)
}

/// The members, if all are strings.
fn strings(members: &BTreeSet<Constant>) -> Option<Rc<[Rc<str>]>> {
    let string = |member: &Constant| match member {
        Constant::Name(Name::String(name)) => Some(name.clone()),
        _ => None,
    };
    members.iter().map(string).collect()
}

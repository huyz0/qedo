//! The rules of an older version of a model, asked of the model as it is now.
//!
//! A change can make a rule weaker, so that the model still passes. [`compare`]
//! finds the rules that the model no longer has as they were:
//!
//! ```text
//! older version                     now
//! def most = 3                      def most = 5
//! expect "few": always n <= most    expect "few": always n <= most
//! ```
//!
//! [`Asked::model`] is the new model with these rules in place of its own. What
//! happens is up to the new model: its variables, steps, types and channels,
//! and the constants that they use. A definition, or a constant that only rules
//! use, comes along as it was if it differs now, here as `old.most`.

use crate::ast::*;
use crate::modules::{self, Kind, Kinds, Sources};
use crate::outline::outline;
use crate::refine::Load;
use crate::Diagnostic;
use std::collections::{BTreeMap, BTreeSet};

/// What became of a rule of the older version.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Now {
    /// No rule has its name or its text.
    Removed,
    /// The rule of this name says something else.
    Reworded,
    /// The rule reads the same, but something that it uses is defined in
    /// another way.
    Redefined,
}

/// A piece of the older version or of the new one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Piece {
    pub text: String,
    /// `line 3`, or `lock.qed, line 3` for all but the new model's own file.
    pub place: Option<String>,
}

/// A rule of the older version that the model does not have as it was.
#[derive(Clone, Debug)]
pub struct Rule {
    pub name: String,
    pub piece: Piece,
    pub now: Now,
    /// Why it cannot be asked of the new model.
    pub why_not: Option<String>,
    /// The definitions of the older version that it names and that differ now.
    needs: BTreeSet<String>,
    item: Item,
}

impl Rule {
    /// Whether `span` is in this rule, in a model that [`Asked::model`] gives.
    pub fn has(&self, span: crate::Span) -> bool {
        self.item.span.start <= span.start && span.end <= self.item.span.end
    }

    /// Whether it follows what happens with variables of its own, so that a
    /// mistake in it can end a check.
    pub fn is_monitor(&self) -> bool {
        matches!(self.item.kind, ItemKind::Monitor(_))
    }
}

/// What became of a [`Premise`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Change {
    Removed,
    Added,
    /// It reads the same, but a definition that it uses differs.
    Redefined,
}

/// Something that the older version or the new one assumes, or how far its
/// check goes: `assume`, `fair`, `done when` and the lines of `check:`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Premise {
    pub piece: Piece,
    pub now: Change,
}

/// What [`compare`] finds.
#[derive(Clone, Debug)]
pub struct Asked {
    pub rules: Vec<Rule>,
    pub premises: Vec<Premise>,
    /// The new model without its rules.
    base: Model,
    /// Definitions of the older version, by the name that they had there.
    kept: BTreeMap<String, Kept>,
}

/// A definition of the older version that comes along.
#[derive(Clone, Debug)]
struct Kept {
    item: Item,
    /// Where it is among the declarations of the older version. A constant
    /// can use the values of one before it.
    at: usize,
    needs: BTreeSet<String>,
}

impl Asked {
    /// The new model with those rules that `pick` wants, in place of its own.
    pub fn model(&self, pick: impl Fn(&Rule) -> bool) -> Model {
        let mut model = self.base.clone();
        let picked: Vec<&Rule> = self.rules.iter().filter(|r| pick(r)).collect();
        let mut open: Vec<&String> = picked.iter().flat_map(|r| &r.needs).collect();
        let mut needs = BTreeSet::new();
        while let Some(name) = open.pop() {
            if needs.insert(name) {
                open.extend(&self.kept[name].needs);
            }
        }
        let mut kept: Vec<&Kept> = needs.into_iter().map(|name| &self.kept[name]).collect();
        kept.sort_by_key(|kept| kept.at);
        model.items.extend(kept.iter().map(|k| k.item.clone()));
        model.items.extend(picked.iter().map(|r| r.item.clone()));
        model
    }
}

/// The rules of the older version at `path` that the model `new` does not have
/// as they were. `load` reads the modules of each. Problems are placed in `new`.
pub fn compare(
    new: (&str, Option<Load>),
    path: &str,
    old: (&str, Option<Load>),
) -> Result<Asked, Vec<Diagnostic>> {
    let (src, load) = new;
    let mut parsed = crate::parse(src);
    if !parsed.has_errors() {
        let model = &mut parsed.model;
        let errors = modules::expand(model, src.len(), load);
        let placed = errors.into_iter().map(|e| model.place(e));
        parsed.diagnostics.extend(placed);
    }
    if parsed.has_errors() {
        return Err(parsed.diagnostics);
    }
    let mut new = parsed.model;
    let parsed = modules::read_beside(&new, src.len(), path, old.0, old.1);
    if parsed.has_errors() {
        return Err(parsed.diagnostics);
    }
    let mut old = parsed.model;
    let sides = [Side::of(&mut old), Side::of(&mut new)];
    new.files.append(&mut old.files);
    let sources = Sources::new(src, &new);
    Ok(Comparison::of(sides, sources).asked(&old, new))
}

/// Whether an item is a rule, which nothing that happens depends on.
fn is_rule(item: &Item) -> bool {
    matches!(
        item.kind,
        ItemKind::Expect { .. }
            | ItemKind::Scenario { .. }
            | ItemKind::Monitor(_)
            | ItemKind::Refines { .. }
    )
}

/// The text of a declaration without comments, places and the name of a rule.
fn meaning(item: &Item) -> String {
    let mut item = item.clone();
    match &mut item.kind {
        ItemKind::Expect { name, .. } | ItemKind::Scenario { name, .. } => name.value.clear(),
        ItemKind::Monitor(m) => m.name.value.clear(),
        _ => {}
    }
    let items = vec![item];
    outline(&Model {
        items,
        ..Model::default()
    })
}

/// What a rule is called, with its kind.
fn title(item: &Item) -> (u8, &str) {
    match &item.kind {
        ItemKind::Expect { name, .. } => (0, &name.value),
        ItemKind::Scenario { name, .. } => (1, &name.value),
        ItemKind::Monitor(m) => (2, &m.name.value),
        ItemKind::Refines { path, .. } => (3, &path.value),
        _ => unreachable!("only rules have a title"),
    }
}

/// A definition or constant.
struct Def {
    item: Item,
    at: usize,
    meaning: String,
    /// The declarations that it uses.
    met: BTreeSet<String>,
}

/// What one of the two versions declares.
struct Side {
    kinds: Kinds,
    /// `.x` for all that a copy of an actor or a record can have.
    parts: BTreeSet<String>,
    defs: BTreeMap<String, Def>,
    /// The constant that declares a value, as in `const Names = {ana, ben}`.
    listed: BTreeMap<String, String>,
    /// What decides what can happen or what is checked.
    driving: BTreeSet<String>,
    /// The constants that `check:` gives several values.
    swept: BTreeSet<String>,
}

impl Side {
    fn of(model: &mut Model) -> Side {
        let kinds = modules::kinds(&mut model.items);
        let mut listed = modules::value_sources(&mut model.items);
        let none = BTreeMap::new();
        let mut defs = BTreeMap::new();
        let mut open = vec![];
        let mut swept = BTreeSet::new();
        for (at, item) in model.items.iter_mut().enumerate() {
            let skipped = matches!(item.kind, ItemKind::View(_) | ItemKind::Model(_));
            if skipped || is_rule(item) {
                continue;
            }
            let met = modules::meet(&mut item.kind, &kinds, &none);
            if let ItemKind::Const { name, .. } | ItemKind::Def(DefDecl { name, .. }) = &item.kind {
                let name = name.name.clone();
                let def = Def {
                    meaning: meaning(item),
                    item: item.clone(),
                    at,
                    met,
                };
                defs.insert(name, def);
                continue;
            }
            if let ItemKind::Check(lines) = &item.kind {
                swept.extend(lines.iter().filter_map(|line| match line {
                    CheckItem::Sweep { name, .. } => Some(name.name.clone()),
                    CheckItem::Setting { .. } => None,
                }));
            }
            open.extend(met);
        }
        open.extend(swept.iter().cloned());
        // The other names are values of a type, or constants.
        listed.retain(|name, source| {
            defs.contains_key(source) && kinds.get(name) == Some(&Kind::Value)
        });
        let mut side = Side {
            parts: modules::parts(&model.items),
            kinds,
            defs,
            listed,
            driving: BTreeSet::new(),
            swept,
        };
        while let Some(name) = open.pop() {
            if side.driving.insert(name.clone()) {
                let def = side.defs.get(&name);
                open.extend(def.iter().flat_map(|def| def.met.iter().cloned()));
                open.extend(side.listed.get(&name).cloned());
            }
        }
        side
    }

    /// The names in `met`. With a value goes the constant that declares it.
    fn uses(&self, met: &BTreeSet<String>) -> BTreeSet<String> {
        let listed = met.iter().filter_map(|name| self.listed.get(name));
        met.iter().chain(listed).cloned().collect()
    }
}

struct Comparison {
    old: Side,
    new: Side,
    sources: Sources,
    /// The definitions of the older version that a rule takes along, because
    /// they or something in them differ now.
    differ: BTreeSet<String>,
    /// The constants that say how large the model is. The new model has them.
    given: BTreeSet<String>,
    /// What is a variable in one version and a definition in the other, and
    /// what uses that.
    shifted: BTreeSet<String>,
    /// The name of each definition in `differ` beside the new model, and of
    /// each value that only these declare.
    names: BTreeMap<String, String>,
}

/// Everything in `start`, and what uses it, however far away, with what
/// `start` says about the first of them.
fn users<T: Clone>(
    start: BTreeMap<String, T>,
    all: impl Iterator<Item = (String, BTreeSet<String>)>,
) -> BTreeMap<String, T> {
    let mut by: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (user, used) in all {
        for name in used {
            by.entry(name).or_default().push(user.clone());
        }
    }
    let mut open: Vec<String> = start.keys().cloned().collect();
    let mut found = start;
    while let Some(name) = open.pop() {
        for user in by.remove(&name).unwrap_or_default() {
            if !found.contains_key(&user) {
                found.insert(user.clone(), found[&name].clone());
                open.push(user);
            }
        }
    }
    found
}

impl Comparison {
    fn of([mut old, new]: [Side; 2], sources: Sources) -> Comparison {
        // A value that is still there needs no constant to declare it.
        old.listed
            .retain(|name, _| new.kinds.get(name) != Some(&Kind::Value));
        // A constant that steps use says how large the model is.
        let is_given = |name: &&String| {
            old.kinds.get(*name) == Some(&Kind::Const)
                && new.kinds.get(*name) == Some(&Kind::Const)
                && (old.driving.contains(*name) || new.driving.contains(*name))
        };
        let given: BTreeSet<String> = old.defs.keys().filter(is_given).cloned().collect();
        let defs = || old.defs.iter().filter(|(name, _)| !given.contains(*name));
        let used = || defs().map(|(name, def)| (name.clone(), old.uses(&def.met)));
        let differs = |(name, def): &(&String, &Def)| {
            let now = new.defs.get(*name);
            now.is_none_or(|now| now.meaning != def.meaning)
        };
        let changed = defs().filter(differs).map(|(name, _)| (name.clone(), ()));
        let differ: BTreeSet<String> = users(changed.collect(), used()).into_keys().collect();
        let shifts = |(name, kind): &(&String, &Kind)| {
            let now = new.kinds.get(*name);
            !differ.contains(*name) && now.is_some_and(|now| now != *kind)
        };
        let shifts = old.kinds.iter().filter(shifts);
        let shifts = shifts.map(|(name, _)| (name.clone(), ()));
        let shifted = users(shifts.collect(), used()).into_keys().collect();

        // No name of either version starts like this.
        let taken = |prefix: &str| {
            let mut all = old.kinds.keys().chain(new.kinds.keys());
            all.any(|name| name.starts_with(prefix))
        };
        let mut prefix = "old.".to_owned();
        while taken(&prefix) {
            prefix.insert_str(0, "older_");
        }
        let place = |name: &String| (name.clone(), format!("{prefix}{name}"));
        // Without another name, a value could take the place of a new name in
        // a pattern of the new model.
        let alone = |(_, source): &(&String, &String)| differ.contains(*source);
        let values = old.listed.iter().filter(alone).map(|(name, _)| name);
        Comparison {
            names: differ.iter().chain(values).map(place).collect(),
            differ,
            given,
            shifted,
            old,
            new,
            sources,
        }
    }

    fn piece(&self, span: crate::Span) -> Piece {
        let (text, place) = self.sources.read(span).unwrap_or_default();
        Piece {
            text: text.trim().to_owned(),
            place,
        }
    }

    fn asked(self, old: &Model, new: Model) -> Asked {
        let mut known = self.new.kinds.clone();
        for (name, place) in &self.names {
            known.insert(place.clone(), self.old.kinds[name]);
        }
        let all = self.old.kinds.keys().map(|name| {
            let place = self.names.get(name).unwrap_or(name);
            (name.clone(), place.clone())
        });
        let beside = Beside {
            map: all.collect(),
            known,
            old: &self.old,
            new: &self.new,
        };
        let mut kept = BTreeMap::new();
        // Why a rule with this definition would not say the same.
        let mut lost: BTreeMap<String, String> = BTreeMap::new();
        let defs = self.old.defs.iter();
        let defs: Vec<_> = defs
            .filter(|(name, _)| !self.given.contains(*name))
            .collect();
        for (name, def) in &defs {
            let mut item = def.item.clone();
            // It had several values, of which the new model says nothing.
            let swept = self.old.swept.contains(*name);
            let swept = swept.then(|| format!("`{name}` is not a constant of the model any more"));
            let why = swept.or(beside.place(&mut item).1);
            if let Some(why) = why.or_else(|| self.mixed(def)) {
                lost.insert(name.to_string(), why);
            }
            if self.differ.contains(*name) {
                let place = &self.names[*name];
                if let Some((name, _)) = modules::declares(&mut item.kind) {
                    name.name.clone_from(place);
                }
                let (needs, at) = (self.needs(&def.met), def.at);
                kept.insert(name.to_string(), Kept { item, at, needs });
            }
        }
        let used = defs
            .iter()
            .map(|(name, def)| (name.to_string(), self.old.uses(&def.met)));
        let lost = users(lost, used);

        let (rules, base): (Vec<Item>, Vec<Item>) = new.items.iter().cloned().partition(is_rule);
        let texts: BTreeSet<String> = rules.iter().map(meaning).collect();
        let titles: BTreeSet<_> = rules.iter().map(title).collect();
        let changed = old.items.iter().filter(|i| is_rule(i)).filter_map(|item| {
            let mut asked = item.clone();
            let (met, why) = beside.place(&mut asked);
            let needs = self.needs(&met);
            let why = why.or_else(|| met.iter().find_map(|name| lost.get(name).cloned()));
            let same = texts.contains(&meaning(item));
            let refines = matches!(item.kind, ItemKind::Refines { .. });
            let as_it_was = needs.is_empty() && why.is_none() && met.is_disjoint(&self.shifted);
            if same && as_it_was {
                return None;
            }
            Some(Rule {
                name: title(item).1.to_owned(),
                piece: self.piece(item.span),
                now: match (same, titles.contains(&title(item))) {
                    (true, _) => Now::Redefined,
                    (false, true) => Now::Reworded,
                    (false, false) => Now::Removed,
                },
                why_not: match refines {
                    true => Some("`refines` of an older version is not checked".into()),
                    false => why,
                },
                needs,
                item: asked,
            })
        });
        Asked {
            rules: changed.collect(),
            premises: self.premises(old, &new),
            base: Model { items: base, ..new },
            kept,
        }
    }

    /// Why a constant cannot come along that lists some values of the new model
    /// and some that it does not have any more. It would have to declare these.
    fn mixed(&self, def: &Def) -> Option<String> {
        let is_value = |name: &&String| self.old.kinds.get(*name) == Some(&Kind::Value);
        let values = def.met.iter().filter(is_value);
        let (own, there): (Vec<_>, Vec<_>) =
            values.partition(|name| self.names.contains_key(*name));
        let is_const = matches!(def.item.kind, ItemKind::Const { .. });
        let name = own.first().filter(|_| is_const && !there.is_empty())?;
        Some(format!("`{name}` is not in the model any more"))
    }

    /// What must come along with something that uses these names.
    fn needs(&self, met: &BTreeSet<String>) -> BTreeSet<String> {
        let uses = self.old.uses(met);
        uses.intersection(&self.differ).cloned().collect()
    }

    fn premises(&self, old: &Model, new: &Model) -> Vec<Premise> {
        let [old, new] = [old, new].map(|model| {
            let items = model.items.iter().flat_map(premises);
            let texts = items.map(|item| (meaning(&item), item));
            texts.collect::<Vec<_>>()
        });
        let [before, now] = [&old, &new].map(|all| {
            let texts = all.iter().map(|(text, _)| text);
            texts.collect::<BTreeSet<_>>()
        });
        let premise = |item: &Item, now| Premise {
            piece: self.piece(item.span),
            now,
        };
        let mut all = vec![];
        for (text, item) in &old {
            let met = modules::meet(&mut item.kind.clone(), &self.old.kinds, &BTreeMap::new());
            if !now.contains(text) {
                all.push(premise(item, Change::Removed));
            } else if !met.is_disjoint(&self.differ) || !met.is_disjoint(&self.shifted) {
                all.push(premise(item, Change::Redefined));
            }
        }
        let added = new.iter().filter(|(text, _)| !before.contains(text));
        all.extend(added.map(|(_, item)| premise(item, Change::Added)));
        all
    }
}

/// The older version beside the new model.
struct Beside<'s> {
    old: &'s Side,
    new: &'s Side,
    /// The new name of each declaration of the older version.
    map: BTreeMap<String, String>,
    /// Everything that is declared.
    known: Kinds,
}

impl Beside<'_> {
    /// Gives the names in `item` those that they have beside the new model.
    /// Returns what it uses, by the older names, and why it would not say the
    /// same there.
    fn place(&self, item: &mut Item) -> (BTreeSet<String>, Option<String>) {
        let met = modules::meet(&mut item.kind, &self.old.kinds, &self.map);
        let place = |name: &String| self.map.get(name).unwrap_or(name).clone();
        // A name in a pattern stands for any value unless it is declared, and
        // a built-in function gives way to a declared one.
        let now = modules::meet(&mut item.kind, &self.known, &BTreeMap::new());
        let before = met.iter().map(place).collect();
        let captured = now.symmetric_difference(&before).next().cloned();
        let gone = met.iter().find(|name| {
            self.old.kinds.contains_key(*name) && !self.known.contains_key(&place(name))
                || self.old.parts.contains(*name) && !self.new.parts.contains(*name)
        });
        let is_other = |name: &&String| {
            let [was, now] = [self.old.kinds.get(*name), self.known.get(&place(name))];
            was != now && !(was.is_some_and(is_read) && now.is_some_and(is_read))
        };
        let gone = gone.map(|name| name.trim_start_matches('.'));
        let why = match (gone, met.iter().find(is_other).cloned().or(captured)) {
            (Some(name), _) => Some(format!("`{name}` is not in the model any more")),
            (_, Some(name)) => Some(format!("`{name}` means something else now")),
            _ => None,
        };
        (met, why)
    }
}

/// Whether a rule can use the name of this kind for what it is just then.
fn is_read(kind: &Kind) -> bool {
    matches!(kind, Kind::Var | Kind::Def)
}

/// What an item assumes, each by itself.
fn premises(item: &Item) -> Vec<Item> {
    match &item.kind {
        ItemKind::Assume(_)
        | ItemKind::Fair { .. }
        | ItemKind::DoneWhen(_)
        | ItemKind::PauseWhen(_) => vec![item.clone()],
        ItemKind::Check(lines) => {
            let alone = |line: &CheckItem| {
                let (CheckItem::Sweep { span, .. } | CheckItem::Setting { span, .. }) = line;
                let kind = ItemKind::Check(vec![line.clone()]);
                Item { kind, span: *span }
            };
            lines.iter().map(alone).collect()
        }
        _ => vec![],
    }
}

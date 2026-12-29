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
use crate::modules::{self, Kind, Kinds, Met, Sources};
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

/// Something that the older version or the new one assumes, or how far its
/// check goes: `assume`, `fair`, `done when` and the lines of `check:`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Premise {
    pub piece: Piece,
    /// Whether the new model has it, and the older version does not.
    pub added: bool,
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
        let kept = needs.into_iter().map(|name| self.kept[name].item.clone());
        model.items.extend(kept);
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
    meaning: String,
    met: Met,
}

/// What one of the two versions declares.
struct Side {
    kinds: Kinds,
    defs: BTreeMap<String, Def>,
    /// The constant that declares a value, as in `const Names = {ana, ben}`.
    listed: BTreeMap<String, String>,
    /// The definitions of actors: by their name, and then that of the actor.
    members: BTreeMap<String, BTreeMap<String, (String, Met)>>,
    /// The constants that decide what can happen or what is checked.
    driving: BTreeSet<String>,
}

impl Side {
    fn of(model: &mut Model) -> Side {
        let kinds = modules::kinds(&mut model.items);
        let none = BTreeMap::new();
        let mut side = Side {
            listed: modules::value_sources(&mut model.items),
            defs: BTreeMap::new(),
            members: BTreeMap::new(),
            driving: BTreeSet::new(),
            kinds,
        };
        let mut open = vec![];
        for item in &mut model.items {
            if is_rule(item) {
                continue;
            }
            let mut met = modules::meet(&mut item.kind, &side.kinds, &none);
            match &mut item.kind {
                ItemKind::Const { name, .. } | ItemKind::Def(DefDecl { name, .. }) => {
                    let name = name.name.clone();
                    let def = Def {
                        meaning: meaning(item),
                        item: item.clone(),
                        met,
                    };
                    side.defs.insert(name, def);
                    continue;
                }
                ItemKind::Actor(actor) => {
                    for (def, met) in modules::members(actor, &side.kinds) {
                        let name = def.name.name.clone();
                        let span = def.span;
                        let kind = ItemKind::Def(def);
                        let text = meaning(&Item { kind, span });
                        let of = side.members.entry(name).or_default();
                        of.insert(actor.name.name.clone(), (text, met));
                    }
                    // Some of its definitions may be there only for rules.
                    let mut steps = actor.clone();
                    let is_def = |item: &ActorItem| matches!(item, ActorItem::Def(_));
                    steps.items.retain(|item| !is_def(item));
                    met = modules::meet(&mut ItemKind::Actor(steps), &side.kinds, &none);
                }
                ItemKind::Check(lines) => {
                    for line in lines {
                        if let CheckItem::Sweep { name, .. } = line {
                            open.push(name.name.clone());
                        }
                    }
                }
                ItemKind::View(_) | ItemKind::Model(_) => continue,
                _ => {}
            }
            open.extend(met.names);
            open.extend(met.parts);
        }
        side.driving = side.reach(open);
        side
    }

    /// The names in `met`. With a value goes the constant that declares it.
    fn uses(&self, met: &Met) -> BTreeSet<String> {
        let listed = met.names.iter().filter_map(|name| self.listed.get(name));
        met.names.iter().chain(listed).cloned().collect()
    }

    /// `open`, and what the definitions and constants among them use.
    fn reach(&self, mut open: Vec<String>) -> BTreeSet<String> {
        let mut all = BTreeSet::new();
        while let Some(name) = open.pop() {
            if !all.insert(name.clone()) {
                continue;
            }
            let own = self.members.get(&name).into_iter().flatten();
            let own = own.map(|(_, (_, met))| met);
            for met in self
                .defs
                .get(&name)
                .map(|def| &def.met)
                .into_iter()
                .chain(own)
            {
                open.extend(met.names.union(&met.parts).cloned());
            }
            open.extend(self.listed.get(&name).cloned());
        }
        all
    }
}

struct Comparison {
    old: Side,
    new: Side,
    sources: Sources,
    /// The definitions of the older version that a rule takes along, because
    /// they or something in them differ now.
    differ: BTreeSet<String>,
    /// The definitions of actors that differ now. They belong to an actor of
    /// the new model, so the old ones cannot come along.
    odd: BTreeSet<String>,
    /// The name of each definition in `differ` beside the new model.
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
    fn of([old, new]: [Side; 2], sources: Sources) -> Comparison {
        // A constant that steps use says how large the model is.
        let given = |name: &String| {
            old.kinds.get(name) == Some(&Kind::Const)
                && new.kinds.contains_key(name)
                && (old.driving.contains(name) || new.driving.contains(name))
        };
        let own = |(name, _): &(&String, &Def)| !given(name);
        let same = |(name, def): &(&String, &Def)| {
            let now = new.defs.get(*name);
            now.is_some_and(|now| now.meaning == def.meaning)
        };
        let defs = || old.defs.iter().filter(own);
        let changed = defs().filter(|d| !same(d));
        let changed = changed.map(|(name, _)| (name.clone(), ()));
        let used = defs().map(|(name, def)| (name.clone(), old.uses(&def.met)));
        let differ: BTreeSet<String> = users(changed.collect(), used).into_keys().collect();

        let mut odd = BTreeMap::new();
        for (name, actors) in &old.members {
            let now = new.members.get(name);
            let other = |(actor, (text, met)): (&String, &(String, Met))| {
                let now = now.and_then(|now| now.get(actor));
                now.is_some_and(|(now, _)| now != text) || !differ.is_disjoint(&old.uses(met))
            };
            if actors.iter().any(other) {
                odd.insert(name.clone(), ());
            }
        }
        let parts = old.members.iter().map(|(name, actors)| {
            let parts = actors.values().flat_map(|(_, met)| met.parts.clone());
            (name.clone(), parts.collect())
        });
        let odd = users(odd, parts).into_keys().collect();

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
        Comparison {
            names: differ.iter().map(place).collect(),
            differ,
            odd,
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
        let mut kept = BTreeMap::new();
        for (name, place) in &self.names {
            let mut item = self.old.defs[name].item.clone();
            modules::declare_as(&mut item.kind, &|_| place.clone());
            let needs = self.needs(&self.old.defs[name].met);
            kept.insert(name.clone(), Kept { item, needs });
        }
        let mut known = self.new.kinds.clone();
        let mut along: Vec<Item> = kept.values().map(|k| k.item.clone()).collect();
        for (name, kind) in modules::kinds(&mut along) {
            known.entry(name).or_insert(kind);
        }
        let all = self.old.kinds.keys().map(|name| {
            let place = self.names.get(name).unwrap_or(name);
            (name.clone(), place.clone())
        });
        let beside = Beside {
            map: all.collect(),
            known,
            old: &self.old,
        };
        // Why a rule with this definition would not say the same.
        let defs = &self.old.defs;
        let odd = defs
            .iter()
            .filter_map(|(name, def)| Some((name.clone(), self.odd_part(&def.met)?)));
        let mut lost: BTreeMap<String, String> = odd.collect();
        for (name, kept) in &mut kept {
            if let (_, Some(why)) = beside.place(&mut kept.item) {
                lost.insert(name.clone(), why);
            }
        }
        let used = defs
            .iter()
            .map(|(name, def)| (name.clone(), self.old.uses(&def.met)));
        let lost = users(lost, used);

        let (rules, base): (Vec<Item>, Vec<Item>) = new.items.iter().cloned().partition(is_rule);
        let texts: BTreeSet<String> = rules.iter().map(meaning).collect();
        let titles: BTreeSet<_> = rules.iter().map(title).collect();
        let changed = old.items.iter().filter(|i| is_rule(i)).filter_map(|item| {
            let mut asked = item.clone();
            let (met, why) = beside.place(&mut asked);
            let needs = self.needs(&met);
            let why = why
                .or_else(|| self.odd_part(&met))
                .or_else(|| met.names.iter().find_map(|name| lost.get(name).cloned()));
            let same = texts.contains(&meaning(item));
            // The same `refines` still compares the model with the same file.
            let refines = matches!(item.kind, ItemKind::Refines { .. });
            if same && (refines || needs.is_empty() && why.is_none()) {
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

    /// What must come along with something that meets this.
    fn needs(&self, met: &Met) -> BTreeSet<String> {
        let uses = self.old.uses(met);
        uses.intersection(&self.differ).cloned().collect()
    }

    /// Why something that meets this is about an actor that says it in another
    /// way now.
    fn odd_part(&self, met: &Met) -> Option<String> {
        let name = met.parts.intersection(&self.odd).next()?;
        Some(format!(
            "`{name}` of an actor is defined in another way now"
        ))
    }

    fn premises(&self, old: &Model, new: &Model) -> Vec<Premise> {
        let [old, new] = [old, new].map(|model| {
            let items = model.items.iter().flat_map(premises);
            items.collect::<Vec<_>>()
        });
        let mut all = vec![];
        for (these, others, added) in [(&old, &new, false), (&new, &old, true)] {
            let others: BTreeSet<&String> = others.iter().map(|(text, _)| text).collect();
            let gone = these.iter().filter(|(text, _)| !others.contains(text));
            all.extend(gone.map(|(_, span)| Premise {
                piece: self.piece(*span),
                added,
            }));
        }
        all
    }
}

/// The older version beside the new model.
struct Beside<'s> {
    old: &'s Side,
    /// The new name of each declaration of the older version.
    map: BTreeMap<String, String>,
    /// Everything that is declared.
    known: Kinds,
}

impl Beside<'_> {
    /// Gives the names in `item` those that they have beside the new model.
    /// Returns what it uses, by the older names, and why it would not say the
    /// same there.
    fn place(&self, item: &mut Item) -> (Met, Option<String>) {
        let met = modules::meet(&mut item.kind, &self.old.kinds, &self.map);
        let placed = |name: &String| self.map.get(name).unwrap_or(name).clone();
        let before: BTreeSet<String> = met.names.iter().map(placed).collect();
        let gone = met.names.iter().find(|name| {
            let place = self.map.get(*name);
            place.is_some_and(|place| !self.known.contains_key(place))
        });
        if let Some(name) = gone {
            let why = format!("`{name}` is not in the model any more");
            return (met, Some(why));
        }
        // A name in a pattern stands for any value unless it is declared, and
        // a built-in function gives way to a declared one.
        let now = modules::meet(&mut item.kind, &self.known, &BTreeMap::new());
        let other = before.symmetric_difference(&now.names).next();
        let why = other.map(|name| format!("`{name}` means something else now"));
        (met, why)
    }
}

/// What an item assumes, without comments, and where.
fn premises(item: &Item) -> Vec<(String, crate::Span)> {
    match &item.kind {
        ItemKind::Assume(_) | ItemKind::Fair { .. } | ItemKind::DoneWhen(_) => {
            vec![(meaning(item), item.span)]
        }
        ItemKind::Check(lines) => {
            let line = |line: &CheckItem| {
                let (CheckItem::Sweep { span, .. } | CheckItem::Setting { span, .. }) = line;
                let kind = ItemKind::Check(vec![line.clone()]);
                (meaning(&Item { kind, span: *span }), *span)
            };
            lines.iter().map(line).collect()
        }
        _ => vec![],
    }
}

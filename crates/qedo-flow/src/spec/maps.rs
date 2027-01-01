//! Finite scalar maps evaluated in the scope where the map was built.
use super::*;

pub(super) type Scalar = (Kind, String);
#[derive(Clone)]
pub(super) enum Binding {
    Scalar(Scalar),
    Map(FiniteMap),
}

#[derive(Clone, Default)]
pub(super) struct FiniteMap {
    kind: Option<Kind>,
    present: Terms,
    entries: BTreeMap<String, Scalar>,
}

impl FiniteMap {
    fn key(&mut self, (kind, key): Scalar) -> Result<String, String> {
        if self.kind.is_some_and(|k| k != kind) {
            return Err("map keys have different types".into());
        }
        self.kind = Some(kind);
        Ok(key)
    }

    fn insert(&mut self, key: Scalar, value: Scalar) -> Result<(), String> {
        let key = self.key(key)?;
        self.entries.insert(key, value);
        if self.entries.len() > 32 {
            return Err("proofs support maps with at most 32 keys".into());
        }
        Ok(())
    }

    pub(super) fn keys(self, kind: &mut Option<Kind>) -> Result<Domain, String> {
        if let Some(k) = self.kind {
            if kind.is_some_and(|other| other != k) {
                return Err("map key has the wrong type".into());
            }
            *kind = Some(k);
        }
        if !self.present.is_empty() {
            let mut domain = Domain::Set(vec![]);
            for (key, flag) in self.present {
                let part = Domain::Gate(flag, Box::new(Domain::Set(vec![key])));
                domain = Domain::Combine("or", Box::new(domain), Box::new(part));
            }
            return Ok(domain);
        }
        Ok(Domain::Set(self.entries.into_keys().collect()))
    }

    pub(super) fn lookup(mut self, key: Scalar, default: Option<Scalar>) -> Result<Scalar, String> {
        let key = self.key(key)?;
        let Some((kind, mut result)) = default else {
            if self.present.contains_key(&key) {
                return Err("partial state reads need a membership guard".into());
            }
            return self
                .entries
                .remove(&key)
                .ok_or_else(|| "map lookup needs a known key or a membership guard".into());
        };
        for (index, (other, value)) in self.entries {
            if other != kind {
                return Err("map value and fallback need one type".into());
            }
            let mut test = format!("(= {key} {index})");
            if let Some(flag) = self.present.get(&index) {
                test = and(flag, &test);
            }
            result = format!("(ite {test} {value} {result})");
        }
        Ok((kind, result))
    }
}

fn literal(e: &Expr) -> Result<Scalar, String> {
    match &e.kind {
        E::Int(n) => Ok((Kind::Int, number(i128::from(*n)))),
        E::Bool(b) => Ok((Kind::Bool, b.to_string())),
        _ => Err("proofs need literal map keys".into()),
    }
}

impl Scope<'_> {
    pub(super) fn map(&mut self, e: &Expr) -> Result<Option<FiniteMap>, String> {
        let mut map = FiniteMap::default();
        match &e.kind {
            E::EmptyBraces => {}
            E::MapLit(entries) => {
                for (key, value) in entries {
                    map.insert(literal(key)?, self.term(value)?)?;
                }
            }
            E::Quantifier {
                kind: Q::Map,
                names,
                domain,
                filter: None,
                body,
            } => {
                let [name] = names.as_slice() else {
                    return Err("proofs need one map key variable".into());
                };
                for key in loop_values(domain)? {
                    let mut inner = Scope {
                        locals: self.locals.clone(),
                        ..*self
                    };
                    inner
                        .locals
                        .push((name.name.clone(), Binding::Scalar(key.clone())));
                    map.insert(key, inner.term(body)?)?;
                }
            }
            E::Name(n) => {
                return Ok(
                    match self.locals.iter().rev().find(|(name, _)| name == &n.name) {
                        Some((_, Binding::Map(m))) => Some(m.clone()),
                        Some(_) => None,
                        None => {
                            let Some(keys) = self.spec.maps.get(&n.name) else {
                                return Ok(None);
                            };
                            for key in keys {
                                if self.spec.partial.contains(&n.name) {
                                    let flag = self
                                        .state
                                        .get(&format!("{}.p{key}", n.name))
                                        .ok_or("missing presence flag")?;
                                    map.present.insert(key.clone(), flag.clone());
                                }
                                let slot = format!("{}.k{key}", n.name);
                                let term = self
                                    .state
                                    .get(&slot)
                                    .ok_or("map used before initialization")?;
                                let var = self.spec.vars.iter().find(|v| v.name == slot).unwrap();
                                map.insert((Kind::Int, key.clone()), (var.kind, term.clone()))?;
                            }
                            Some(map)
                        }
                    },
                )
            }
            E::Call { callee, args } if matches!(&callee.kind,E::Name(n) if n.name=="without") => {
                let [base, key] = args.as_slice() else {
                    return Err("without needs a map and key".into());
                };
                map = self.require_map(&base.value)?;
                let key = map.key(literal(&key.value)?)?;
                map.present.remove(&key);
                map.entries.remove(&key);
            }
            _ => return Ok(None),
        }
        Ok(Some(map))
    }

    pub(super) fn require_map(&mut self, e: &Expr) -> Result<FiniteMap, String> {
        self.map(e)?
            .ok_or_else(|| "proofs need a finite map expression".into())
    }

    // Only this exact guarded read makes a missing key safe. Other
    // conditionals still have to translate both arms independently.
    pub(super) fn guarded_read(
        &mut self,
        then: &Expr,
        cond: &Expr,
        otherwise: &Expr,
    ) -> Result<Option<Scalar>, String> {
        let E::Index { base, index } = &then.kind else {
            return Ok(None);
        };
        let E::Binary {
            op: B::In,
            lhs,
            rhs,
        } = &cond.kind
        else {
            return Ok(None);
        };
        let guarded = match &rhs.kind {
            E::Call { callee, args } if matches!(&callee.kind,E::Name(n) if n.name=="keys") => {
                let [arg] = args.as_slice() else {
                    return Err("keys needs a map".into());
                };
                &arg.value.kind
            }
            other => other,
        };
        let (E::Name(a), E::Name(b)) = (&base.kind, guarded) else {
            return Ok(None);
        };
        let key = self.term(index)?;
        if a.name != b.name || key != self.term(lhs)? {
            return Ok(None);
        }
        self.require_map(base)?
            .lookup(key, Some(self.term(otherwise)?))
            .map(Some)
    }
}

impl Spec {
    pub(super) fn add_variable(&mut self, v: &VarDecl) -> Result<(), String> {
        if let TypeKind::Set(elem) = &v.ty.kind {
            let keys = state_keys(elem)?;
            let Some(Init::Value(init)) = &v.init else {
                return Err("state sets need an initial value".into());
            };
            match &init.kind {
                E::EmptyBraces => {}
                E::Set(items) => {
                    for item in items {
                        if !keys.contains(&literal(item)?.1) {
                            return Err("initial set element outside domain".into());
                        }
                    }
                }
                _ => return Err("state sets need literal initial elements".into()),
            }
            for k in &keys {
                self.vars.push(Slot {
                    name: format!("{}.s{k}", v.name.name),
                    kind: Kind::Bool,
                    bounds: None,
                    init: Some(init.clone()),
                });
            }
            self.sets.insert(v.name.name.clone(), keys);
            return Ok(());
        }
        let TypeKind::Map {
            key,
            value,
            partial,
        } = &v.ty.kind
        else {
            self.vars.push(Slot::var(v)?);
            return Ok(());
        };
        let keys = state_keys(key)?;
        let Some(Init::Value(init)) = &v.init else {
            return Err("state maps need an initial value".into());
        };
        if *partial {
            if !matches!(init.kind, E::EmptyBraces) {
                return Err("partial state maps must start empty".into());
            }
            if !matches!(&value.kind,TypeKind::Named(n) if n.name=="int") {
                return Err("partial state maps need int values".into());
            }
            self.partial.insert(v.name.name.clone());
        }
        for k in &keys {
            if *partial {
                self.vars.push(Slot {
                    name: format!("{}.p{k}", v.name.name),
                    kind: Kind::Bool,
                    bounds: None,
                    init: Some(init.clone()),
                });
            }
            self.vars.push(Slot::read(
                &format!("{}.k{k}", v.name.name),
                value,
                Some(init.clone()),
            )?);
        }
        self.maps.insert(v.name.name.clone(), keys);
        Ok(())
    }
}

impl Scope<'_> {
    pub(super) fn entry(&mut self, root: &str, index: &Expr) -> Result<String, String> {
        let keys = self
            .spec
            .maps
            .get(root)
            .ok_or("the action assigns to part of a variable")?;
        let (_, key) = self.term(index)?;
        if !keys.contains(&key) {
            return Err("map write needs a known in-range key".into());
        }
        Ok(key)
    }
    pub(super) fn removal(&mut self, root: &str, value: &Expr) -> Result<String, String> {
        let err = "partial state maps support only removal with without";
        let E::Call { callee, args } = &value.kind else {
            return Err(err.into());
        };
        let [base, key] = args.as_slice() else {
            return Err(err.into());
        };
        if !matches!(&callee.kind,E::Name(n) if n.name=="without")
            || !matches!(&base.value.kind,E::Name(n) if n.name==root)
        {
            return Err(err.into());
        }
        self.entry(root, &key.value)
    }
}

fn state_keys(key: &TypeExpr) -> Result<Vec<String>, String> {
    let TypeKind::Range { lo, hi } = &key.kind else {
        return Err("state collections need a literal integer range".into());
    };
    let (E::Int(start), E::Int(end)) = (&lo.kind, &hi.kind) else {
        return Err("state collections need literal endpoints".into());
    };
    let keys: Vec<_> = (*start..=*end).take(33).map(|i| i.to_string()).collect();
    if !(1..=32).contains(&keys.len()) {
        return Err("state collections need 1 to 32 keys".into());
    }

    Ok(keys)
}
impl Scope<'_> {
    pub(super) fn set_update(
        &mut self,
        root: &str,
        value: &Expr,
    ) -> Result<(String, String), String> {
        let err = "state sets need with or without on the same set";
        let E::Call { callee, args } = &value.kind else {
            return Err(err.into());
        };
        let [base, item] = args.as_slice() else {
            return Err(err.into());
        };
        if !matches!(&base.value.kind,E::Name(n) if n.name==root) {
            return Err(err.into());
        }
        let flag = match &callee.kind {
            E::Name(n) if n.name == "with" => true,
            E::Name(n) if n.name == "without" => false,
            _ => return Err(err.into()),
        };
        let (_, key) = self.term(&item.value)?;
        if !self.spec.sets[root].contains(&key) {
            return Err("set update needs a known in-range element".into());
        }
        Ok((format!("{root}.s{key}"), flag.to_string()))
    }
}

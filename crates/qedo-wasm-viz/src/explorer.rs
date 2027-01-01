//! Worker-owned compact graphs. Only a bounded projection crosses the WASM boundary.
use qedo_checker::{
    debug::{Debugger, Host},
    eval::{eval, Env},
    explore::{frontier, Graph, LoadFn, STUTTER},
    ir::{Check, Model, SlotInit},
    json, report,
    ty::{Keys, Ty, ANY_LENGTH},
    value::Value,
    Report, Verdict,
};
use std::{collections::BTreeMap, path::PathBuf, sync::Arc};

#[cfg(target_arch = "wasm32")]
use wasm_bindgen::prelude::*;

// Count without enumerating values. The checker limits enumeration even
// for small descriptions like a map with 32 Boolean entries.
fn domain(ty: &Ty) -> Option<u128> {
    match ty {
        Ty::Set(t) => 2u128.checked_pow(domain(t)?.try_into().ok()?),
        Ty::Map(k, v, keys) => {
            let n = domain(v)?.checked_add(u128::from(*keys == Keys::Some))?;
            n.checked_pow(domain(k)?.try_into().ok()?)
        }
        Ty::List(_, 0) => Some(1),
        Ty::List(t, max) if *max != ANY_LENGTH => {
            let n = domain(t)?;
            if n == 1 {
                return Some(*max as u128 + 1);
            }
            if n == 0 {
                return Some(1);
            }
            // At least doubles per iteration, so overflow bounds the work.
            (0..*max).try_fold(1u128, |sum, _| sum.checked_mul(n)?.checked_add(1))
        }
        _ => ty.cardinality(),
    }
}

fn assignments(m: &Model) -> Option<u128> {
    let mut slots = m
        .slots
        .iter()
        .filter(|s| matches!(s.init, SlotInit::Var(..) | SlotInit::Fixed(Value::List(_))))
        .peekable();
    slots.peek()?;
    slots.try_fold(1u128, |size, slot| size.checked_mul(domain(&slot.ty)?))
}

enum Key {
    Field(usize),
    Actor(u32, u32),
    Rule(usize, usize),
}
impl Key {
    fn resolve(m: &Model, target: &str) -> Option<Self> {
        if let Some(name) = target.strip_prefix('@') {
            return m
                .view_groups
                .iter()
                .position(|(n, _)| n == name)
                .map(|i| Self::Rule(i, 0));
        }
        if let Some(slot) = m
            .slots
            .iter()
            .position(|s| matches!(s.init, SlotInit::Var(_, None)) && s.name == target)
        {
            return Some(Self::Field(slot));
        }
        for (ai, a) in m.actors.iter().enumerate() {
            for c in 0..a.copies {
                let name = m.actor_copy_name(ai as u32, c);
                if name == target {
                    return Some(Self::Actor(ai as u32, c));
                }
                if let Some(field) = target.strip_prefix(&name).and_then(|s| s.strip_prefix('.')) {
                    if let Some(v) = a.vars.iter().position(|v| m.syms.name(v.name) == field) {
                        return Some(Self::Field(a.slot(c, v as u32)));
                    }
                }
            }
        }
        None
    }
    fn raw(&self, m: &Model, s: &[Value]) -> Option<Value> {
        match *self {
            Self::Field(i) => Some(s[i].clone()),
            Self::Actor(a, c) => Some(Value::Actor(a, c)),
            Self::Rule(i, level) => {
                eval(&Env::new(m, s), &m.view_groups[i].1[level], &mut Vec::new()).ok()
            }
        }
    }
    fn label(&self, m: &Model, s: &[Value]) -> String {
        let Some(value) = self.raw(m, s) else {
            return "Undefined".into();
        };
        if !matches!(self, Self::Field(_)) {
            if let Value::Actor(ai, c) = value {
                let a = &m.actors[ai as usize];
                if c >= a.copies {
                    return "Undefined".into();
                }
                let mut fields = Vec::new();
                if let Some(pc) = a.pc {
                    if let Value::Int(pos) = s[a.slot(c, pc)] {
                        let name = if pos == -1 {
                            "done".into()
                        } else {
                            a.process
                                .as_ref()
                                .and_then(|p| p.label_at.get(&(pos as usize)))
                                .map_or_else(
                                    || {
                                        if pos == 0 {
                                            "start".into()
                                        } else {
                                            format!("step {pos}")
                                        }
                                    },
                                    |sym| m.syms.name(*sym).to_string(),
                                )
                        };
                        fields.push(name);
                    }
                }
                for (i, v) in a.vars.iter().enumerate() {
                    let text = m.show(&s[a.slot(c, i as u32)]);
                    fields.push(if a.vars.len() == 1 && a.pc.is_none() {
                        text
                    } else {
                        format!("{}={text}", m.syms.name(v.name))
                    });
                }
                if a.crashed
                    .is_some_and(|x| s[a.slot(c, x)] == Value::Bool(true))
                {
                    fields.push("crashed".into());
                }
                if a.alive
                    .is_some_and(|x| s[a.slot(c, x)] == Value::Bool(false))
                {
                    fields.push("inactive".into());
                }
                if fields.is_empty() {
                    return "active".into();
                }
                return fields.join(" · ");
            }
        }
        m.show(&value)
    }
    fn value(&self, m: &Model, s: &[Value]) -> Option<Value> {
        let v = self.raw(m, s)?;
        if matches!(self, Self::Field(_)) {
            return Some(v);
        }
        if let Value::Actor(ai, c) = v {
            let a = m.actors.get(ai as usize)?;
            if c >= a.copies {
                return None;
            }
            let mut fields: Vec<Value> = (0..a.vars.len())
                .map(|i| s[a.slot(c, i as u32)].clone())
                .collect();
            for slot in [a.pc, a.alive, a.crashed].into_iter().flatten() {
                fields.push(s[a.slot(c, slot)].clone())
            }
            return if fields.len() == 1 {
                fields.pop()
            } else {
                Some(Value::tuple(fields))
            };
        }
        Some(v)
    }
}

// Positions in the view can change, but graph edges and traces always use the original IDs.
struct Order {
    model: usize,
    keys: Vec<Key>,
    bounds: Vec<Vec<u32>>,
    ids: Vec<u32>,
    rank: Vec<u32>,
}

#[derive(Default)]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
pub struct Explorer {
    pending: Vec<Model>,
    search: Option<frontier::Search>,
    family: Option<qedo_core::ast::Model>,
    solver: Option<(qedo_core::ast::Model, qedo_checker::engines::Engine)>,
    reports: Vec<Report>,
    graphs: Vec<Option<Graph>>,
    order: Option<Order>,
    /// What `use` and `refines` may read. `None` leaves files that it names unchecked.
    files: Option<Files>,
    /// What the last check read, for the debugger.
    checked: Option<Program>,
    debugger: Option<Debugger>,
}

type Files = BTreeMap<String, Result<String, String>>;

/// A model and the files that it may read.
#[derive(Clone)]
struct Program {
    source: String,
    load: Option<LoadFn>,
}

impl Program {
    fn new(source: &str, files: Option<Files>) -> Program {
        let load = files.map(|files| -> LoadFn {
            Arc::new(move |name| {
                let file = files.get(name).cloned();
                file.unwrap_or_else(|| Err("it was not loaded".into()))
            })
        });
        Program {
            source: source.into(),
            load,
        }
    }
}

/// The debugger knows one model here, whatever its name.
impl Host for Program {
    fn open(&self, program: &str) -> Result<(String, String), String> {
        Ok((program.into(), self.source.clone()))
    }

    fn real(&self, path: &str) -> Option<PathBuf> {
        Some(path.into())
    }

    fn loader(&self, _: &str) -> Option<LoadFn> {
        self.load.clone()
    }
}

#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
impl Explorer {
    #[cfg_attr(target_arch = "wasm32", wasm_bindgen(constructor))]
    pub fn new() -> Self {
        Self::default()
    }

    /// Gives the text of a file that the model names, for the next check.
    pub fn provide(&mut self, name: String, source: String) {
        self.files.get_or_insert_default().insert(name, Ok(source));
    }

    /// Says why a file that the model names cannot be read.
    pub fn unavailable(&mut self, name: String, why: String) {
        self.files.get_or_insert_default().insert(name, Err(why));
    }

    /// Checks a model with the files given for it. Returns the results as
    /// JSON. Ends the debugger, because its results are gone.
    pub fn check(&mut self, src: &str) -> String {
        if let Some(errors) = self.prepare(src) {
            return errors;
        }
        self.run_part(0, 1).expect("serial check is always valid")
    }

    /// Compile once before choosing the number of workers. On failure return
    /// the same diagnostic document as a serial check.
    pub fn prepare(&mut self, src: &str) -> Option<String> {
        let files = self.files.take();
        *self = Self::default();
        let program = Program::new(src, files);
        let load = program.load.as_ref();
        let parsed = qedo_core::refine::parse(src, load.map(|load| &**load as _));
        self.checked = Some(program);
        if parsed.has_errors() {
            return Some(json::editor_errors(src, &parsed.diagnostics));
        }
        self.pending = match qedo_checker::compile::compile(src, &parsed.model) {
            Ok(m) => m,
            Err(e) => return Some(json::editor_errors(src, &e)),
        };
        use qedo_checker::engines::{requested, select};
        let choice = requested(&parsed.model).and_then(|request| match request {
            Some(symbolic) => select(&parsed.model, &self.pending, symbolic, None),
            None => Ok(None),
        });
        match choice {
            Ok(Some(engine)) => self.solver = Some((parsed.model, engine)),
            Ok(None) if qedo_checker::engines::has_family(&self.pending) => {
                self.family = Some(parsed.model)
            }
            Ok(None) => {}
            Err(why) => {
                return Some(json::editor_errors(
                    src,
                    &[qedo_core::Diagnostic::error(qedo_core::Span::at(0), why)],
                ))
            }
        }
        None
    }

    pub fn needs_solver(&self) -> bool {
        self.solver.is_some()
    }

    pub fn can_prove_conservation(&self) -> bool {
        self.family.is_some()
    }

    /// The Studio worker supplies a synchronous SMT-LIB interpreter. It owns
    /// the timeout for the entire check, including solver initialization.
    #[cfg(target_arch = "wasm32")]
    pub fn solve(&mut self, eval: &js_sys::Function) -> Result<Option<String>, JsValue> {
        let program = self.checked.as_ref().ok_or("No model")?;
        let mut ask = |scripts: &[String], _: std::time::Duration| {
            scripts
                .iter()
                .map(|script| {
                    let text = eval
                        .call1(&JsValue::NULL, &JsValue::from_str(script))
                        .ok()
                        .and_then(|v| v.as_string())
                        .ok_or_else(|| std::io::Error::other("Studio could not run Z3"))?;
                    qedo_induct::Z3::answer(&text)
                })
                .collect()
        };
        if let Some(family) = self.family.take() {
            qedo_checker::engines::conservation(
                &program.source,
                &family,
                &mut self.pending,
                &mut ask,
            );
            return Ok(None);
        }
        let (ast, engine) = self.solver.as_ref().ok_or("No solver requested")?;
        let (_, doc) = qedo_checker::engines::solve(
            &program.source,
            ast,
            &self.pending,
            *engine,
            std::time::Duration::from_secs(12),
            &mut ask,
        )?;
        Ok(Some(doc))
    }

    /// Whole-run rules share the sweep's effort budget for determining which
    /// fairness assumptions they rely on. Preserve that order and budget.
    pub fn parallelism(&self) -> usize {
        if self
            .pending
            .iter()
            .flat_map(|m| &m.properties)
            .flat_map(|p| &p.instances)
            .any(|i| matches!(i.check, Check::Ltl(_)))
        {
            1
        } else {
            self.pending.len().max(1)
        }
    }

    /// One decimal product per compiled size. Empty means unknown or too
    /// large. Strings keep counts larger than JavaScript's safe integers.
    pub fn estimates(&self) -> Vec<String> {
        self.pending
            .iter()
            .map(|m| assignments(m).map(|n| n.to_string()).unwrap_or_default())
            .collect()
    }

    /// A single explicit model can distribute successor generation. Keep
    /// the original pending model for a serial retry on worker failure.
    pub fn begin_search(&mut self) -> bool {
        if self.needs_solver() {
            return false;
        }
        let [model] = self.pending.as_slice() else {
            return false;
        };
        self.search = frontier::Search::start(model.clone());
        self.search.is_some()
    }

    /// Do not pay for messages on narrow frontiers.
    pub fn batch(&mut self) -> usize {
        let search = self.search.as_mut().unwrap();
        loop {
            let count = search.available();
            if count == 0 || count >= 128 {
                return count.min(2048);
            }
            search.local(count);
        }
    }

    pub fn frontier_request(&self, offset: usize, count: usize) -> Vec<u8> {
        self.search
            .as_ref()
            .unwrap()
            .request(offset, count)
            .unwrap()
    }

    pub fn local(&mut self, count: usize) {
        self.search.as_mut().unwrap().local(count);
    }

    pub fn expand(&self, bytes: &[u8]) -> Vec<u8> {
        frontier::expand(&self.pending[0], bytes).unwrap()
    }

    pub fn accept(&mut self, bytes: &[u8]) -> bool {
        self.search.as_mut().unwrap().accept(bytes).is_ok()
    }

    pub fn finish_search(&mut self) -> String {
        let (report, graph) = self.search.take().unwrap().finish();
        self.pending.clear();
        self.reports = vec![report];
        self.graphs = vec![graph];
        json::editor_document(&self.checked.as_ref().unwrap().source, &self.reports)
    }

    /// Worker k owns models k, k + width, ... and keeps their graphs in
    /// local order. Drop the other compiled models before exploring.
    pub fn run_part(&mut self, slot: usize, width: usize) -> Option<String> {
        if slot >= width || width > self.parallelism() {
            return None;
        }
        let src = &self.checked.as_ref()?.source;
        let models: Vec<_> = std::mem::take(&mut self.pending)
            .into_iter()
            .skip(slot)
            .step_by(width)
            .collect();
        let mut left = report::EFFORT;
        let check = |m| report::run_interactive(m, &mut left);
        (self.reports, self.graphs) = models.into_iter().map(check).unzip();
        Some(json::editor_document(src, &self.reports))
    }

    /// Begins to debug a model. The results of the last check are used if it
    /// was of the same text. With another text, or with files given since
    /// then, those results and their graphs are dropped.
    pub fn debug(&mut self, src: &str) {
        let same = |program: &Program| self.files.is_none() && program.source == src;
        let program = match self.checked.take().filter(same) {
            Some(program) => program,
            None => {
                let files = self.files.take();
                *self = Self::default();
                Program::new(src, files)
            }
        };
        self.checked = Some(program.clone());
        self.debugger = Some(Debugger::new(Box::new(program)));
    }

    /// Passes a request of the Debug Adapter Protocol, as JSON, to the
    /// debugger. Returns its messages, as a JSON list, which is empty if no
    /// debugger runs.
    pub fn request(&mut self, request: &str) -> String {
        let Some(debugger) = &mut self.debugger else {
            return "[]".into();
        };
        let request = serde_json::from_str(request).unwrap_or_default();
        let more = debugger.receive(&request);
        if let Some(work) = debugger.work() {
            match self.reports.is_empty() {
                true => debugger.checked(work.id, Err("Check the model first.".into())),
                false => debugger.known(work.id, self.reports.clone()),
            }
        }
        let messages = serde_json::Value::from(debugger.messages()).to_string();
        if !more {
            self.debugger = None;
        }
        messages
    }

    /// Build one reusable value index, returning only the run boundaries to the worker.
    pub fn group(&mut self, model: usize, target: &str) -> Vec<u32> {
        self.order = None;
        let Some(g) = self.graph(model) else {
            return vec![];
        };
        let m = &self.reports[model].model;
        let Some(key) = Key::resolve(m, target) else {
            return vec![];
        };
        let n = g.states.len();
        let keys: Vec<Key> = match key {
            Key::Rule(i, _) => (0..m.view_groups[i].1.len())
                .map(|level| Key::Rule(i, level))
                .collect(),
            other => vec![other],
        };
        // Refine each parent separately so a child value never merges
        // across siblings. Equal values retain checker ID order.
        let mut ids: Vec<u32> = (0..n as u32).collect();
        let mut bounds = Vec::new();
        let root = vec![0, n as u32];
        for key in &keys {
            let parents: &Vec<u32> = bounds.last().unwrap_or(&root);
            let mut cuts = Vec::new();
            for pair in parents.windows(2) {
                let lo = pair[0] as usize;
                let slice = &mut ids[lo..pair[1] as usize];
                cuts.push(pair[0]);
                if slice.len() < 2 {
                    continue;
                }
                let mut sorted: Vec<_> = slice
                    .iter()
                    .map(|&id| (key.value(m, &g.state(id)), id))
                    .collect();
                sorted.sort_unstable();
                for (j, (value, id)) in sorted.iter().enumerate() {
                    if j > 0 && *value != sorted[j - 1].0 {
                        cuts.push((lo + j) as u32);
                    }
                    slice[j] = *id;
                }
            }
            cuts.push(n as u32);
            bounds.push(cuts);
        }
        let mut rank = vec![0; n];
        for (pos, id) in ids.iter().enumerate() {
            rank[*id as usize] = pos as u32;
        }
        self.order = Some(Order {
            model,
            keys,
            bounds,
            ids,
            rank,
        });
        self.level_bounds(model, 0)
    }
    pub fn level_bounds(&self, model: usize, level: usize) -> Vec<u32> {
        self.order
            .as_ref()
            .filter(|o| o.model == model)
            .and_then(|o| o.bounds.get(level))
            .cloned()
            .unwrap_or_default()
    }
    pub fn rank(&self, model: usize, id: u32) -> u32 {
        self.order
            .as_ref()
            .filter(|o| o.model == model)
            .and_then(|o| o.rank.get(id as usize))
            .copied()
            .unwrap_or(id)
    }
    pub fn group_label(&self, model: usize, pos: usize) -> Option<String> {
        self.level_label(model, pos, 0)
    }
    pub fn level_label(&self, model: usize, pos: usize, level: usize) -> Option<String> {
        let order = self.order.as_ref().filter(|o| o.model == model)?;
        let m = &self.reports[model].model;
        let state = self.graph(model)?.state(*order.ids.get(pos)?);
        Some(order.keys.get(level)?.label(m, &state))
    }
    pub fn initial(&self, model: usize) -> Option<u32> {
        self.graph(model)?.init.first().copied()
    }

    pub fn state(&self, model: usize, id: u32) -> Option<String> {
        let g = self.graph(model)?;
        if id as usize >= g.states.len() {
            return None;
        }
        Some(json::editor_state(&self.reports[model].model, &g.state(id)))
    }

    pub fn trace_ids(&self, model: usize, result: usize) -> Vec<u32> {
        if self.graph(model).is_none() {
            return vec![];
        }
        let Some(r) = self.reports[model].results.get(result) else {
            return vec![];
        };
        let (Verdict::Witnessed(t) | Verdict::Fails(t)) = &r.verdict else {
            return vec![];
        };
        let ids = t.steps.iter().map(|step| step.at.unwrap_or(u32::MAX));
        ids.collect()
    }

    /// Page of outgoing transitions, with total count followed by (target, unit) pairs.
    pub fn outgoing(&self, model: usize, id: u32, offset: usize, unit: Option<u32>) -> Vec<u32> {
        let Some(g) = self.graph(model) else {
            return vec![];
        };
        if id as usize >= g.states.len() {
            return vec![];
        }
        let mut out = vec![0];
        for e in g
            .out(id)
            .iter()
            .filter(|e| e.unit != STUTTER && unit.is_none_or(|u| e.unit == u))
        {
            if out[0] as usize >= offset && out.len() < 101 {
                out.extend([e.to, e.unit]);
            }
            out[0] += 1;
        }
        out
    }

    /// Each half-open interval contributes (size, first ID, initial count,
    /// internal transitions). Then each occupied matrix cell contributes
    /// (source interval, destination interval, common unit or MAX, count).
    pub fn project(&self, model: usize, cuts: &[u32], unit: Option<u32>, kind: &str) -> Vec<u32> {
        let Some(g) = self.graph(model) else {
            return vec![];
        };
        let n = g.states.len();
        if !(2..=17).contains(&cuts.len())
            || cuts.windows(2).any(|w| w[0] >= w[1])
            || cuts.last().copied().unwrap() as usize > n
        {
            return vec![];
        }
        let order = self.order.as_ref().filter(|o| o.model == model);
        let id_at = |i: u32| order.map_or(i, |o| o.ids[i as usize]);
        let k = cuts.len() - 1;
        let mut out = vec![0; k * 4];
        let mut cells = vec![(0, 0u32); k * k];
        let mut groups = vec![u8::MAX; n];
        let mut matched = vec![false; n];
        if let Some(unit) = unit {
            for i in 0..n as u32 {
                for e in g
                    .out(i)
                    .iter()
                    .filter(|e| e.unit == unit && e.unit != STUTTER)
                {
                    matched[i as usize] = true;
                    matched[e.to as usize] = true;
                }
            }
        }
        let mut initial = vec![false; n];
        for &i in &g.init {
            initial[i as usize] = true;
        }
        for (b, w) in cuts.windows(2).enumerate() {
            for pos in w[0]..w[1] {
                let i = id_at(pos);
                let index = i as usize;
                if unit.is_some() && !matched[index] {
                    continue;
                }
                let keep = match kind {
                    "initial" => initial[index],
                    "terminal" => {
                        g.expanded.get(index) == Some(&true)
                            && g.out(i).iter().all(|e| e.unit == STUTTER)
                    }
                    "branch" => g
                        .out(i)
                        .iter()
                        .filter(|e| e.unit != STUTTER)
                        .nth(1)
                        .is_some(),
                    _ => true,
                };
                if !keep {
                    continue;
                }
                groups[index] = b as u8;
                if out[4 * b] == 0 {
                    out[4 * b + 1] = i;
                }
                out[4 * b] += 1;
                out[4 * b + 2] += u32::from(initial[index]);
            }
        }
        for pos in cuts[0]..cuts[k] {
            let i = id_at(pos);
            let a = groups[i as usize] as usize;
            if a >= k {
                continue;
            }
            for e in g.out(i) {
                if e.unit == STUTTER || unit.is_some_and(|u| u != e.unit) {
                    continue;
                }
                let b = groups[e.to as usize] as usize;
                if b >= k {
                    continue;
                }
                if a == b && out[4 * a] > 1 {
                    out[4 * a + 3] += 1;
                    continue;
                }
                let (common, count) = &mut cells[a * k + b];
                if *count == 0 {
                    *common = e.unit;
                } else if *common != e.unit {
                    *common = u32::MAX;
                }
                *count += 1;
            }
        }
        for (i, (common, count)) in cells.into_iter().enumerate() {
            if count > 0 {
                out.extend([(i / k) as u32, (i % k) as u32, common, count]);
            }
        }
        out
    }
}
impl Explorer {
    fn graph(&self, model: usize) -> Option<&Graph> {
        self.graphs.get(model)?.as_ref()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parallel_graph_and_replay_match_serial() {
        let src = r#"var n: 0..300 = any
action Up:
    when n < 300
    n += 1
expect "small": always n < 270"#;
        let mut leader = Explorer::new();
        let mut helper = Explorer::new();
        let expected = helper.check(src);
        assert_eq!(helper.prepare(src), None);
        assert_eq!(leader.prepare(src), None);
        assert!(leader.begin_search());
        assert_eq!(leader.batch(), 301);
        let work = leader.frontier_request(100, 201);
        leader.local(100);
        assert!(leader.accept(&helper.expand(&work)));
        assert_eq!(leader.batch(), 0);
        assert_eq!(leader.finish_search(), expected);
        assert_eq!(helper.check(src), expected);
        assert_eq!(
            leader.outgoing(0, 200, 0, None),
            helper.outgoing(0, 200, 0, None)
        );
    }

    #[test]
    fn optional_proof_only_for_swept_conservation() {
        let mut session = Explorer::new();
        let src = "const N = 1\nvar x: 0..N = 0\nexpect \"sum\": conserved x\n";
        for (s, expected) in [
            (src.to_owned(), false),
            (format!("{src}check:\n    N in 1..2\n"), true),
            (
                format!("{src}check:\n    N in 1..2\n    engine induct\n"),
                false,
            ),
        ] {
            assert_eq!(session.prepare(&s), None);
            assert_eq!(session.can_prove_conservation(), expected);
        }
    }

    #[test]
    fn dispatch_after_validation() {
        let mut session = Explorer::new();
        for (engine, solver) in [("induct", true), ("symbolic", true), ("explore", false)] {
            let src = format!(
                "var x: bool = true\nexpect \"ok\": always x\ncheck:\n    engine {engine}\n"
            );
            assert_eq!(session.prepare(&src), None);
            assert_eq!(session.needs_solver(), solver);
            assert_eq!(session.begin_search(), !solver);
        }
        assert!(session
            .prepare("check:\n    engine induct\n    max depth 2\n")
            .unwrap()
            .contains("no max depth"));
    }

    #[test]
    fn estimates_include_actor_copies_collections_and_queues() {
        let mut session = Explorer::new();
        let src = r#"type Msg = Ping | Pong
channel net: Msg max 2
var seen: set of Msg = {}
var flags: map Msg to bool = map i in Msg: false
actor A in {1, 2}:
    var last: Msg = Ping
    process:
        send last on net"#;
        assert_eq!(session.prepare(src), None);
        // Seven queue contents, four sets, four maps and two copies.
        assert_eq!(session.estimates(), ["448"]);
        assert_eq!(session.prepare("var n: 0..9007199254740992 = 1"), None);
        assert_eq!(session.estimates(), ["9007199254740993"]);
        assert_eq!(session.prepare("var n: int = 1"), None);
        assert_eq!(session.estimates(), [""]);
        assert_eq!(
            session.prepare("var n: -1..2 = 0\nvar ready: bool = true"),
            None
        );
        assert_eq!(session.estimates(), ["8"]);
        assert_eq!(domain(&Ty::Set(Box::new(Ty::Range(1, 64)))), Some(1 << 64));
        assert_eq!(domain(&Ty::List(Box::new(Ty::Bool), 128)), None);
        assert_eq!(domain(&Ty::List(Box::new(Ty::Bool), ANY_LENGTH)), None);
        assert_eq!(domain(&Ty::List(Box::new(Ty::Range(1, 1)), 8)), Some(9));
        assert_eq!(
            domain(&Ty::Map(Box::new(Ty::Bool), Box::new(Ty::Bool), Keys::Some)),
            Some(9)
        );
    }

    #[test]
    fn workers_match_the_serial_sweep_and_keep_local_graphs() {
        let src = "const N = 1\nvar x: 0..N = 0\naction Up:\n    when x < N\n    x += 1\nexpect \"small\": always x < 2\ncheck:\n    N in 1..5";
        let mut session = Explorer::new();
        let serial: serde_json::Value = serde_json::from_str(&session.check(src)).unwrap();
        for slot in 0..2 {
            assert_eq!(session.prepare(src), None);
            assert_eq!(session.parallelism(), 5);
            assert_eq!(session.estimates(), ["2", "3", "4", "5", "6"]);
            assert_eq!(session.run_part(2, 2), None);
            let part: serde_json::Value =
                serde_json::from_str(&session.run_part(slot, 2).unwrap()).unwrap();
            let expected: Vec<_> = serial["models"]
                .as_array()
                .unwrap()
                .iter()
                .skip(slot)
                .step_by(2)
                .collect();
            assert_eq!(part["models"], serde_json::json!(expected));
            assert!(session.state(1, 3 + slot as u32).is_some());
            assert!(session.state(1, 4 + slot as u32).is_none());
        }
        let temporal = src.replace("always x < 2", "eventually x == N");
        assert_eq!(session.prepare(&temporal), None);
        assert_eq!(session.parallelism(), 1);
        assert_eq!(session.run_part(0, 2), None);
        assert_eq!(session.run_part(0, 1).unwrap(), session.check(&temporal));
    }

    /// Asks the debugger something. Returns its messages.
    fn ask(session: &mut Explorer, command: &str, arguments: serde_json::Value) -> String {
        let request = serde_json::json!({"seq": 1, "command": command, "arguments": arguments});
        session.request(&request.to_string())
    }

    #[test]
    fn debugs_what_was_checked() {
        use serde_json::json;
        let src = "use \"lib/m.qed\" as M\nexpect \"low\": always M.x < 2\n";
        let module = "var x: 0..3 = 0\naction Up:\n    when x < 3\n    x += 1\n";
        let mut session = Explorer::new();
        assert_eq!(ask(&mut session, "initialize", json!({})), "[]");
        session.provide("lib/m.qed".into(), module.into());
        let document = session.check(src);
        assert!(document.contains("\"name\":\"low\""), "{document}");
        for _ in 0..2 {
            session.debug(src);
            ask(&mut session, "initialize", json!({}));
            ask(&mut session, "launch", json!({"program": "a.qed"}));
            let begun = ask(&mut session, "configurationDone", json!({}));
            assert!(begun.contains("This run breaks"), "{begun}");
            assert!(!begun.contains("states"), "no results again: {begun}");
            let end = ask(&mut session, "continue", json!({}));
            assert!(end.contains("Broken here"), "{end}");
            let value = ask(&mut session, "evaluate", json!({"expression": "M.x + 5"}));
            assert!(value.contains("\"result\":\"7\""), "{value}");
            let bye = ask(&mut session, "disconnect", json!({}));
            assert!(bye.contains("\"success\":true"), "{bye}");
            assert_eq!(ask(&mut session, "threads", json!({})), "[]");
        }
        // The graph is still there.
        assert!(session.state(0, 1).is_some());

        // Another text needs its own check, but not to choose every step.
        let launch = |session: &mut Explorer, walk: bool| {
            ask(session, "launch", json!({"program": "a.qed", "walk": walk}));
            ask(session, "configurationDone", json!({}))
        };
        session.provide("lib/m.qed".into(), module.replace("0..3", "0..9"));
        session.debug(src);
        let begun = launch(&mut session, false);
        assert!(begun.contains("Check the model first."), "{begun}");
        session.debug(src);
        let begun = launch(&mut session, true);
        assert!(begun.contains("This run is yours"), "{begun}");
        let mut session = Explorer::new();
        session.unavailable("lib/m.qed".into(), "it is too large".into());
        session.debug(src);
        let refused = ask(&mut session, "launch", json!({"program": "a.qed"}));
        assert!(refused.contains("it is too large"), "{refused}");
    }

    #[test]
    fn nested_partition_is_scoped_to_each_parent() {
        let mut session = Explorer::new();
        let src="var n: 0..99 = 0\naction Up:\n    when n < 99\n    n += 1\nview:\n    group Levels = n < 50, n < 20 or n >= 80, (n, n)\n    group Pair = (n, n)";
        let doc = session.check(src);
        assert!(doc.contains("\"states\":100"), "{doc}");
        assert_eq!(session.group(0, "@Levels"), vec![0, 50, 100]);
        assert_eq!(session.level_bounds(0, 1), vec![0, 30, 50, 80, 100]);
        assert_eq!(session.level_bounds(0, 2).len(), 101);
        assert_eq!(session.rank(0, 0), 80);
        assert_eq!(session.rank(0, 50), 0);
        let view = session.project(0, &[0, 30, 50, 100], None, "all");
        assert_eq!(view[..12].chunks(4).map(|s| s[0]).sum::<u32>(), 100);
        assert_eq!(view.chunks(4).map(|s| s[3]).sum::<u32>(), 99);
        assert_eq!(session.group(0, "@Pair").len(), 101);
        assert!(session.level_bounds(0, 1).is_empty());
    }

    #[test]
    fn refines_reads_the_files_it_is_given() {
        let simple = "model \"simple\"\nvar n: 0..2 = 0\naction Up:\n    when n < 2\n    n += 1\nexpect \"small\": always n <= 2";
        let detailed = "model \"detailed\"\nvar n: 0..2 = 0\naction Up:\n    when n < 2\n    n += STEP\nrefines \"simple.qed\"";
        let good = detailed.replace("STEP", "1");
        let mut session = Explorer::new();
        assert!(session.check(&good).contains("is not checked here"));

        session.provide("simple.qed".into(), simple.into());
        let doc = session.check(&good);
        let step = r#""name":"each step is a step of simple.qed","binding":"","verdict":"#;
        assert!(doc.contains(&format!("{step}\"holds\"")), "{doc}");
        // One check uses them. The next starts without files again.
        assert!(session.check(&good).contains("is not checked here"));

        session.provide("simple.qed".into(), simple.into());
        let doc = session.check(&detailed.replace("STEP", "2 - n"));
        assert!(doc.contains(&format!("{step}\"fails\"")), "{doc}");

        session.unavailable("simple.qed".into(), "no such file".into());
        let doc = session.check(&good);
        assert!(doc.contains("cannot read this file: no such file"), "{doc}");
        session.provide("other.qed".into(), simple.into());
        assert!(session.check(&good).contains("it was not loaded"));
    }

    #[test]
    fn semantic_groups_preserve_edges_and_ids() {
        let mut session = Explorer::new();
        let src="var n: 0..100 = 0\naction Up:\n    when n < 100\n    n += 1\nview:\n    group Small = n < 20";
        session.check(src);
        assert_eq!(session.group(0, "@Small"), vec![0, 81, 101]);
        assert_eq!(session.group_label(0, 0).as_deref(), Some("false"));
        assert_eq!(session.rank(0, 0), 81);
        assert_eq!(
            session.project(0, &[0, 81, 101], None, "all"),
            vec![81, 20, 0, 80, 20, 0, 1, 19, 1, 0, 0, 1]
        );
        assert_eq!(session.group(0, "n").len(), 102);
        assert_eq!(session.rank(0, 0), 0);
        assert!(session
            .check(&format!("{src}\n    group Small = true"))
            .contains("duplicate view group"));
    }

    /// The steps of a run lead to the states that the search stored, also where
    /// it stored one twice: after a step within a limit and after one past it.
    #[test]
    fn runs_past_limits_on_steps() {
        let mut session = Explorer::new();
        let src = "var x: 0..100 = 0\naction Near:\n    when x < 100\n    x += 1\n\
                   action Far:\n    when x < 100\n    x += 1\n\
                   expect \"near\": never Near then Near\nexpect \"far\": never Near then Far\n\
                   expect \"last\": always x < 1 or last step is Near\n\
                   check:\n    explore only where not (last step is Far)\n";
        let doc = session.check(src);
        assert!(doc.contains("\"states\":201"), "{doc}");
        let ids = |rule| session.trace_ids(0, rule);
        let step = |from, to| {
            let out = session.outgoing(0, from, 0, None);
            let edge = out[1..].chunks(2).find(|e| e[0] == to);
            edge.map(|e| e[1])
        };
        let units =
            |ids: Vec<u32>| -> Vec<_> { ids.windows(2).map(|w| step(w[0], w[1])).collect() };
        assert_eq!(units(ids(0)), [Some(0), Some(0)]);
        assert_eq!(units(ids(1)), [Some(0), Some(1)]);
        assert_eq!(units(ids(2)), [Some(1)]);

        // Also where the search knows a state by other names. The last one is
        // past the limit, so no step leaves it.
        let src = "actor W count 2:\n    var n: 0..9 = 0\n    action Up:\n        when n < 9\n        n += 1\n\
                   \x20   action Far:\n        when n < 9\n        n += 1\n\
                   expect \"y\": always not (some w in W: last step is w.Far) or (sum w in W: w.n) < 2\n\
                   check:\n    deadlock off\n    explore only where not (some w in W: last step is w.Far)\n";
        session.check(src);
        let ids = session.trace_ids(0, 0);
        let edges = ids.windows(2).map(|w| {
            let out = session.outgoing(0, w[0], 0, None);
            out[1..].chunks(2).any(|e| e[0] == w[1])
        });
        assert_eq!(edges.collect::<Vec<_>>(), [true, true]);
        assert_eq!(session.outgoing(0, ids[2], 0, None), [0]);
    }

    #[test]
    fn compact_graph_keeps_real_ids_and_filters_edges() {
        let mut session = Explorer::new();
        let doc = session.check("var n: 0..256 = 0\naction Up:\n    when n < 256\n    n += 1\nexpect \"done\": possible n == 256");
        assert!(doc.contains("\"states\":257"));
        assert!(doc.contains("\"graph\":null"));
        assert_eq!(session.initial(0), Some(0));
        assert_eq!(session.trace_ids(0, 0).last(), Some(&256));
        assert_eq!(
            session.project(0, &[0, 128, 257], None, "all"),
            vec![128, 0, 1, 127, 129, 128, 0, 128, 0, 1, 0, 1]
        );
        assert_eq!(
            session.project(0, &[0, 257], None, "terminal"),
            vec![1, 256, 0, 0]
        );
        assert_eq!(session.project(0, &[0, 257], None, "branch"), vec![0; 4]);
        assert_eq!(session.project(0, &[0, 257], Some(9), "all"), vec![0; 4]);
        assert!(session.project(0, &[0, 258], None, "all").is_empty());
        assert_eq!(session.outgoing(0, 255, 0, None), vec![1, 256, 0]);
        assert_eq!(session.outgoing(0, 256, 0, None), vec![0]);
        assert!(session.state(0, 257).is_none());
        session.check("var x: bool = false");
        assert_eq!(session.initial(0), Some(0));
    }
}

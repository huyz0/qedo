//! Resumable interactive BFS for browsers without shared memory. Workers
//! evaluate units. Only the owner interns states, checks properties, applies
//! limits and records trace parents, always in serial discovery order.
//! Messages are private to workers compiled from the same WASM module.
use super::*;
use crate::{checkpoint, exec, report};
use std::io;

pub struct Search {
    model: Model,
    builder: Builder,
    original_notes: usize,
    next: usize,
    scratch: Bufs,
}

impl Search {
    pub fn start(mut model: Model) -> Option<Self> {
        if model.settings.engine != Engine::Explore || model.settings.approximate {
            return None;
        }
        let (init, original_notes) = report::prepare(&mut model).ok()?;
        let mut builder = Builder::new(&model, init);
        if builder.plan.is_some() {
            builder.plan = Some(Err("every step is kept to show the whole graph"));
        }
        Some(Self {
            model,
            builder,
            original_notes,
            next: 0,
            scratch: Bufs::default(),
        })
    }

    pub fn available(&self) -> usize {
        self.builder.g.states.len() - self.next
    }

    /// Copy a consecutive range before processing the owner's own chunk.
    pub fn request(&self, offset: usize, count: usize) -> io::Result<Vec<u8>> {
        let mut out = Out::new(Vec::new());
        let first = self.next + offset;
        out.len(first)?;
        out.len(count)?;
        let graph = &self.builder.g;
        for id in first..first + count {
            let id = id as u32;
            out.u32(graph.depth(id))?;
            out.bytes(graph.states.bytes(id))?;
        }
        out.finish()
    }

    fn advance(&mut self, remote: Option<&[Vec<Step>]>) {
        let b = &mut self.builder;
        let id = self.next as u32;
        let mut cx = b.ctx(false);
        cx.remote = remote;
        let x = expand_stored(&self.model, &b.g, id, &cx, &mut self.scratch);
        let first = b.g.next_step();
        let expanded = b.absorb(&self.model, id, x, &mut self.scratch, &mut [].iter());
        b.g.edge_start.push(first);
        b.g.expanded.push(expanded);
        self.scratch.clear();
        self.next += 1;
    }

    pub fn local(&mut self, count: usize) {
        for _ in 0..count {
            self.advance(None);
        }
    }

    pub fn accept(&mut self, bytes: &[u8]) -> io::Result<()> {
        checkpoint::verify(bytes)?;
        let mut input = In(bytes);
        let first = input.len(u32::MAX.into())?;
        if first != self.next {
            return Err(checkpoint::bad("out of order frontier"));
        }
        let count = input.len(self.available() as u64)?;
        let mut units: Vec<Vec<Step>> = vec![Vec::new(); self.model.units.len()];
        for _ in 0..count {
            for steps in &mut units {
                steps.clear();
                for _ in 0..input.len(u32::MAX.into())? {
                    steps.push(read_step(&mut input)?);
                }
            }
            self.advance(Some(&units));
        }
        Ok(())
    }

    pub fn finish(mut self) -> (report::Report, Option<Graph>) {
        assert_eq!(self.available(), 0);
        let end = self.builder.g.next_step();
        self.builder.g.edge_start.push(end);
        let result = self.builder.finish(&self.model, 1);
        let mut graph = None;
        let opts = report::interactive_options();
        let report = report::conclude(
            self.model,
            &opts,
            &mut { report::EFFORT },
            Some(&mut graph),
            self.original_notes,
            result,
        );
        (report, graph)
    }
}

/// The helper needs no graph, only the same compiled program and the
/// encoded states. Skip the same cuts as the owner before executing units.
pub fn expand(m: &Model, bytes: &[u8]) -> io::Result<Vec<u8>> {
    checkpoint::verify(bytes)?;
    let mut input = In(bytes);
    let mut out = Out::new(Vec::new());
    let first = input.len(u32::MAX.into())?;
    let count = input.len(u32::MAX.into())?;
    out.len(first)?;
    out.len(count)?;
    let layout = crate::store::Layout::new(
        m.slots.len(),
        usize::from(!m.settings.step_limits.is_empty()),
        m.settings.ignored(),
    )
    .with_key(m.settings.view().is_some());
    let mut steps = Vec::new();
    let patience = Patience::new(&|| false);
    for _ in 0..count {
        let depth = input.u32()?;
        let state = crate::store::decode(&input.bytes()?, &layout);
        let skip = m.settings.max_depth.is_some_and(|d| depth as usize >= d)
            || state.get(m.slots.len()) == Some(&PAST)
            || !explored(m, &state);
        for u in 0..m.units.len() {
            if !skip {
                exec::steps(m, &state, u, &patience, &mut steps);
            }
            out.len(steps.len())?;
            for step in steps.drain(..) {
                write_step(&mut out, step)?;
            }
        }
    }
    out.finish()
}

fn write_step(out: &mut Out<Vec<u8>>, step: Step) -> io::Result<()> {
    match step {
        Step::Error(e) => {
            out.u8(1)?;
            out.error(&e)
        }
        Step::Beyond(what) => {
            out.u8(2)?;
            out.u8(what as u8)
        }
        Step::Next {
            changes,
            events,
            progress,
            past,
            ..
        } => {
            out.u8(0)?;
            out.bool(progress)?;
            out.bool(past)?;
            out.len(changes.len())?;
            for (slot, v) in changes {
                out.u32(slot)?;
                out.value(&v)?;
            }
            out.len(events.as_slice().len())?;
            for e in events.as_slice() {
                out.event(e)?;
            }
            Ok(())
        }
    }
}

fn read_step(input: &mut In<&[u8]>) -> io::Result<Step> {
    Ok(match input.u8()? {
        1 => Step::Error(input.error()?),
        2 => Step::Beyond(Beyond::ALL[input.u8()? as usize]),
        0 => {
            let progress = input.bool()?;
            let past = input.bool()?;
            let changes = (0..input.len(u32::MAX.into())?)
                .map(|_| Ok((input.u32()?, input.value()?)))
                .collect::<io::Result<_>>()?;
            let events = (0..input.len(u32::MAX.into())?)
                .map(|_| input.event())
                .collect::<io::Result<_>>()?;
            // Weights affect simulation only.
            Step::Next {
                changes,
                events: exec::Events::received(events),
                progress,
                past,
                share: 1.0,
            }
        }
        _ => return Err(checkpoint::bad("step tag")),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn model(src: &str) -> Model {
        let parsed = qedo_core::parse(src);
        assert!(!parsed.has_errors(), "{:?}", parsed.diagnostics);
        crate::compile::compile(src, &parsed.model)
            .unwrap()
            .remove(0)
    }

    fn compare(src: &str) {
        let m = model(src);
        let mut search = Search::start(m.clone()).unwrap();
        while search.available() > 0 {
            let request = search.request(0, search.available()).unwrap();
            let results = expand(&m, &request).unwrap();
            search.accept(&results).unwrap();
        }
        let (actual, graph) = search.finish();
        let (expected, serial) = report::run_interactive(m, &mut { report::EFFORT });
        assert_eq!(
            crate::json::editor_document(src, &[actual]),
            crate::json::editor_document(src, &[expected])
        );
        let g = graph.unwrap();
        let s = serial.unwrap();
        assert!(s.complete && g.complete);
        assert_eq!(g.states.len(), s.states.len());
        for id in 0..g.states.len() as u32 {
            assert_eq!(g.state(id), s.state(id));
            assert_eq!(g.out(id), s.out(id));
            assert_eq!(g.path_to(id), s.path_to(id));
        }
    }

    #[test]
    fn preserves_every_edge_and_trace() {
        compare("var n: 0..100 = 0\naction Up:\n    when n < 100\n    n += 1");
        compare(include_str!("../../tests/cases/step_limits.qed"));
        compare(include_str!("../../tests/cases/step_limits_all_but.qed"));
        compare(include_str!(
            "../../../../examples/messaging/rendezvous.qed"
        ));
        compare("var n: 0..3 = 0\naction Inc:\n    n += 1\nexpect \"tiny\": always n < 3\ncheck:\n    skip orders on");
        compare("var n: int = 0\naction Inc:\n    n += 1\ncheck:\n    int in 0..2");
    }

    #[test]
    fn only_explicit_exact_models() {
        let mut m = model("var x: bool = false");
        m.settings.engine = Engine::Simulate;
        assert!(Search::start(m.clone()).is_none());
        m.settings.engine = Engine::Explore;
        m.settings.approximate = true;
        assert!(Search::start(m).is_none());
    }

    #[test]
    fn ordered_slices_and_local_prefix() {
        let m = model("var n: 0..5 = any\naction Up:\n    when n < 5\n    n += 1");
        let mut search = Search::start(m.clone()).unwrap();
        assert_eq!(search.available(), 6);
        let second = expand(&m, &search.request(2, 4).unwrap()).unwrap();
        assert!(search.accept(&second).is_err());
        search.local(2);
        assert_eq!(search.available(), 4);
        search.accept(&second).unwrap();
        assert_eq!(search.available(), 0);
        assert!(search.accept(&second).is_err());
        let (actual, _) = search.finish();
        assert_eq!(actual.steps, 5);
    }

    #[test]
    fn no_unit_execution_at_cuts() {
        for limit in [
            "max depth 1",
            "explore only where n == 0",
            "explore only where n == was n",
        ] {
            let m = model(&format!(
                "var n: 0..2 = 0\naction Up:\n    n += 1\ncheck:\n    {limit}"
            ));
            let mut search = Search::start(m.clone()).unwrap();
            let initial = expand(&m, &search.request(0, 1).unwrap()).unwrap();
            search.accept(&initial).unwrap();
            assert_eq!(search.available(), 1);
            let response = expand(&m, &search.request(0, 1).unwrap()).unwrap();
            let mut input = In(response.as_slice());
            assert_eq!(input.u64().unwrap(), 1);
            assert_eq!(input.u64().unwrap(), 1);
            assert_eq!(input.u64().unwrap(), 0);
            search.accept(&response).unwrap();
            assert_eq!(search.finish().0.steps, 1);
        }
    }
}

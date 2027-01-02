//! Overlapping entry calls, independent registers and one receiver.
use super::*;
use crate::{bindings, spec::Spec};

#[derive(Clone, Debug)]
pub struct Event {
    pub call: usize,
    pub site: Site,
}
#[derive(Debug)]
pub struct Schedule<const N: usize = 2> {
    pub events: Vec<Event>,
    pub post: BTreeMap<String, String>,
    pub results: [Val; N],
}
#[derive(Debug)]
pub struct Exploration<const N: usize = 2> {
    pub schedules: Vec<Schedule<N>>,
    pub inputs: BTreeMap<String, Option<Width>>,
    pub widths: BTreeMap<String, Width>,
}

#[derive(Clone)]
struct Store {
    key: (usize, String),
    value: Val,
    site: Site,
}

#[derive(Clone)]
struct History<'a, const N: usize> {
    calls: [State<'a>; N],
    queues: [std::collections::VecDeque<Store>; N],
    results: [Option<Val>; N],
    events: Vec<Event>,
}

fn supported(entry: &Function) -> Result<(), String> {
    let [block] = entry.blocks.as_slice() else {
        return Err("schedules require one block".into());
    };
    if block.len() > 32 {
        return Err("schedules allow 32 instructions per call".into());
    }
    for (_, ty) in entry.params.iter().skip(1) {
        if matches!(ty, Type::Ref) {
            return Err("schedules need scalar arguments".into());
        }
    }
    for instr in block {
        match &instr.op {
            Op::Let(_)
            | Op::Math(..)
            | Op::Cast(..)
            | Op::Test(..)
            | Op::Same(..)
            | Op::Not(_)
            | Op::And(..)
            | Op::Or(..)
            | Op::At(..)
            | Op::Lock(_)
            | Op::Unlock(_)
            | Op::Return(_) => {}
            Op::Get(_, _, Type::Int(_) | Type::Bool)
            | Op::Put(_, _, Type::Int(_) | Type::Bool, _) => {}
            _ => return Err("unsupported schedule instruction".into()),
        }
    }
    Ok(())
}

/// Enumerate every shared-operation ordering under sequential consistency.
/// Reaching a limit discards the entire exploration.
pub fn explore(
    model: &str,
    fields: &BTreeMap<String, String>,
    a: &Program,
    b: &Program,
) -> Result<Exploration, String> {
    search(
        model,
        fields,
        [("left", a), ("right", b)],
        2048,
        false,
        None,
    )
}

/// FIFO store buffers with local forwarding and fences at locks and return.
pub fn explore_buffered(
    model: &str,
    fields: &BTreeMap<String, String>,
    a: &Program,
    b: &Program,
) -> Result<Exploration, String> {
    search(model, fields, [("left", a), ("right", b)], 8192, true, None)
}

pub(crate) fn search<const N: usize>(
    model: &str,
    fields: &BTreeMap<String, String>,
    entries: [(&str, &Program); N],
    mut budget: usize,
    buffered: bool,
    mut deadlock: Option<&mut Option<Vec<Event>>>,
) -> Result<Exploration<N>, String> {
    let limit = budget;
    let spec = Spec::read(model, "@init")?;
    let a = entries[0].1;
    let bound = bindings(&spec, fields, a)?;
    for (_, p) in entries {
        bindings(&spec, fields, p)?;
        supported(&p.functions[&p.entry])?;
    }
    let mut machine = Machine {
        program: a,
        bound: &bound,
        run: Run::default(),
        accesses: BTreeSet::new(),
        single: true,
    };
    let calls =
        entries.map(|(side, p)| start(&mut machine, &p.functions[&p.entry], &format!("{side}_")));
    let mut work = vec![History {
        calls,
        queues: std::array::from_fn(|_| Default::default()),
        results: [const { None }; N],
        events: vec![],
    }];
    let mut schedules = vec![];
    while let Some(pair) = work.pop() {
        budget = budget
            .checked_sub(1)
            .ok_or_else(|| format!("schedule search exceeded {limit} states"))?;
        if pair.results.iter().all(Option::is_some) {
            let mut post = spec.state("pre_");
            for ((_, path), value) in &pair.calls[0].memory {
                let name = &bound[path].0;
                let term = match value {
                    Val::Int(t) | Val::Bool(t) => t,
                    _ => return Err("non-scalar receiver".into()),
                };
                post.insert(name.clone(), term.clone());
            }
            schedules.push(Schedule {
                events: pair.events,
                post,
                results: pair.results.map(Option::unwrap),
            });
            continue;
        }
        let mut blocked = true;
        let mut waiting = vec![];
        for i in (0..N).rev() {
            if pair.results[i].is_some() {
                continue;
            }
            // Each call sees global memory overlaid with its own pending writes.
            // Publish the oldest write wherever no newer local write masks it.
            if !pair.queues[i].is_empty() {
                let mut flush = pair.clone();
                let store = flush.queues[i].pop_front().unwrap();
                for (c, queue) in flush.calls.iter_mut().zip(&flush.queues) {
                    if !queue.iter().any(|s| s.key == store.key) {
                        c.memory.insert(store.key.clone(), store.value.clone());
                    }
                }
                flush.events.push(Event {
                    call: i,
                    site: (format!("flush({})", store.site.0), store.site.1),
                });
                work.push(flush);
                blocked = false;
            }
            let mut next = pair.clone();
            let call = &mut next.calls[i];
            // Local instructions cannot observe the other call. Execute up
            // to and including the next shared operation or return.
            loop {
                let frame = &mut call.frames[0];
                let instr = &frame.function.blocks[0][frame.next];
                frame.next += 1;
                let site = (
                    frame.function.file.clone(),
                    instr.line.unwrap_or(frame.function.line),
                );
                if matches!(instr.op, Op::Lock(_) | Op::Unlock(_) | Op::Return(_))
                    && !pair.queues[i].is_empty()
                {
                    break;
                }
                let target = match &instr.op {
                    Op::Put(Operand::Reg(reg), field, ..) if buffered => {
                        let Some(Val::Ref(id, path)) = frame.regs.get(reg.as_str()) else {
                            return Err("expected store receiver".into());
                        };
                        Some((*id, join(path, field)))
                    }
                    _ => None,
                };
                let outcome = machine.step(call, instr, &site, &mut vec![])?;
                if let Some(outcome) = outcome {
                    let Outcome::Return(value) = outcome else {
                        return Err("exception in schedule".into());
                    };
                    if !call.held.is_empty() {
                        return Err("lock held on return".into());
                    }
                    next.results[i] = Some(value);
                } else {
                    if let Some(reg) = &instr.to {
                        if let Some(Val::Int(t) | Val::Bool(t)) =
                            call.frames[0].regs.get(reg.as_str())
                        {
                            crate::spec::check_expansion(t)
                                .map_err(|_| "schedule expression too large")?;
                        }
                    }
                    if !matches!(
                        instr.op,
                        Op::Get(..) | Op::Put(..) | Op::Lock(_) | Op::Unlock(_)
                    ) {
                        continue;
                    }
                }
                if let Some(lock) = call.held.iter().find(|&l| {
                    pair.calls
                        .iter()
                        .enumerate()
                        .any(|(j, c)| j != i && c.held.contains(l))
                }) {
                    waiting.push(Event {
                        call: i,
                        site: (format!("waiting for {lock} at {}", site.0), site.1),
                    });
                    break;
                }
                if call.memory.keys().any(|(_, p)| !bound.contains_key(p)) {
                    return Err("unmapped receiver access".into());
                }
                if !call.exact.is_empty() {
                    return Err("schedule arithmetic must be exact".into());
                }
                if let Some(key) = target {
                    next.queues[i].push_back(Store {
                        value: call.memory[&key].clone(),
                        key,
                        site: site.clone(),
                    });
                }
                next.events.push(Event { call: i, site });
                if !buffered {
                    let memory = call.memory.clone();
                    for c in &mut next.calls {
                        c.memory.clone_from(&memory);
                    }
                }
                work.push(next);
                blocked = false;
                break;
            }
        }
        if blocked {
            let record = deadlock.as_deref_mut().ok_or("calls blocked on locks")?;
            let mut prefix = pair.events;
            prefix.extend(waiting);
            record.get_or_insert(prefix);
        }
    }
    if !machine.run.assumptions.is_empty() {
        return Err("schedule requires assumptions".into());
    }
    Ok(Exploration {
        schedules,
        inputs: machine.run.symbols,
        widths: machine.run.widths,
    })
}

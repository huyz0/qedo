//! Two overlapping entry calls, independent registers and one receiver.
use super::*;
use crate::{bindings, spec::Spec};

#[derive(Clone, Debug)]
pub struct Event {
    pub call: usize,
    pub site: Site,
}
#[derive(Debug)]
pub struct Schedule {
    pub events: Vec<Event>,
    pub post: BTreeMap<String, String>,
    pub results: [Val; 2],
}
#[derive(Debug)]
pub struct Exploration {
    pub schedules: Vec<Schedule>,
    pub inputs: BTreeMap<String, Option<Width>>,
    pub widths: BTreeMap<String, Width>,
}

#[derive(Clone)]
struct Pair<'a> {
    calls: [State<'a>; 2],
    results: [Option<Val>; 2],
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
    let spec = Spec::read(model, "@init")?;
    let bound = bindings(&spec, fields, a)?;
    bindings(&spec, fields, b)?;
    let left = &a.functions[&a.entry];
    let right = &b.functions[&b.entry];
    supported(left)?;
    supported(right)?;
    // Calls cannot invoke other functions, so both use the same execution
    // engine and field-width table without sharing argument symbols.
    let mut machine = Machine {
        program: a,
        bound: &bound,
        run: Run::default(),
        accesses: BTreeSet::new(),
        single: true,
    };
    let calls = [
        start(&mut machine, left, "left_"),
        start(&mut machine, right, "right_"),
    ];
    let mut work = vec![Pair {
        calls,
        results: [None, None],
        events: vec![],
    }];
    let mut schedules = vec![];
    let mut budget = 2048usize;
    while let Some(pair) = work.pop() {
        budget = budget
            .checked_sub(1)
            .ok_or("schedule search exceeded 2048 states")?;
        if let [Some(first), Some(second)] = pair.results {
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
                results: [first, second],
            });
            continue;
        }
        let mut blocked = true;
        for (i, j) in [(1, 0), (0, 1)] {
            if pair.results[i].is_some() {
                continue;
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
                if call.held.iter().any(|l| pair.calls[j].held.contains(l)) {
                    break;
                }
                if call.memory.keys().any(|(_, p)| !bound.contains_key(p)) {
                    return Err("unmapped receiver access".into());
                }
                if !call.exact.is_empty() {
                    return Err("schedule arithmetic must be exact".into());
                }
                next.events.push(Event { call: i, site });
                next.calls[j].memory = call.memory.clone();
                work.push(next);
                blocked = false;
                break;
            }
        }
        if blocked {
            return Err("both calls blocked on locks".into());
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

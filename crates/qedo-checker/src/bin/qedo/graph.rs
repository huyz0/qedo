//! Stream the retained search graph, including graphs too large for the
//! inline preview. State IDs are the search IDs, even for equal projections.
use super::{model, parse_args, usage};
use qedo_checker::{explore::STUTTER, ir::Engine, report};
use serde_json::json;
use std::process::ExitCode;

pub(super) fn run(rest: &[String]) -> ExitCode {
    let Some(args) = parse_args(rest, &["--dot", "--json"], &["--max-states"]) else {
        return usage();
    };
    let [path] = args.files.as_slice() else {
        return usage();
    };
    let json = args.flag("--json");
    if json && args.flag("--dot") {
        return usage();
    }
    let (_, mut m) = match model(path, None) {
        Ok(pair) => pair,
        Err(code) => return code,
    };
    let Some(limit @ 1..) = args.number("--max-states", m.settings.max_states) else {
        return usage();
    };
    m.settings.max_states = limit;
    let error = ExitCode::from(2);
    if matches!(m.settings.engine, Engine::Simulate) {
        eprintln!("A state graph requires engine explore.");
        return error;
    }
    let (r, graph) = report::run_interactive(m, &mut { report::EFFORT });
    if report::stopped(&r) {
        eprintln!("{}", report::render(&r));
        return error;
    }
    let Some(g) = graph.filter(|g| g.complete) else {
        eprintln!("The checker did not retain the graph.");
        return error;
    };
    let m = &r.model;
    let partial = r.limits.any();
    let ids = 0..g.states.len() as u32;
    if json {
        let slots = m.slots.iter().map(|s| &s.name).collect::<Vec<_>>();
        print!(
            "{{\"partial\":{partial},\"init\":{},\"slots\":{},\"states\":[",
            json!(g.init),
            json!(slots)
        );
    } else {
        println!("digraph qedo {{");
        if partial {
            println!("  label=\"Partial exploration\";");
        }
        for id in &g.init {
            println!("  s{id} [shape=doublecircle];");
        }
    }
    let mut sep = "";
    for id in ids.clone() {
        let state = g.state(id);
        let values = state.iter().map(|v| m.show(v)).collect::<Vec<_>>();
        if json {
            print!("{sep}{}", json!({"id":id,"values":values}));
            sep = ",";
        } else {
            let mut lines = vec![format!("s{id}")];
            for (slot, v) in m.slots.iter().zip(values) {
                lines.push(format!("{} = {v}", slot.name));
            }
            println!("  s{id} [label={}];", json!(lines.join("\n")));
        }
    }
    if json {
        print!("],\"edges\":[");
    }
    sep = "";
    for from in ids {
        for e in g.out(from) {
            if e.unit == STUTTER {
                continue;
            }
            let label = report::describe_step(m, Some(e.unit), &g.events[e.ev as usize].0);
            if json {
                print!(
                    "{sep}{}",
                    json!({"from":from,"to":e.to,"unit":e.unit,"label":label})
                );
                sep = ",";
            } else {
                println!("  s{from} -> s{} [label={}];", e.to, json!(label));
            }
        }
    }
    if json {
        print!("]");
    }
    println!("}}");
    if partial {
        eprintln!("Partial graph. Exploration reached a limit.");
        ExitCode::from(3)
    } else {
        ExitCode::SUCCESS
    }
}

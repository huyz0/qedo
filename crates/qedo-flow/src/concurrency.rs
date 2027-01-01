//! Conservative shared-state analysis for calls on the same receiver.
use super::*;

/// Canonical receiver paths, including accesses through aliases and callees.
#[derive(Debug)]
pub struct Accesses {
    pub reads: BTreeSet<String>,
    pub writes: BTreeSet<String>,
    pub locksets: BTreeMap<String, BTreeSet<String>>,
}

impl Accesses {
    /// A read/read overlap does not conflict. Include self-pairs to represent
    /// two invocations of the same entry.
    pub fn conflicts(&self, other: &Self) -> BTreeSet<String> {
        self.writes
            .intersection(&other.reads)
            .chain(other.writes.intersection(&self.reads))
            .chain(self.writes.intersection(&other.writes))
            .cloned()
            .collect()
    }
}

/// Inventory all explored paths. Unknown effects cannot justify independence.
pub fn accesses(
    model: &str,
    fields: &BTreeMap<String, String>,
    program: &Program,
) -> Result<Accesses, String> {
    let spec = Spec::read(model, "@init")?;
    let bound = bindings(&spec, fields, program)?;
    let run = exec::run(program, &bound)?;
    if run.paths.is_empty() {
        return Err("no completed path".into());
    }
    if let Some(why) = run.assumptions.first() {
        return Err(format!("depends on assumption: {why}"));
    }
    for path in run.paths {
        if let Outcome::Unsupported(why) = path.outcome {
            return Err(why);
        }
    }
    Ok(Accesses {
        reads: run.reads,
        writes: run.writes,
        locksets: run.locksets,
    })
}

impl Accesses {
    /// Each conflicting field needs at least one common receiver lock.
    /// An empty set means protection has not been established.
    pub fn protection(&self, other: &Self) -> BTreeMap<String, BTreeSet<String>> {
        self.conflicts(other)
            .into_iter()
            .map(|field| {
                let held = self.locksets[&field]
                    .intersection(&other.locksets[&field])
                    .cloned()
                    .collect();
                (field, held)
            })
            .collect()
    }
}

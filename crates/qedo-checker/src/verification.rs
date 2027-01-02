//! Verification tasks in deterministic report order. Dependencies are
//! structural: only history checks consume other tasks' proof results.
use std::collections::BTreeSet;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Task {
    Model,
    Initialization,
    Inventory,
    Method(String),
    Pair(String, String),
    Triple(String, String, String),
}

impl Task {
    /// A failed or incomplete prerequisite blocks the dependent proof.
    pub fn prerequisites(&self) -> BTreeSet<Self> {
        use Task::*;
        let methods = match self {
            Pair(a, b) => vec![a, b],
            Triple(a, b, c) => vec![a, b, c],
            _ => vec![],
        };
        methods.into_iter().cloned().map(Method).collect()
    }
}

/// Build a topologically ordered graph including self-interference.
/// No bindings means model checking alone.
pub fn plan(actions: impl IntoIterator<Item = String>, triples: bool) -> Vec<Task> {
    use Task::*;
    let names = actions
        .into_iter()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect::<Vec<_>>();
    let mut tasks = vec![Model];
    if names.is_empty() {
        return tasks;
    }
    tasks.extend([Initialization, Inventory]);
    tasks.extend(names.iter().cloned().map(Method));
    for (i, a) in names.iter().enumerate() {
        for (j, b) in names.iter().enumerate().skip(i) {
            tasks.push(Pair(a.clone(), b.clone()));
            if triples {
                for c in &names[j..] {
                    tasks.push(Triple(a.clone(), b.clone(), c.clone()));
                }
            }
        }
    }
    tasks
}

#[cfg(test)]
mod tests {
    use super::{plan, Task::*};
    #[test]
    fn dependencies_precede_consumers() {
        assert_eq!(plan([], true), [Model]);
        let a = String::from("a");
        let b = String::from("b");
        let tasks = plan([b.clone(), a.clone(), a.clone()], false);
        assert_eq!(
            tasks,
            [
                Model,
                Initialization,
                Inventory,
                Method(a.clone()),
                Method(b.clone()),
                Pair(a.clone(), a.clone()),
                Pair(a.clone(), b.clone()),
                Pair(b.clone(), b.clone())
            ]
        );
        for task in &tasks[..5] {
            assert!(task.prerequisites().is_empty());
        }
        assert_eq!(tasks[5].prerequisites().len(), 1);
        assert_eq!(tasks[6].prerequisites().len(), 2);
        let tasks = plan([a, b, "c".into()], true);
        assert_eq!(tasks.len(), 22);
        for (i, t) in tasks.iter().enumerate() {
            for dep in t.prerequisites() {
                assert!(tasks[..i].contains(&dep));
            }
        }
        assert_eq!(
            Triple("a".into(), "b".into(), "c".into())
                .prerequisites()
                .len(),
            3
        );
    }
}

/// Owned by one verification run. Nested maps reuse the same workers.
pub struct Workers(rayon_core::ThreadPool);

impl Workers {
    pub fn new(jobs: std::num::NonZeroUsize) -> Result<Self, String> {
        rayon_core::ThreadPoolBuilder::new()
            .num_threads(jobs.get())
            .build()
            .map(Self)
            .map_err(|e| e.to_string())
    }

    /// Each task has a unique output slot, independent of completion order.
    pub fn map<T: Sync, R: Send>(&self, items: &[T], run: impl Fn(&T) -> R + Sync) -> Vec<R> {
        let mut slots: Vec<_> = items.iter().map(|_| None).collect();
        let run = &run;
        self.0.scope(|scope| {
            for (item, slot) in items.iter().zip(&mut slots) {
                scope.spawn(move |_| *slot = Some(run(item)));
            }
        });
        slots.into_iter().map(Option::unwrap).collect()
    }
}

#[test]
fn ordered_workers() {
    use std::sync::Barrier;
    let pool = Workers::new(2.try_into().unwrap()).unwrap();
    let barrier = Barrier::new(2);
    let ids = pool.map(&[1, 2], |i| {
        barrier.wait();
        (*i, std::thread::current().id())
    });
    assert_eq!((ids[0].0, ids[1].0), (1, 2));
    assert_ne!(ids[0].1, ids[1].1);
    let solo = Workers::new(1.try_into().unwrap()).unwrap();
    let nested = solo.map(&[1, 2], |_| {
        solo.map(&[0, 1], |_| std::thread::current().id())
    });
    assert_eq!(nested, vec![vec![nested[0][0]; 2]; 2]);
    assert!(solo.map::<u8, _>(&[], |_| ()).is_empty());
}

use crate::conform::{native, project::Project};

/// Validated receiver inputs. Ignored actions stay visible as coverage gaps.
pub struct Receiver {
    pub methods: Vec<(String, Project)>,
    pub ignored: BTreeSet<String>,
    pub host: String,
}

pub fn discover(
    path: &std::path::Path,
    text: &str,
    ast: &qedo_core::ast::Model,
    whole: &qedo_core::ast::Model,
    model: &crate::ir::Model,
) -> Result<Receiver, String> {
    let bindings = native::bindings(path, ast, Some(whole))?;
    let mut methods = Vec::new();
    let mut receivers = BTreeSet::new();
    for (key, target) in bindings.actions {
        let project = native::direct_project(path, text, ast, whole, model, &key)?;
        receivers.insert((target.host, project.path.clone()));
        methods.push((key, project));
    }
    if receivers.len() != 1 {
        return Err("group proofs need one receiver".into());
    }
    let (host, _) = receivers.pop_first().unwrap();
    Ok(Receiver {
        methods,
        ignored: bindings.ignored,
        host,
    })
}

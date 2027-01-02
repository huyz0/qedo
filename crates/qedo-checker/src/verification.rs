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

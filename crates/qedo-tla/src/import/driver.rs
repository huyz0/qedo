//! An assumption-only driver that branches on a command's exit status.
//! Never run a command supplied by a model. Enumerate the trial inputs and a
//! representative for each distinguishable return code, including OTHER.
use super::trace::{binding, call, reference};
use crate::ast::{ExprKind as E, Name, Names, UnitKind};
use crate::cfg::Config;
use std::collections::BTreeSet;

pub const WARNING:&str="External driver only. Qedo enumerates the inputs and simulated exit codes. It does not launch programs, check their results or write files.";

pub fn prepare(source: &str, config: &mut Config) -> Option<String> {
    if config.specification.is_some()
        || config.init.is_some()
        || config.next.is_some()
        || source.contains("qedoDriver")
        || !source.contains("IOEnvExec")
    {
        return None;
    }
    let module = crate::parse(source).ok()?;
    let unit = module.units.iter().find(|u| {
        matches!(&u.kind, UnitKind::Assume { .. }) && source[u.span.range()].contains("IOEnvExec")
    })?;
    let UnitKind::Assume { name: None, body } = &unit.kind else {
        return None;
    };
    let text = |e: &crate::ast::Expr| &source[e.span.range()];
    let mut cursor = body;
    let mut variables = vec![];
    let mut conditions = vec![];
    while let E::Quantified {
        all: true,
        bounds,
        body,
    } = &cursor.kind
    {
        for bound in bounds {
            let Names::Each(names) = &bound.names else {
                return None;
            };
            for n in names {
                variables.push(n.text.clone());
                conditions.push(format!("{} \\in {}", n.text, text(&bound.set)));
            }
        }
        cursor = body;
    }
    let E::Infix(or, skip, request) = &cursor.kind else {
        return None;
    };
    if or.op.name != "\\/" || variables.is_empty() {
        return None;
    }
    conditions.push(format!("~({})", text(skip)));
    let (ret, command, output) = binding(request)?;
    let [env, _] = call(command, "IOEnvExec")? else {
        return None;
    };
    let E::Record(fields) = &env.kind else {
        return None;
    };
    let E::List { and: true, items } = &output.kind else {
        return None;
    };
    let [case, write] = &items[..] else {
        return None;
    };
    let [_, _, file] = call(write, "CSVWrite")? else {
        return None;
    };
    for (name, value) in fields {
        if let Some([set]) = call(value, "RandomElement") {
            variables.push(name.text.clone());
            conditions.push(format!("{} \\in {}", name.text, text(set)));
        } else if text(value) != text(file) && !variables.iter().any(|n| n == text(value)) {
            return None;
        }
    }
    let E::Case {
        arms,
        other: Some(other),
    } = &case.kind
    else {
        return None;
    };
    call(other, "PrintT")?;
    let mut codes = BTreeSet::new();
    let mut branches = vec![];
    for (test, value) in arms {
        call(value, "PrintT")?;
        let E::Infix(eq, field, number) = &test.kind else {
            return None;
        };
        let E::Field(base, key) = &field.kind else {
            return None;
        };
        if eq.op.name != "="
            || key.text != "exitValue"
            || !matches!(reference(base)?,(v,[]) if v==ret)
        {
            return None;
        }
        let E::Number(n) = &number.kind else {
            return None;
        };
        let n = n.parse::<u32>().ok()?;
        if !codes.insert(n) {
            return None;
        }
        branches.push(format!("qedoDriverExit = {n} -> {}", branches.len() + 1));
    }
    let other = (0..=codes.len() as u32).find(|n| !codes.contains(n))?;
    codes.insert(other);
    let values = codes
        .iter()
        .map(u32::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    conditions.push(format!("qedoDriverExit \\in {{{values}}}"));
    conditions.push(format!(
        "qedoDriverBranch = CASE {} [] OTHER -> 0",
        branches.join(" [] ")
    ));
    variables.extend(["qedoDriverExit".into(), "qedoDriverBranch".into()]);
    let vars = variables.join(", ");
    let mut result = source.to_string();
    result.replace_range(
        unit.span.range(),
        &format!(
            "VARIABLES {vars}\nqedoDriverInit == /\\ {}\nqedoDriverNext == UNCHANGED <<{vars}>>\n",
            conditions.join("\n                  /\\ ")
        ),
    );
    let named = |name: &str| Name {
        text: name.into(),
        span: unit.span,
    };
    config.init = Some(named("qedoDriverInit"));
    config.next = Some(named("qedoDriverNext"));
    config.check_deadlock = Some(false);
    Some(result)
}

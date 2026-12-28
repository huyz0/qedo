//! Prints a `.cfg` file in the form that `tests/sany/Config.java` prints for TLC.

use qedo_tla::ast::Name;
use qedo_tla::cfg::{Config, To, Value};

pub fn print(config: &Config) -> String {
    let mut out = String::new();
    let mut names = |what: &str, names: &[Name]| {
        for name in names {
            out += &format!("{what} {}\n", name.text);
        }
    };
    names("specification", config.specification.as_slice());
    names("init", config.init.as_slice());
    names("next", config.next.as_slice());
    names("view", config.view.as_slice());
    names("symmetry", config.symmetry.as_slice());
    names("alias", config.alias.as_slice());
    names("invariant", &config.invariants);
    names("property", &config.properties);
    names("constraint", &config.constraints);
    names("action constraint", &config.action_constraints);
    names("postcondition", &config.postconditions);
    if let Some(on) = config.check_deadlock {
        out += &format!("deadlock {on}\n");
    }
    // TLC keeps no order between them.
    let mut lines: Vec<String> = Vec::new();
    for assign in &config.constants {
        let mut line = operator(&assign.name);
        if !assign.args.is_empty() {
            line += &format!("({})", values(&assign.args));
        }
        let module = assign.module.as_ref();
        let module = module.map_or(String::new(), |module| format!("[{}] ", module.text));
        line += &match &assign.to {
            To::Value(to) => format!(" = {module}{}", value(to)),
            To::Definition(to) => format!(" <- {module}{}", operator(to)),
        };
        lines.push(line);
    }
    lines.sort();
    for line in lines {
        out += &format!("{line}\n");
    }
    out
}

/// The name as TLC knows it.
fn operator(name: &Name) -> String {
    name.text.replace("<=", "\\leq").replace(">=", "\\geq")
}

fn values(values: &[Value]) -> String {
    let values: Vec<String> = values.iter().map(value).collect();
    values.join(", ")
}

fn value(this: &Value) -> String {
    match this {
        Value::Bool(b) => format!("bool {b}"),
        Value::Int(n) => format!("number {n}"),
        Value::String(text) => format!("string {text}"),
        Value::Model(name) => format!("name {name}"),
        Value::Set(members) => format!("{{{}}}", values(members)),
    }
}

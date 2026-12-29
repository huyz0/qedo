//! Reads modules with their `.cfg` file from texts.

use qedo_tla::cfg;
use qedo_tla::flat::*;
use qedo_tla::names::*;
use std::collections::HashMap;

/// The model, or the message.
pub fn flatten_text(
    find: &dyn Fn(&str) -> Option<String>,
    config: &str,
) -> std::result::Result<Spec, String> {
    let parsed = cfg::parse(config).map_err(|error| error.render(config))?;
    let (root, modules) = resolve("M", find).map_err(|problem| problem.render())?;
    let file = File {
        name: "M.cfg".to_string(),
        text: config.into(),
        as_written: None,
    };
    flatten(root, modules, &parsed, &file).map_err(|problem| problem.render())
}

/// The model from a text: the body of `M`, after a line `\* A` the body of `A`, and after
/// `\* cfg` the `.cfg` file.
pub fn split(text: &str) -> std::result::Result<Spec, String> {
    let mut bodies = HashMap::from([("M", String::new())]);
    let mut name = "M";
    for line in text.split_inclusive('\n') {
        match line.trim_end().strip_prefix("\\* ") {
            Some(next) if !next.contains(' ') => name = next,
            _ => *bodies.entry(name).or_default() += line,
        }
    }
    let config = bodies.remove("cfg").unwrap_or_default();
    let find = |name: &str| {
        let body = bodies.get(name)?;
        Some(format!("---- MODULE {name} ----\n{body}====\n"))
    };
    flatten_text(&find, &config)
}

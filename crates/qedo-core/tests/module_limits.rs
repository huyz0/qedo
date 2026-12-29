//! How many modules a model can have, and how long their names can be.

/// Every name of a module gets the names of the modules around it.
#[test]
fn modules_have_limits() {
    let errors = |text: &str, load: &dyn Fn(&str) -> Result<String, String>| {
        let parsed = qedo_core::refine::parse(text, Some(load));
        let all = parsed.diagnostics.into_iter();
        all.map(|d| d.message).collect::<Vec<_>>()
    };
    let one = |_: &str| Ok("model \"M\"\ndef one = 1\n".to_owned());
    let used = |name: &str| format!("use \"m.qed\" as {name}\nmodel \"X\"\nvar x: 0..1 = 0\n");
    assert_eq!(errors(&used(&"A".repeat(100)), &one), [""; 0]);
    let long = errors(&used(&"A".repeat(101)), &one);
    assert_eq!(long, ["the name of a module has at most 100 letters"]);

    // m1 uses m2, and so on.
    let depth = |last: usize| {
        let load = |name: &str| {
            let n: usize = name[1..name.len() - 4].parse().unwrap();
            let next = format!("use \"m{}.qed\" as N\n", n + 1);
            let next = if n < last { next } else { String::new() };
            Ok(format!("model \"M\"\n{next}def one = 1\n"))
        };
        let text = "use \"m1.qed\" as N\nmodel \"X\"\nvar x: 0..1 = 0\n";
        errors(text, &load)
    };
    assert_eq!(depth(20), [""; 0]);
    assert!(
        depth(21)[0].contains("at most 20 levels deep"),
        "{:?}",
        depth(21)
    );

    let many = |n: usize| {
        let uses = (0..n).map(|i| format!("use \"m.qed\" as M{i}\n"));
        errors(&format!("model \"X\"\n{}", uses.collect::<String>()), &one)
    };
    assert_eq!(many(1000), [""; 0]);
    assert_eq!(many(1001), ["a model can have at most 1000 modules"]);
}

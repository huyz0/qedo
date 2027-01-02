//! Combine checker and object results without losing their original evidence.
use serde_json::{json, Value};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Verdict {
    Proved,
    Incomplete,
    Counterexample,
}

impl Verdict {
    pub fn name(self) -> &'static str {
        match self {
            Self::Proved => "proved",
            Self::Incomplete => "incomplete",
            Self::Counterexample => "counterexample",
        }
    }
    pub fn code(self) -> u8 {
        match self {
            Self::Proved => 0,
            Self::Counterexample => 1,
            Self::Incomplete => 2,
        }
    }
}

pub struct Section {
    pub verdict: Verdict,
    pub evidence: Value,
}

impl Section {
    pub fn incomplete(reason: &str) -> Self {
        Self {
            verdict: Verdict::Incomplete,
            evidence: json!({"diagnostic":reason}),
        }
    }
    /// Only normal checker exits can establish a proof or a violation.
    pub fn checked(code: Option<i32>, evidence: Value) -> Self {
        let verdict = match code {
            Some(0) => Verdict::Proved,
            Some(1) => Verdict::Counterexample,
            _ => Verdict::Incomplete,
        };
        Self { verdict, evidence }
    }
    fn json(&self) -> Value {
        json!({"status":self.verdict.name(),"evidence":self.evidence})
    }
}

pub struct Summary {
    pub model: Section,
    /// None means no implementation was requested or declared.
    pub implementation: Option<Section>,
}

impl Summary {
    pub fn verdict(&self) -> Verdict {
        self.implementation
            .as_ref()
            .map_or(self.model.verdict, |s| self.model.verdict.max(s.verdict))
    }
    pub fn json(&self) -> Value {
        json!({"status":self.verdict().name(),"model":self.model.json(),"implementation":self.implementation.as_ref().map(Section::json)})
    }
    pub fn text(&self) -> String {
        let mut out = format!("Model: {}\n", self.model.verdict.name());
        if let Some(s) = &self.implementation {
            out.push_str(&format!("Implementation: {}\n", s.verdict.name()));
            if let Some(scope) = s.evidence["scope"].as_str() {
                out.push_str(&format!("  {scope}\n"));
            }
            if let Some(init) = s.evidence["initialization"]["status"].as_str() {
                out.push_str(&format!("  Initialization: {init}\n"));
            }
            if s.evidence["coverage_gap"] == true {
                out.push_str("  Coverage incomplete. See --json for details.\n");
            }
            for group in ["methods", "pairs", "triples"] {
                for row in s.evidence[group].as_array().into_iter().flatten() {
                    out.push_str(&format!(
                        "  {}: {}\n",
                        row["action"].as_str().unwrap_or("?"),
                        row["status"].as_str().unwrap_or("inconclusive")
                    ));
                    for detail in [&row["diagnostic"], &row["counterexample"]["schedule"]] {
                        if let Some(text) = detail.as_str() {
                            out.push_str(&format!("    {text}\n"));
                        }
                    }
                }
            }
        } else {
            out.push_str("Implementation: no bindings\n");
        }
        for section in std::iter::once(&self.model).chain(&self.implementation) {
            if let Some(why) = section.evidence["diagnostic"].as_str() {
                out.push_str(&format!("  {why}\n"));
            }
        }
        out.push_str(&format!("Verification: {}\n", self.verdict().name()));
        out
    }
}

#[test]
fn combine_results() {
    let mut s = Summary {
        model: Section::checked(Some(0), json!({"models":[]})),
        implementation: None,
    };
    assert_eq!(s.verdict().code(), 0);
    assert_eq!(
        s.text(),
        "Model: proved\nImplementation: no bindings\nVerification: proved\n"
    );
    assert!(s.json()["implementation"].is_null());
    s.implementation = Some(Section::incomplete("no source"));
    assert_eq!(s.verdict().code(), 2);
    assert!(s.text().contains("no source"));
    s.model = Section::checked(Some(1), json!({"trace":42}));
    assert_eq!(s.verdict().code(), 1);
    assert_eq!(s.json()["model"]["evidence"]["trace"], 42);
    s.model = Section::checked(Some(3), Value::Null);
    assert_eq!(s.verdict(), Verdict::Incomplete);
    s.implementation = Some(Section::checked(
        Some(1),
        json!({"scope":"pairs","initialization":{"status":"proved"},"coverage_gap":true,"methods":[{"action":"a","status":"proved"}],"pairs":[{"action":"a + a","status":"counterexample","counterexample":{"schedule":"events"}}],"triples":[{"diagnostic":"blocked"}]}),
    ));
    assert_eq!(s.json()["status"], "counterexample");
    assert_eq!(s.text(),"Model: incomplete\nImplementation: counterexample\n  pairs\n  Initialization: proved\n  Coverage incomplete. See --json for details.\n  a: proved\n  a + a: counterexample\n    events\n  ?: inconclusive\n    blocked\nVerification: counterexample\n");
    assert_eq!(
        Section::checked(None, Value::Null).verdict,
        Verdict::Incomplete
    );
}

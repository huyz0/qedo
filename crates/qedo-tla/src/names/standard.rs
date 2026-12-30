//! The standard modules. TLC computes their operators with its own code, and so does Qedo.

use super::library;

pub struct Standard {
    pub name: &'static str,
    /// The modules whose names it passes on.
    pub extends: &'static [&'static str],
    /// Each operator, and how many arguments each of its arguments takes.
    pub operators: &'static [(&'static str, &'static [usize])],
}

const VALUE: &[usize] = &[];
const ONE: &[usize] = &[0];
const TWO: &[usize] = &[0, 0];
const THREE: &[usize] = &[0, 0, 0];

pub static STANDARD: &[Standard] = &[
    Standard {
        name: "Naturals",
        extends: &[],
        operators: &[
            ("Nat", VALUE),
            ("+", TWO),
            ("-", TWO),
            ("*", TWO),
            ("^", TWO),
            ("<", TWO),
            (">", TWO),
            ("<=", TWO),
            (">=", TWO),
            ("%", TWO),
            ("\\div", TWO),
            ("..", TWO),
        ],
    },
    Standard {
        name: "Integers",
        extends: &["Naturals"],
        operators: &[("Int", VALUE), ("-.", ONE)],
    },
    Standard {
        name: "Reals",
        extends: &["Integers"],
        operators: &[("Real", VALUE), ("/", TWO), ("Infinity", VALUE)],
    },
    Standard {
        name: "Sequences",
        extends: &[],
        operators: &[
            ("Seq", ONE),
            ("Len", ONE),
            ("\\o", TWO),
            ("Append", TWO),
            ("Head", ONE),
            ("Tail", ONE),
            ("SubSeq", THREE),
            ("SelectSeq", &[0, 1]),
        ],
    },
    Standard {
        name: "FiniteSets",
        extends: &[],
        operators: &[("IsFiniteSet", ONE), ("Cardinality", ONE)],
    },
    Standard {
        name: "TLC",
        extends: &["Qedo_TLC"],
        operators: &[
            ("Print", TWO),
            ("PrintT", ONE),
            ("Assert", TWO),
            ("JavaTime", VALUE),
            ("TLCGet", ONE),
            ("TLCSet", TWO),
            (":>", TWO),
            ("@@", TWO),
            ("RandomElement", ONE),
            ("Any", VALUE),
            ("ToString", ONE),
            ("TLCEval", ONE),
        ],
    },
    Standard {
        name: "TLCExt",
        extends: &["Qedo_TLCExt"],
        operators: &[
            ("AssertError", TWO),
            ("TLCGetOrDefault", TWO),
            ("TLCGetAndSet", &[0, 2, 0, 0]),
            ("Trace", VALUE),
            ("CounterExample", VALUE),
            ("ToTrace", ONE),
            ("TLCModelValue", ONE),
            ("PickSuccessor", ONE),
            ("TLCFP", ONE),
            ("TLCEvalDefinition", ONE),
        ],
    },
    Standard {
        name: "Randomization",
        extends: &[],
        operators: &[
            ("RandomSubset", TWO),
            ("RandomSetOfSubsets", THREE),
            ("TestRandomSetOfSubsets", THREE),
        ],
    },
    // The modules for proofs. What they define is used only in proofs, which are not read.
    Standard {
        name: "TLAPS",
        extends: &[],
        operators: &[],
    },
    Standard {
        name: "NaturalsInduction",
        extends: &["Integers"],
        operators: &[],
    },
    Standard {
        name: "WellFoundedInduction",
        extends: &["NaturalsInduction"],
        operators: &[],
    },
    Standard {
        name: "FiniteSetTheorems",
        extends: &["FiniteSets", "Integers", "WellFoundedInduction"],
        operators: &[],
    },
    Standard {
        name: "BagsTheorems",
        extends: &["Bags"],
        operators: &[],
    },
    Standard {
        name: "SequenceTheorems",
        extends: &["Sequences", "Integers"],
        operators: &[],
    },
];

/// Modules of the community that are no text in Qedo: those that work with files, texts, pictures
/// and fractions, and those for proofs.
static COMMUNITY: &[Standard] = &[
    Standard {
        name: "Json",
        extends: &[],
        operators: &[
            ("ToJson", ONE),
            ("ToJsonArray", ONE),
            ("ToJsonObject", ONE),
            ("JsonSerialize", TWO),
            ("JsonDeserialize", ONE),
            ("ndJsonSerialize", TWO),
            ("ndJsonDeserialize", ONE),
        ],
    },
    Standard {
        name: "IOUtils",
        extends: &[],
        operators: &[
            ("IOSerialize", THREE),
            ("IODeserialize", TWO),
            ("Serialize", THREE),
            ("Deserialize", TWO),
            ("IOExec", ONE),
            ("IOEnvExec", TWO),
            ("IOExecTemplate", TWO),
            ("IOEnvExecTemplate", THREE),
            ("IOEnv", VALUE),
            ("atoi", ONE),
            ("zeroPadN", TWO),
        ],
    },
    Standard {
        name: "CSV",
        extends: &[],
        operators: &[
            ("CSVWrite", THREE),
            ("CSVWriteRecord", &[0, 0, 0, 0]),
            ("CSVRead", THREE),
            ("CSVRecords", ONE),
        ],
    },
    Standard {
        name: "SVG",
        extends: &[],
        operators: &[
            ("SVGElem", &[0, 0, 0, 0]),
            ("Line", &[0, 0, 0, 0, 0]),
            ("Circle", &[0, 0, 0, 0]),
            ("Rect", &[0, 0, 0, 0, 0]),
            ("Text", &[0, 0, 0, 0]),
            ("Image", &[0, 0, 0, 0, 0, 0]),
            ("Group", TWO),
            ("Svg", TWO),
            ("SVGDoc", &[0, 0, 0, 0, 0, 0]),
            ("SVGElemToString", ONE),
            ("NodeOfRingNetwork", &[0, 0, 0, 0, 0]),
            ("NodesOfDirectedMultiGraph", THREE),
            ("PointOnLine", THREE),
            ("SVGSerialize", THREE),
        ],
    },
    Standard {
        name: "ShiViz",
        extends: &[],
        operators: &[("Host", VALUE), ("Clock", VALUE)],
    },
    Standard {
        name: "GraphViz",
        extends: &[],
        operators: &[("DotDiGraph", &[0, 1, 1])],
    },
    Standard {
        name: "HTML",
        extends: &[],
        operators: &[
            ("HTMLFill", TWO),
            ("HTMLDocument", THREE),
            ("HTMLClass", TWO),
            ("HTMLAttribute", TWO),
            ("HTMLDefaultStyle", VALUE),
            ("HTMLStyleSheet", ONE),
            ("HTMLScriptFile", ONE),
            ("HTMLScript", ONE),
            ("HTMLLink", TWO),
            ("HTMLHeader", THREE),
            ("HTMLBody", ONE),
            ("HTMLFrame", TWO),
            ("HTMLGridContainer", THREE),
            ("HTMLBox", &[0, 0, 0, 0]),
            ("HTMLCircle", &[0, 0, 0, 0]),
            ("HTMLText", TWO),
            ("HTMLSVG", &[0, 0, 0, 0]),
            ("HTMLSize", TWO),
            ("HTMLNewLine", VALUE),
            ("HTMLFlexCenterAttributes", VALUE),
            ("HTMLJSLineElems", TWO),
            ("HTMLJSLine", &[0, 0, 0, 0]),
            ("HTMLJSLineDash", &[0, 0, 0, 0]),
            ("HTMLJSKeyListener", ONE),
            ("HTMLJSNavigationKey", TWO),
        ],
    },
    Standard {
        name: "CBOR",
        extends: &[],
        operators: &[
            ("ToCBOR", ONE),
            ("FromCBOR", ONE),
            ("CBORSerialize", TWO),
            ("CBORDeserialize", ONE),
        ],
    },
    // Its text says `TRUE`, only the Java code of TLC computes something.
    Standard {
        name: "Statistics",
        extends: &["Naturals"],
        operators: &[("ChiSquare", THREE)],
    },
    Standard {
        name: "DifferentialEquations",
        extends: &[],
        operators: &[("Integrate", &[0, 0, 0, 0])],
    },
    Standard {
        name: "FiniteSetsExtTheorems",
        extends: &["FiniteSetsExt", "FiniteSets", "Integers"],
        operators: &[],
    },
    Standard {
        name: "FoldsTheorems",
        extends: &["Folds", "FiniteSets"],
        operators: &[],
    },
    Standard {
        name: "FunctionTheorems",
        extends: &["Functions", "Integers", "FiniteSets"],
        operators: &[],
    },
    Standard {
        name: "GraphTheorems",
        extends: &["Graphs", "Sequences"],
        operators: &[],
    },
    Standard {
        name: "QuorumTheorems",
        extends: &["Quorum", "Integers", "FiniteSets"],
        operators: &[],
    },
    Standard {
        name: "SequencesExtTheorems",
        extends: &[
            "Sequences",
            "SequencesExt",
            "Functions",
            "Integers",
            "WellFoundedInduction",
        ],
        operators: &[],
    },
];

pub fn find(name: &str) -> Option<&'static Standard> {
    STANDARD.iter().find(|module| module.name == name)
}

/// The same for a module that a model may have a file for. That file is then the one to read.
pub fn community(name: &str) -> Option<&'static Standard> {
    COMMUNITY.iter().find(|module| module.name == name)
}

/// Whether `name` is an operator of one of these modules.
pub fn is_outside(name: &str) -> bool {
    let mut all = COMMUNITY.iter().flat_map(|module| module.operators);
    all.any(|(op, _)| *op == name)
}

/// A standard module that defines `name`.
pub fn home(name: &str) -> Option<&'static str> {
    let defines = |module: &&Standard| module.operators.iter().any(|(op, _)| *op == name);
    let find = |all: &'static [Standard]| all.iter().find(defines).map(|module| module.name);
    // Qedo can do less with those of the last list.
    find(STANDARD)
        .or_else(|| library::home(name))
        .or_else(|| find(COMMUNITY))
}

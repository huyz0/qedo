//! The standard modules. TLC computes their operators with its own code, and so does Qedo.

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
        name: "Bags",
        extends: &[],
        operators: &[
            ("IsABag", ONE),
            ("BagToSet", ONE),
            ("SetToBag", ONE),
            ("BagIn", TWO),
            ("EmptyBag", VALUE),
            ("\\oplus", TWO),
            ("\\ominus", TWO),
            ("BagUnion", ONE),
            ("\\sqsubseteq", TWO),
            ("SubBag", ONE),
            ("BagOfAll", &[1, 0]),
            ("BagCardinality", ONE),
            ("CopiesIn", TWO),
        ],
    },
    Standard {
        name: "TLC",
        extends: &[],
        operators: &[
            ("Print", TWO),
            ("PrintT", ONE),
            ("Assert", TWO),
            ("JavaTime", VALUE),
            ("TLCGet", ONE),
            ("TLCSet", TWO),
            (":>", TWO),
            ("@@", TWO),
            ("Permutations", ONE),
            ("SortSeq", &[0, 2]),
            ("RandomElement", ONE),
            ("Any", VALUE),
            ("ToString", ONE),
            ("TLCEval", ONE),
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

pub fn find(name: &str) -> Option<&'static Standard> {
    STANDARD.iter().find(|module| module.name == name)
}

/// A standard module that defines `name`.
pub fn home(name: &str) -> Option<&'static str> {
    let defines = |module: &&Standard| module.operators.iter().any(|(op, _)| *op == name);
    STANDARD.iter().find(defines).map(|module| module.name)
}

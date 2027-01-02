# Import from TLA+

`qedo import --tla` turns a TLA+ model into a model for Qedo:

```sh
qedo import --tla Jar.tla --out jar.qed
qedo check jar.qed
```

You can also open the files in [Studio](../web/studio/README.md#open-a-tla-model).
You need no Java and no other tool. The new model is ordinary Qedo: you can
read it, change it and check it. The TLA+ files stay as they are.

## Reading an import report

Run `qedo import --tla Jar.tla --json` to receive one version 1 JSON object.
On success, `status` is `imported` and `model` holds the generated text.
With `--out jar.qed`, `output` holds the path and `model` is null.
Read all `effects` even when several apply. The first applicable row gives
the summary `fidelity`.

| Fidelity | Effects |
| --- | --- |
| `sampled` | `random_element` selects a reproducible value |
| `abstracted` | `external_driver`, `one_trace_order`, `ignored_output`, `empty_environment`, `single_worker`, `composition_enabled`, `view`, `automatic_symmetry` or `ignored_alias` |
| `bounded` | `state_constraint` or `action_constraint` restricts exploration |
| `exact` | none of the above were recorded |

These labels describe translation only. Even `exact` leaves the differences
below, including integer limits and choice order. It gives no guarantee
that checking completes or that TLC agrees.

Import failures exit with code 2 and `status` set to `error`. Look for
`input_error` for file handling or `unsupported` for rejected input,
including invalid syntax and missing modules (listed in `missing`).
Each entry in `diagnostics` has a severity and message. Source diagnostics
also give a file, one-based line and column, and optional help.

## What it reads

| Option | What it does |
| --- | --- |
| `Jar.tla` | the module to import. Modules that it uses are read from the same folder |
| `--config small.cfg` | the settings for TLC, the checker of TLA+. Without this option, Qedo reads `Jar.cfg` |
| `--modules DIR` | another folder with modules. You can give the option several times |
| `--out jar.qed` | the file to write. Without this option, Qedo prints the model |

The command ends with exit code 2 if it cannot import the model. Then it says
why, with the place in your file. It never leaves out a rule or a step without
a word.

For PlusCal, run the translator of TLA+ first. Qedo reads the module that it
writes.

## What you get

Here is a small model in TLA+. Two kids take cookies from a jar:

```text title="Jar.tla"
---- MODULE Jar ----
EXTENDS Naturals, FiniteSets
CONSTANT Kids, Size
VARIABLES jar, full

vars == <<jar, full>>

Init == jar = Size /\ full = {}
Take(k) == /\ jar > 0
           /\ k \notin full
           /\ jar' = jar - 1
           /\ full' = full \cup {k}
Next == \E k \in Kids : Take(k)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

NoneLost == jar + Cardinality(full) = Size
AllFed == <>(full = Kids)
====
```

```text title="Jar.cfg"
CONSTANTS
    Kids = {ana, ben}
    Size = 3
SPECIFICATION Spec
INVARIANT NoneLost
PROPERTY AllFed
CHECK_DEADLOCK FALSE
```

This is what Qedo writes:

```qedo
model "Jar"

const Size = 3
type Kids = ana | ben

var jar: int = Size
var full: set of Kids = {}

action Take(k: Kids):
    when jar > 0
    when k not in full
    jar -= 1
    full = full | {k}

fair: Take

expect "NoneLost": always jar + len(full) == Size

expect "AllFed": eventually full == Kids

check:
    int in -2147483648..2147483647
    deadlock off
```

| TLA+ | Qedo |
| --- | --- |
| a variable | a `var`. Qedo finds its type from the first values and the steps |
| a set of model values, `Kids = {ana, ben}` | a type, `type Kids = ana \| ben` |
| each part of `Next` between `\/` | an `action` |
| `\E k \in S :` around a step | a parameter of the action, or `pick` |
| `INVARIANT` | `expect … always` |
| `PROPERTY` with `[]`, `<>` and `~>` | `always`, `eventually` and `leads to` |
| `[][A]_v` | a rule about each step, with `was` for the values before it |
| fairness, `WF` and `SF` | `fair` and `strongly fair` |
| an action without fairness | `(unfair)`: it may wait for ever |
| `ENABLED` | the conditions of the step |
| `CONSTRAINT` and `ACTION_CONSTRAINT` | `explore only where` |
| `VIEW` | `ignore all but` |
| `CHECK_DEADLOCK FALSE` | `deadlock off` |
| functions, sequences, records | maps, lists, records |

Qedo knows the standard modules, and these from the
[community modules](https://github.com/tlaplus/CommunityModules): `Bitwise`, `BagsExt`,
`Combinatorics`, `DyadicRationals`, `FiniteSetsExt`, `Folds`, `Functions`,
`Graphs`, `Quorum`, `Relation`, `SequencesExt`, `UndirectedGraphs` and
`VectorClocks`.
If your folder has its own file for one of these, Qedo reads that. Modules for
files, texts and pictures, such as `IOUtils`, `Json` and `SVG`, can stand after
`EXTENDS`, but most of their operators cannot be imported. The same goes for
modules with theorems. `RealTime` cannot be used.

## Read the result

For the jar, `qedo check jar.qed` says:

```text
Checking "Jar"
  ✓ "NoneLost" holds
  ✓ "AllFed" holds
      relies on fairness: a change by Take (line 15) happens some day if it stays possible
  ✓ no runtime errors
All 3 properties hold in all 4 reachable states.
```

A line with `✓` is a rule that holds, and `✗` is an error. Below an error comes
the run that leads to it, as in the error trace of TLC. [Checking
models](../skills/qedo/references/checking.md) explains the rest.

**The number of states can be smaller than in TLC.** Qedo counts states as one
that differ only in which of several equal names is which, as TLC does with
`SYMMETRY`. To compare the numbers, add `symmetry off` below `check:`.

**A model with a `CONSTRAINT` gives `Incomplete`.** Qedo says this whenever it
did not look at every state. TLC says that no error has been found, which means
the same here.

## Where Qedo and TLC differ

The two checkers agree in most models. They differ in these cases:

| Case | TLC | Qedo |
| --- | --- | --- |
| a variable gets a number with more than 32 bits | stops with an error | does not follow that step, goes on with the others, and says `Incomplete` |
| a rule or condition computes such a number | stops with an error | computes it, up to 63 bits. A rule with a larger number fails, and says that the number is too large |
| a rule fails | stops | goes on and looks for other errors. If your model has no end, such as a counter without a limit, that takes up to 5,000,000 states. Give it a `CONSTRAINT` |
| no state can be the first one | finds 0 states and no error | stops with an error |
| `7 % -2` | stops with an error | gives a result |
| `y' = 7 \div n /\ n > 0`, where `n` is 0 | stops, because it reads from left to right | asks all conditions of a step first, so the step is not possible |
| `(n = 0 \/ 7 \div n = 1)` as a condition of a step | tries both sides, and stops | stops looking at the first side that is true |
| `{1, "a"}` | stops, because it cannot compare them | has values of several types |
| `CHOOSE x \in S : P(x)`, if several values fit | takes the first in its own order | takes the first in its order, which can be another one |
| `E(n)` with `E(v) == ENABLED (n' = 3 /\ v' = 4)`, in an instance where `n` stands for something else | stops with an error, or says that such a step is possible | says that it is not, since `n'` cannot be 3 and 4 |
| `Assert(P, "text")` inside a value | shows the text | stops too, but says `` `first` of an empty list `` |
| `Print`, `PrintT`, `TLCSet`, and operators that write files | print or write | do nothing. They count as `TRUE` |
| `SYMMETRY` | uses it | finds out by itself which names are alike |
| `ALIAS` | changes how an error trace is shown | does not use it |
| a definition that uses itself more than about 200 times inside each other | goes on, if Java has enough memory for it | stops with an error |

If a rule needs one certain value of `CHOOSE`, write a condition that only this
value fits.

## Special cases

- If several modules share a file, Qedo looks for companion modules after
  the root module. A separate file with the requested name takes precedence.
- A definition of the form `A \cdot B` can compose two actions. The first
  must give every variable one value from the old state, by assignment or
  `UNCHANGED`. The second reads those values. Only the final state is visible.
- `RandomElement(S)` uses a reproducible sample of a finite set. The call site
  and its surrounding values affect the sample. Checking the generated model
  covers that sample only. Use explicit choices to check every possibility.
- For `IF "K" \in DOMAIN IOEnv THEN … ELSE …`, Qedo uses the fallback.
  `TLCGet("config").mode` and `.worker` describe a single BFS worker.
  These are import defaults. They do not control the Qedo checker.

### Trace replay and external programs

For a vector-clock replay like `EWD998ChanTrace`, keep the matching
`.ndjson` file beside the root module. In Studio, select it along with
the other local files. Qedo embeds the log in the model, orders the events
by the sum of their clock entries, and uses file order for ties. This gives
one causal order. A counter advances only when the action constraint matches
the next event. The diameter postcondition becomes a `possible` goal for
reaching the end of the log. A failed goal concerns the chosen order.

`SmokeEWD998_SC` is a driver for other TLC runs. For this kind of driver,
Qedo enumerates the inputs and the exit codes tested by the logging
`CASE`, with one representative for `OTHER`. The generated model and
import warning explain the abstraction. It runs no external program and
writes no CSV. A successful check says nothing about the nested TLC runs.

## What Qedo cannot import

- **Text.** Qedo has names, not text. `x = "red"` is fine. Text that is put
  together is not, such as `"a" \o "b"`, `ToString` and `ToJson`. Inside
  `Print`, `PrintT` and `Assert` it is fine.
- **What is about a run of TLC**, including other uses of `TLCGet` and
  `POSTCONDITION`.
- **Sets without end** where all their values are needed. `x \in Nat` is fine
  as a condition. For `\E n \in Nat`, put a smaller set in its place in the
  `.cfg` file: `Nat <- SmallNat`.
- **Hidden variables**, `\EE` and `\AA`. TLC cannot check them either.
- **Fairness of an instance with parameters.** With
  `A == INSTANCE Simple WITH …`, the property `A!Spec` works, also if it has `WF`
  and `SF`. With `A(k) == INSTANCE Simple WITH n <- f[k]`, it works only without
  them. Make an instance without parameters for each value of `k`, such as
  `A1 == INSTANCE Simple WITH n <- f[1]`.
- **`ENABLED` of a variable that an instance has too.** With
  `A == INSTANCE Simple WITH n <- x` and `Can(v) == ENABLED (Next /\ v' = v)` in
  `Simple`, `A!Can(x)` can mean two things. Write the definition that you need
  without a parameter in `Simple`.
- **General action composition**, including nondeterministic intermediate states.
- **Real numbers**, and proofs. Qedo skips proofs in your files.

## Checking the example corpus

The CLI imports all 188 configurations marked `exhaustive search` in the
[TLA+ examples at edebd2a](https://github.com/tlaplus/Examples/tree/edebd2a47f09eb49e8c5a2fe6ea02259bed252f2).
CI parses and compiles every translation, including the special cases above.
The `tla-imports` artifact lists each configuration, its translation effects
and the stage of any failure. This check stops before exploration.
To repeat it with a local checkout at that revision, run

```sh
cargo build -p qedo-checker --bin qedo --example compile
python3 tools/check-tla-imports.py /path/to/Examples --expect 188 --qedo target/debug/qedo \
  --compiler target/debug/examples/compile --report /tmp/tla-imports.json
```

### Comparing verdicts

The separate `tla-verdicts` CI artifact records a row for every configuration.
[The reviewed list](../tools/tla_cases.py) runs 68 configurations with
TLC 1.7.4 and Qedo. Both must pass 55 and reproduce 13 known failures.
Each configuration pins the module, required checks and expected outcome.
This matters when several configurations share a module, or different
models use the same filename such as `MC.cfg`.

For example, DieHard must fail `NotSolved`. For the bad refinement TLC
reports the source range of an action in `abstract.tla`. For the real-time
hour clock TLC reports a temporal violation without naming the property.
That configuration enables only `ErrorTemporal`, which Qedo must identify.
The comparison checks verdicts, not state counts or trace order.

The remaining 120 rows are exclusions. The report gives translation effects
for 18 constrained, 40 abstracted and two sampled configurations.
The other 60 record the following screening results. These are historical
reasons for exclusion, not results of the current CI run.

| Reason | Configurations |
| --- | ---: |
| TLC needs modules outside the pinned jar and sibling files, including TLAPS | 23 |
| Qedo state limit | 15 |
| Qedo or TLC screening timeout | 16 |
| Agreed on a slower retry | 2 |
| No configured property or deadlock check | 2 |
| Qedo powerset limit or screening memory cap | 2 |

Screening tried Qedo for 12 seconds with a 1.3 GB address space and TLC
for 15 seconds on candidates with results to compare. Slower retries of
the single-lane bridge and live flash protocol agreed but took over
25 seconds in TLC. The routine comparison leaves extra time for CI.

A mismatch, tool error, incomplete exploration or timeout fails CI.
Each command gets 45 seconds and Qedo has a 50,000-state limit.
To reproduce after the corpus check, use Java and the TLC jar pinned in CI.

```sh
python3 tools/tla_verdicts.py /path/to/Examples /tmp/tla-imports.json \
  tla2tools.jar target/debug/qedo /tmp/tla-verdicts.json
```

To go the other way, see [Export to TLA+](tla-export.md).

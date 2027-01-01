# Checking Qedo models

## Commands

| Command | Does | Exit |
| --- | --- | --- |
| `qedo check a.qed [b.qed …]` | checks each model, prints results | 0 all hold, 1 a property fails or the model cannot start, 2 a mistake in the model or the command, 3 nothing failed but `max states` or the time limit stopped the check, or a `possible` goal was not found in the part that was explored |
| `qedo check --json a.qed` | the same as Qedo View JSON (one file) | same |
| `qedo patterns [name]` | lists the built-in models for `refines`, or prints one | 0, 2 unknown name |
| `qedo library [name]` | lists the built-in modules for `use`, or prints one | 0, 2 unknown name |
| `qedo induct a.qed` | proves rules for every value of the swept constants (downloads Z3 the first time) | 0 all proved that is covered, 1 an initial state breaks a rule, 2 not proved |
| `qedo induct --suggest a.qed` | the same, and looks for helper rules that a proof needs (up to 10 minutes) | as above, and 1 when a rule fails in a run |
| `qedo induct --try 'expect "name": …' a.qed` | the same, together with a helper rule that is not in the file (`--try` once for each rule) | as above, for the rules of the model only |
| `qedo induct --steps 8 a.qed` | looks for a run of at most 8 steps that breaks a rule, also with large numbers (downloads Z3 the first time) | 1 found one, 3 none, 2 not decided |
| `qedo export --tla a.qed [--out DIR]` | writes the model for TLA+'s checker, TLC | 0, 2 the model has a mistake or a step without a translation |
| `qedo import --tla A.tla [--config A.cfg] [--modules DIR] [--out a.qed]` | writes a TLA+ model as a model for Qedo | 0, 2 a mistake, or something that Qedo cannot import |
| `qedo verify …`, `qedo tests …` | check real code against the model | see conformance.md |

Options of `qedo check`:

| Option | Effect |
| --- | --- |
| `--max-states N`, `--max-depth N` | override `max states` and `max depth` of the `check:` block |
| `--time-limit T` | stop after `90s`, `10m` or `2h`, also in the middle of a state with very many choices, which then counts as not explored; the result is then incomplete. Rules about whole runs are still checked on the part found, so the command can take longer |
| `--simulate`, `--runs N`, `--seed N` | follow random runs instead of visiting every state |
| `--no-symmetry` | the same as `symmetry off` |
| `--skip-orders` | the same as `skip orders on` |
| `--workers N` | threads to use (default: every core); the results do not depend on it |
| `--progress` | progress lines (on by default in a terminal) |
| `--disk DIR` | keep states and steps in a folder instead of memory, for models that do not fit, with a checkpoint at the start, every 10 minutes (or as `--checkpoint-every T` says) and when the time limit stops the search (not on Windows); use a folder of its own for each run |
| `--disk DIR --resume` | continue from that checkpoint; with several sizes, each continues from its own, and those not reached yet start from the beginning. A time limit includes reading the checkpoint, and a state that it cut is done again, so give it time for both |
| `--rules-of OLD.qed` | check the rules that an older version has and the model does not have as they were, instead of the model's own; use it after a change to the rules (`git show main:a.qed > old.qed`, or `git worktree add ../before main` if the model uses other files) to see whether one became weaker |
| `--model PATTERN`, `--exclude-model PATTERN` | choose models by name when a source has several |

## Reading results

```
Checking "Two transfers"
  ✗ "money is conserved" fails after 6 steps:
    0. initial state: alice = 50, bob = 50, Transfer[1].a = 0, …, Transfer[1] is at start, …
    1. Transfer[1] ran step start: Transfer[1].a = 50, Transfer[1] is at read_bob
    …
  ✓ "both transfers can finish" holds; it is reached in 6 steps:
  ✓ no runtime errors
  ✓ no deadlock
15 reachable states, 18 steps, longest shortest path 6.
```

- Each numbered line is one atomic step: who ran what, then only the variables that changed. Message steps read `Server received Request(…), sent Reply(…)`; faults and time read `Server crashes`, `lose a message from net`, `time passes`.
- Counterexamples are shortest, except for liveness, in random runs, with `skip orders on`, and when the check was cut short. A liveness failure ends with `(back to step K; repeats forever)` (a lasso), or `nothing more happens (the run stays here)`. One that a limit or an error in a step cut short ends with `from here, the rule is broken whatever comes next`. Lines below it name what [nothing forces](properties.md#fairness-what-liveness-assumes): `Bake could happen while this repeats, but …`.
- `for each` failures name the instance: `(for t = Teller[1])`.
- `possible` and `scenario` passes print a witness. A `possible` failure says `no reachable state satisfies it` and which part of an `and` is never true, or never together with the ones before it. A `scenario` failure says how far a run gets: ``a run can get to `A then B`, but `C` never follows``. If the search was cut short it is no failure: `not found in the part that was explored`.
- `always possible` failures end with `from here, the condition can never become true again`.
- Runtime errors end with the step that failed and why: `` `m[ana]` would become 4; its type is 0..3 ``.
- `Never happened: …` lists steps that never ran (dead code, or a guard that is never true). Lines below it say why: ``Bake always waits for `jar == 0` (line 10)`` or `is never reached`; only after a complete check without a deadlock, `ignore` or `skip orders on`. Treat it as a hint that the model may not do what you think.
- `Incomplete: …` means a limit cut the search (depth, states, `explore only where`, or an `int` leaving its bound). A pass is then not a proof.
- `Note: …` reports settings that are accepted but not implemented, and properties that hold only because their condition never happens (see properties.md, Vacuity).

## Proofs for every size

For a `conserved` rule in a sweep, an ordinary CLI or Studio exploration first tries induction for every size. A note naming the swept constants identifies a proof. Without that note, report only what was checked at each size. This optional attempt uses an available Z3 without downloading it. If the model needs helper rules, try `qedo induct`.

In Studio and the CLI, `engine induct` runs the same solver as `qedo induct`. It has no depth bound. A skipped or unproved rule makes the check incomplete. With `engine symbolic`, set `max depth N` to search for violations through N steps (default 10). The command line `--max-depth` overrides the model for the whole sweep. A bounded pass exits 3 and never proves a rule for longer runs. A confirmed failure exits 1. A solver error or unsupported model exits 2.

With only `possible` rules, a symbolic request keeps explicit witness search with a note. These modes need Z3. They cannot check scenarios. Use `engine explore` for reachability witnesses, scenarios and explicit search options. Comparisons with older rules use the explicit checker and give a note. With `--json`, read `solver.status` and `solver.results` for solver checks. The `models` array is empty because there is no state graph. The command line `--simulate` overrides the model.

`qedo induct` proves `always`, `never` and `conserved` rules by induction, for any number of copies when `check:` sweeps the count. `NOT PROVED` shows a step from a state that may never occur. Do not report it as a bug: run `qedo check` first. If the rule holds there, add a rule that excludes the state shown, usually one that ties a variable to where the processes are, such as `always (all p in Worker: (p is at critical) == (holder == p))`. `qedo induct --suggest` looks for such rules itself: add the `expect "helper …"` lines that it prints to the model. If it runs out of time or finds none, that says nothing against the rule. To test your own ideas first, pass them as `--try 'expect "name": always …'`, or as `rules` of the MCP tool `prove`: a run that breaks one is shown and the rule left out, and the solver has to prove the others too. Then add those that are `PROVED` to the model. [proofs.md](proofs.md) shows how to find such rules. A rule can also exclude messages, such as `always (all c in Client: Refused not in inbox[c])`. Pools and liveness are not covered. The output ends with `Summary` and `Next steps`: repeat what it says is not sure or not covered when you report the result, and try the commands it names.

## A second opinion from TLC

`qedo export --tla model.qed --out tla` writes `model.tla`, a `model.cfg` with the rules that must hold, and one `model_<rule>.cfg` for each `possible` rule and scenario. A sweep gives one numbered module for each combination. Run TLC with `java -cp tla2tools.jar tlc2.TLC -config model.cfg model.tla`. For a `possible` rule, TLC must report its invariant as violated: that run shows how it happens. `always possible`, `next` and `until` cannot be said in TLA+: such rules are left out, with a line `LEFT OUT` for each. TLC may count more states, because the module remembers the last step for rules that ask about it, and because TLC does not follow `symmetry auto` or `skip orders on`.

## Models in TLA+

`qedo import --tla Bank.tla --out bank.qed` writes a TLA+ model as a model for Qedo, with the settings in `Bank.cfg` next to it (or `--config other.cfg`). Modules are read from the same folder and from those that `--modules DIR` names. Standard modules and most of the community modules need no file. Text that is put together (outside `Print` and `Assert`), `TLCGet`, `RandomElement` and sets without end whose values are all needed cannot be imported: the message says why and where. Without `SYMMETRY`, TLC can count more states than Qedo; compare with `symmetry off`. In the `.cfg` file, `Nat <- SmallNat` puts a smaller set in place of `Nat`.

## Following a simpler model

`refines "bank.qed" where bob means bob + on_the_way` checks that the model starts like the simpler one and that each step is a step of the simpler model or changes nothing there. `qedo check` and `qedo induct` report both as rules. Give a meaning to each variable of the simpler model that has no variable of the same name. Constants can have meanings too. A constant's meaning must not change, and no meaning can use `was`, `last step is` or `enabled`. The simpler model cannot have channels, timers or pools. Its steps can use `for`, `stop` and `enabled`, but no `then` inside a `for`.

For an actor of the simpler model, give a map from the copies: `Client.paid means map c in Client: …`, `Client is at waiting means map c in Client: …`, `Client is done means …`. A variable or step that the detailed actor also has needs no meaning. `Client means Server` names another actor for the copies. Name every step of the simpler process.

This says what the detailed model may do, not that it does anything. `refines "critical.qed" (progress) where …` also checks that each fair action and process of the simpler model happens, that each of its `fair` lines is kept, and its rules with `eventually` and `leads to`.

Built-in simpler models: `patterns/lock`, `read_write_lock`, `semaphore`, `lease` (fencing tokens), `once` (idempotency), `retry`, `saga` and `permission`. `qedo patterns lock` prints one. Prefer them to writing the rules yourself:

```text
refines "patterns/lock" where:
    Owners means Worker
    held means map w in Worker: w is at critical
```

## The `check:` block

```qedo
model "Counter sweep"

const N = 2
var total: int = 0
var log: list of 0..3 max 3 = []

actor Worker count N:
    action Add:
        when len(log) < 3
        total += me.id
        log = append(log, me.id)

done when len(log) == 3
expect "total matches the log": always total == (sum i in range(0, len(log)): log[i])
expect "log can fill": possible len(log) == 3

check:
    N in 1..3                  # check once per value
    int in 0..9                # bound for `int` variables
    max depth 10
    explore only where total < 8
```

| Setting | Meaning | Default |
| --- | --- | --- |
| `N in 1..3`, `Top in {2, 3}` | sweep a `const`: one check per combination, headed `(N = 1, Top = 2)`; values may be copies, as in `K in {A[1], A[2]}`, that are there in every combination (they are read with the values that the other constants are declared with) | the `const` value |
| `int in -8..8` | values an `int` may take; leaving it makes the result incomplete; may be as wide as 64 bits, only reached values cost anything (TLC has 32 bits) | `-8..8` |
| `max depth 40` | stop exploring deeper (incomplete) | none |
| `max states 100000` | stop after this many states (incomplete) | 5,000,000 |
| `explore only where P` | keep states where P is false but do not expand them (TLC `CONSTRAINT`). With `was` or `last step is`, P is about steps: the state after a step for which P is false is checked, but not expanded (TLC `ACTION_CONSTRAINT`). Several lines count together. If P has an error, such as `1 / 0`, the step is an error | off |
| `deadlock off` / `deadlock on` | the automatic deadlock check | on |
| `symmetry auto` / `symmetry off` | check states that differ only in which copy of an actor, or which name of a type or constant set, is which once. For rings, `A[me.id mod N + 1]` inside `A` with `N` copies permits rotations when other uses preserve symmetry. Found automatically: a copy or name that is written by itself (`A[1]`, `light == red`), whose order counts, or that is the key of an actor (`actor A in {ana, ben}`) is told apart. Liveness requires state-only rules, permutations that leave each fair unit fixed (groups that move one are excluded individually), exploration without ignored variables, and no explicit fairness promises or event patterns. A temporal failure triggers a full search for a concrete loop | `auto` |
| `skip orders on` / `skip orders off` | when steps have nothing to do with each other, follow them in one order only (partial-order reduction). Verdicts stay the same, but fewer states are counted and a counterexample may not be the shortest. Helps when copies take several steps on their own variables or pass messages down a line; saves little when every step touches shared state. A note says when it cannot be used: with temporal rules, patterns, `always possible`, rules or limits with `was`, `last step is` or `enabled`, monitors, `ignore`, `max depth`, random runs, or in Studio, which shows the whole graph | `off` |
| `engine symbolic` / `engine induct` | bounded search or proof in Studio and the CLI | off |
| `engine explore` / `engine simulate` | visit every state, or follow `runs N` random runs from `seed N`; `pick … weighted` makes some choices more frequent there | `explore` |
| `ignore x` | leave a variable out of what tells states apart (one that only records); `engine simulate` still tells them apart by it | none |
| `ignore all but (x, y mod 2)` | of all `var`s, also those of actors (`map p in P: p.n`), only this value tells states apart (TLC `VIEW`); messages, timers, positions of processes and monitors still do. Sound only if steps and rules cannot tell apart what it treats as the same; a note names variables that they read if it is not plain to see that all of the value is kept. Not together with `ignore x` | none |
| `memory`, `strategy` | accepted, no effect yet (a note says so) | |

`qedo verify` and `qedo tests` use the first combination of a sweep.

## Keeping the state space small

The checker stores every reachable state. The product of all variable ranges is the worst case, and interleavings of many copies grow fast.

- Use the narrowest range types, `max` on lists, small `count`s (2 or 3 copies find most concurrency bugs).
- Saturate or wrap counters (`min(x + 1, 3)`, `(x + 1) mod 4`) instead of letting them grow; leaving a range is an error.
- Use fewer `then` steps where the code really is atomic; each split multiplies interleavings.
- Variables that only record history (logs, counters for properties) multiply states; bound them, or cut exploration with `explore only where`.
- Over about a million states, shrink the model before raising limits.

## Common model errors

| Message | Fix |
| --- | --- |
| `` `when` must come before any change in a step `` | move guards up, or split the step with `then` (process) |
| `` `k` was set in an earlier step; a `let` or `pick` lasts only until the next `then` `` | store it in an actor `var` |
| `` `then` is only allowed in a process `` | use `actor … process:` or split into several actions |
| `` `x` is not defined `` / `` `Grean` … `` | typo, or an actor variable used outside its actor without `A[i].x` |
| `` `any` needs a type with a small, fixed set of values `` | use a range type, not `int` |
| `` `Data` needs its fields `` / `` `Ping` has no fields `` | `Data(n: 1)`; `Ping` without `()` |
| `a message handler needs from channel` | `on Msg(…) from net:` |
| `this channel has one queue per actor copy; say which` | `inbox[c]`, `inbox[me]` |
| `` `to_client` is a channel; use it with send … on or from `` | a step cannot read a channel, but a rule can; in a step, keep a counter |
| `the messages in net have no order, because the channel is reorder` | `m in net`, `len(net)`, `all m in net: …`, `some`, `count`, `sum`, `{m.n for m in net}` |
| `an actor may have only one process` | merge them, or use actions |
| `these can never be equal` | a typo or the wrong variable: the two sides have different types, such as `light == 3` |
| `this case can never match`, `… never carries this message` | the name in the pattern belongs to another type |
| `` `P` has no step named `x` `` | the label or action belongs to another actor |
| `… is about one state, so it cannot use was or last step is` | use `always` or `never` for conditions on steps |
| `constants, types and sizes cannot use the definition` | write the value out, or make it a `const` |
| `there is no initial state, because some variable has no value to start with` | in every beginning, some `any of` has nothing to choose from |
| `no initial state satisfies the assume conditions` | the `assume`s contradict each other or the initial values |
| `this expression is too long` | a line may chain at most 1000 operators; split it with `def` |
| `unknown check setting` | see the table above |
| `` unknown message … in `defer` `` | give the name of a declared message variant |

## JSON and pictures

`qedo check --json model.qed` prints `{"version", "models": [{"name", "sweep", "globals", "actors", "channels", "properties", "check": {"states", "all_hold", "incomplete", "coverage": [{"name", "line", "lines", "happened", "why"}], "results": [{"name", "verdict", "reason", "relies", "trace"}], "graph"}}]}`; the state graph is included for models with at most 64 states, unless orders of steps were skipped (then `"skipped_orders": true`). `at` in a step of a trace is the number of its state in that graph, which can show it with other names (symmetry) or ignored values. Read it with a script when you need exact values.

In the qedo repo, `web/qedo-render` turns a model into SVG or PNG (model diagram, state, timeline, sequence diagram, state graph):

```sh
cd web && npm ci && npm run build
QEDO=../target/release/qedo node qedo-render/dist/bin.js model.qed --view sequence -o bug.svg
# views: model (default), state --step N, timeline, sequence, graph; --property "name" picks the trace;
# --all --format png --out-dir images/ draws every view
```

A `view:` block in the model chooses colours, bars and groups of states: see [views.md](views.md).

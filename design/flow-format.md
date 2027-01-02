# Flow programs

`qedo prove --lower` checks a method that already exists against a model
action. It reads what the compiler made of the method, not the shape of its
source, so renaming a variable or moving code to a helper does not matter.
This page describes the format between the compilers and the prover. You need
it to add a language.

```text
source ──▶ translator for the language ──▶ flow program ──▶ qedo-flow ──▶ Z3 or cvc5
                                                 model ────────┘
```

A translator is a program that uses the compiler of its language. The prover,
the crate `qedo-flow`, contains nothing about any language.

| Language | Translator | Reads |
| --- | --- | --- |
| Go | [`tools/lower/go`](../tools/lower/go/main.go), built in | SSA from `golang.org/x/tools/go/ssa` |
| Java, Kotlin | [`tools/lower/jvm`](../tools/lower/jvm/Lower.java), built in | JVM bytecode |
| Rust | [`crates/qedo-lower-rust`](../crates/qedo-lower-rust/src/lib.rs), part of `qedo` | MIR from `rustc` |
| TypeScript | [`tools/lower/ts`](../tools/lower/ts/lower.cjs), built in | the typed syntax tree from `typescript` |

## Add a language

Qedo runs the translator like this:

```text
<translator> <source file> <type> <method>
```

It prints one flow program and exits 0, or explains the problem on standard
error and exits with another code. For a file `bank.xyz` Qedo uses, in order:

1. the program named in `QEDO_LOWER_XYZ`
2. `qedo-lower-xyz` on `PATH`
3. the built-in translator

The translators for Go and the JVM are compiled on first use, which needs Go
1.25 or JDK 17, or a later one. The one for TypeScript needs Node.js. The result is kept in `QEDO_CACHE`, or `qedo` in the user's cache directory. After an upgrade of Go, or for a `go.mod` that asks for another version, the one for Go is compiled again.

Use `qedo prove --flow program.json` to try a program without a translator.
Add a directory with cases to `tools/lower/cases` and run them all:

```sh
python3 tools/lower/check.py target/debug/qedo xyz
```

The prover does not need changes. `@bind` finds methods by their name in the
source, which needs a parser for the language in `conform/attach.rs`.

## Java and Kotlin

The translator looks for class files in `QEDO_JVM_CLASSPATH`, or else in the
build directories of Gradle and Maven above the source. Build a Kotlin project
first. It refuses class files that are older than the source,
unless you set the variable. The proof then lists that as an assumption. A Java source is
compiled on the spot, and needs `QEDO_JVM_CLASSPATH` only if it uses libraries.
Then the variable must name the directory with the project's own compiled
classes, such as `build/classes/java/main`, and the project must be built again
after each change. Jar files in it are not read. A method that calls a library
is supported only if the variable also names a directory with the class files of
that library.

Final fields that hold a `ReentrantLock` or a plain `Object` count as locks of
the object. A call through an interface is followed if one class in the project
implements it. Annotations do not have to be kept in the class files.

## Rust

The translator runs `cargo rustc`, or `rustc` for a file without a package, and
reads the MIR it prints. The format of MIR can change with each compiler. The
tests use the current stable one. An unknown form is unsupported, and never
guessed.

The method must take `&self` or `&mut self`. Rust guarantees that nothing else
uses the object during a call with `&mut self`, so the report says that such
calls cannot interleave.

| In the source | In the model |
| --- | --- |
| `n: i32`, `Cell<i32>`, `AtomicI32` or `Arc<Mutex<i32>>` | `@field("n")` |
| `state: Mutex<State>` with a field `n` | `@field("state.n")` |
| an enum `stage` | `@field("stage")`, the number of the variant, from 0 |
| `Result` and `Option` as results | `Ok` and `Some` accept the call |

The translation covers builds with and without overflow checks. `debug_assert!`
is left out, as in a release build. `usize` has 64 bits.

A function of another crate is assumed to change only what it gets as `&mut`,
and not to panic. The report names each one. Rust guarantees the first part,
except for `unsafe` code. A function that gets a lock, a cell, a function
pointer, or a closure that changes something is unsupported. So are `async`
methods, trait objects of the crate, generic functions that get a number, and
a crate with its own type named like `Mutex` or `Option`.

## TypeScript

The translator uses the package `typescript` that the project has installed, or
the one next to the file named in `QEDO_TYPESCRIPT`. It needs version 5, 6,
or 7.1 or newer, and the compiler option `strictNullChecks`. Version 7 needs
Node.js 20.16, 22.3 or newer. A file with a type error is refused.

JavaScript runs a method without `await` to its end, so calls of it cannot
interleave. Other code could run at an `await`, so a method that reaches one is
unsupported.

| In the source | In the model |
| --- | --- |
| `n: number` or `#n: number` | `@field("n")` |
| a result `boolean` or `Promise<boolean>` | `true` accepts the call |
| a result object with a boolean `ok` or `success` | `true` there accepts the call |

A number is a whole number within 2<sup>53</sup>. A result beyond that is an
error, because JavaScript would round it.

TypeScript does not check types at run time, so some facts are assumptions.
The report lists each one that the proof uses: a number from outside is whole,
an object of a class was made by that class, and a library function changes
only what it gets.

A method that other classes override, a stored function, a decorated method, a
generator and an object given to other code while the model describes it are
unsupported.

## A program

```json
{
  "qedo_flow": 1,
  "entry": "Account.Take",
  "fields": ["n"],
  "functions": {
    "Account.Take": {
      "name": "Take", "file": "account.go", "line": 7, "result": "bool",
      "params": [{"name": "a", "type": "ref"}],
      "blocks": [
        [{"op": "get", "to": "n", "of": "a", "field": "n", "type": "i32", "line": 8},
         {"op": "lt", "to": "low", "args": ["n", {"int": 10}], "line": 8},
         {"op": "branch", "if": "low", "then": 1, "else": 2, "line": 8}],
        [{"op": "return", "value": false, "line": 9}],
        [{"op": "sub", "to": "m", "type": "i32", "args": ["n", {"int": 10}], "line": 11},
         {"op": "put", "of": "a", "field": "n", "type": "i32", "value": "m", "line": 11},
         {"op": "return", "value": true, "line": 12}]
      ]
    }
  }
}
```

`functions` holds the entry method and every function it calls. The names of
the keys are free. The first parameter of the entry method is the object the
model describes. `fields` lists the fields of that object, so that a model
cannot name one that does not exist. A name such as `state.n` allows that part
of a struct, and `state` allows every part. Other parameters match the parameters of the action by name.

`result` says how the method reports whether it accepted the call:

| Result | Meaning |
| --- | --- |
| `bool` | `true` accepts and `false` refuses |
| `error` | null accepts and an object refuses |
| `int` | integer result checked when the model defines a result contract |
| `other` | the result is not compared with the model |

A function may have `atomic`, a sentence that says why calls of the method
cannot interleave. Leave it out if locks are the only reason, since the prover
follows those.

Each block is a list of operations. The last one, and no other, is `jump`,
`branch`, `return`, `fail`, `unsupported` or `unreachable`. Execution starts at block 0.
Registers can change and belong to one call. An operation without `line` uses
the line of its function.

An operand is a register name, `true`, `false`, `{"null": true}` or
`{"int": 5}`. Write the number as a string if it needs more than 63 bits.

A type is `i8`, `i16`, `i32`, `i64`, `u8`, `u16`, `u32`, `u64`, `bool`, `ref`
or `num`. A `num` is a JavaScript number. It does not wrap, and the proof
fails if a result could be larger than 2<sup>53</sup> - 1.

## Operations

These store a result in the register `to`.

| Operation | Fields | Result |
| --- | --- | --- |
| `let` | `value` | the value |
| `add` `sub` `mul` | `type` `args` | the result, wrapped to the type |
| `add-overflows` `sub-overflows` `mul-overflows` | `type` `args` | whether the exact result leaves the type |
| `cast` | `type` `value` | the low bits of the value as another whole-number type |
| `eq` `ne` `lt` `le` `gt` `ge` | `args` | a truth value |
| `compare` | `args` | -1, 0 or 1 |
| `not` | `value` | the opposite |
| `and` `or` | `args` | both or either, without skipping one |
| `get` | `of` `field` `type` | a field of an object |
| `at` | `of` `field` | the address of a struct stored in an object |
| `new` | | a new object with zero in every field |
| `object` | | some object that is not null |
| `unknown` | `type` | any value of the type |
| `unique` | `value` | the same address, or a new object with unknown contents if the address is unknown. Only for references that nothing else overlaps. |
| `escape` | `value` | the same value, after code outside the program got it. From then on that code can change the object and all it refers to, so their fields are unknown. The object the model describes cannot escape. |
| `either` | | true in some builds of the program and false in others. The proof covers both. |

These do not need `to`. Only `call` can have it.

| Operation | Fields | Effect |
| --- | --- | --- |
| `call` | `function` `args` | runs another function |
| `put` | `of` `field` `type` `value` | writes a field |
| `copy` | `from` `of` | replaces the struct at the address `of` by the one at `from` |
| `lock` `unlock` | `of` | takes or releases the lock of an object |
| `assume` | `why` | prints an assumption with the proof |
| `jump` | `to-block` | continues in another block |
| `branch` | `if` `then` `else` | continues in one of two blocks |
| `return` | `value`, optional | ends the call |
| `fail` | `why` | panics or throws. Without `why`, the caught failure continues. |
| `unsupported` | `why` | stops the proof if this can be reached |
| `unreachable` | | leaves out a path the compiler proved impossible |
| `mark` | | makes a report name this line for the next result of the method |

An operation can name a block in `catch`. That block runs next if the
operation fails, or if a function it calls fails without a handler of its own.
Reading or writing a field of null also fails.

The field `*` is the value an address points to. After `at self n`, reading
`*` of the result reads the field `n`.

A translator must not guess. Use `unknown` for a value it cannot express and
`unsupported` for an effect it cannot express. Use `assume` for each fact it
relies on, such as a logging function that changes nothing.

## What a proof shows

The prover follows every path from any state that satisfies the ranges and
invariants of the model. It checks that

- the initial state is valid and the action keeps the ranges and invariants
- the method accepts a call exactly when the action is enabled
- a refused call changes no variable of the model
- an accepted call changes the variables as the action does
- a call the model allows does not fail

Guards, assignments and rules can use `in` and `not in` with ranges or
set literals. For example, `when n in {0, limit}` allows either endpoint.
The tested value and all elements must be whole numbers or all must be
truth values. Membership in `{}` is always false.

Combine literal sets and ranges with union (`|`) and intersection (`&`).
Use parentheses around a range, as in `{n} & (1..3)`. Compare sets with
`subset of`. The prover can count a single range or a combination of
literal sets with up to 64 entries in total. For example,
`len({x} | {y})` is 1 when the two values agree and 2 otherwise.
Counting a combination that includes a range is unsupported.

Use `all` or `some` over an inclusive integer range or a set literal.
For example, `some i, j in {0, n} where i < j: j - i > 1` considers each
ordered pair. Bounds can depend on the current state. On an empty domain,
`all` is true and `some` is false. The solver handles the quantifier directly
and may return an inconclusive result.

Map expressions and action-local maps can have up to 32 distinct literal
integer or Boolean keys and scalar values. A literal such as `{1: n, 2: 7}`
can omit keys. A repeated key keeps its last value. Build a total map with
`map i in 1..3: n + i` over the same literal domains as a loop.
Use `without(m, 2)` to remove a literal key. The original map stays unchanged.

Use `keys(m)`, `len(m)` and `k in m` to inspect a map. A direct lookup
needs a known present key. For a variable key use
`m[k] if k in m else 0` or `m[k] if k in keys(m) else 0` with an
action-local map. The prover rejects an unguarded lookup that could
miss. A total state map with a literal integer range of 1 to 32 keys
and scalar values can bind to a nested record. For example, binding
`m: map 1..2 to int` to `data` checks `data.k1` and `data.k2` independently.
Entry writes update just that field. An initially empty
`partial map 1..2 to int` also uses Boolean fields `data.p1` and `data.p2`.
Writing `m[1] = x` sets `data.k1` and marks `data.p1` true. Removing with
`m = without(m, 1)` clears the flag and preserves the backing value.
Partial reads require a membership guard. Native partial dictionary layouts
remain unsupported. A direct assignment such as `out = m[i]` for a total
map, an entry write or a removal can use a symbolic integer key. The
solver checks its range on each enabled path. Use a membership guard
for a symbolic read inside a larger expression.

Bind a state set such as `seen: set of 1..2 = {1}` to a record with
Boolean fields `s1` and `s2`. Use a literal integer range of 1 to 32
elements and a literal initial set. The proof checks membership and
cardinality. Assign `seen = with(seen, 2)` or `seen = without(seen, 1)`
to change an element. Symbolic elements need the same range proof. Other membership flags must stay unchanged.

A model action can loop over a literal integer range or a set of literal
integers or truth values. Each value runs once, in ascending order. For
example, `for i in {2, 1, 2}:` runs with 1 and then 2. The proof expands
at most 32 iterations in total across loops, nested bodies and branches.
For a state set or `keys(m)` of a state map, the proof takes membership
at loop entry. Changing membership in the body affects later loops.
Every possible element counts toward the budget, including absent keys.
It rejects larger expansions, other variable domains and tuples. A state term
larger than 64 KiB at the end of an iteration also stops the proof.

An unweighted `pick` can draw from a range, a literal set or a combination
of them. A call is enabled if some sequence of choices satisfies all the
guards. Every enabled choice must preserve the model rules. A method may
implement any one of the allowed results, but the same choices must explain
every field. For example, after `pick x from {0, 1}` and assignments of `x`
to both fields, a result of 0 and 1 is a counterexample. The report shows
the actual fields and omits the expected fields for actions with choices.

For single-state conditions, `always P` and `never P` require `P` and `not P`
respectively in the initial state and on both sides of a step.
Inside an action or an `always` or `never` condition, `was e` evaluates
`e` in the state before any assignments in that action. At the initial
state, `was e` equals `e`. The prover checks rules such as
`always balance >= was balance` on the initial state and each enabled
transition. It never assumes a transition rule about the starting state.

For `conserved balance + spent`, the prover compares the total before and
after each enabled action. The total can change between assignments inside
the action. Only the two endpoints matter. Conserved expressions can be
whole numbers or truth values.

A constant that the `check` block sweeps stands for every whole number the
`assume` lines allow. `N in 1..3` bounds the model checker, not the proof.

It does not show

- that other methods keep the invariants. Prove or test each one that writes the fields.
- that the constructor produces the initial state unless checked separately with `--init`
- that concurrent calls behave as single steps, unless the report says that
  every access holds one lock
- temporal properties such as `eventually`. The report lists unsupported rules.
  Check reachability (`possible`) separately with `qedo check`.

The prover rejects what it cannot follow, and never counts it as proved.
Loops run up to 32 times. Collections are opaque. Writing a field of the
model through a reference of unknown origin is unsupported, because it might
be the same object.


## Reading a counterexample

An `initial-domain` failure shows the initial values as `initial_*`.
For an `invariant` failure, compare `pre_*` and `post_*` to see what
the action changed. A `violated rule` line gives the name from `expect`.
A range failure can also identify an assignment that went out of range
before the end of the action, even if the final value is valid.

The solver assigns `pick_0`, `pick_1` and so on in expansion order.
For example, if a choice of 10 reduces a balance from 30 to 20,
look for `(pick_0 10)`, `(pre_balance 30)` and `(post_balance 20)`.
Only choices in branches taken by that step matter. A choice in another
branch can have an arbitrary value. The `failed_*` flags identify which
checks failed in this particular example.

## Checking initialization

For Go, run `qedo prove acc.qed --lower --action take --init` to check
`NewAcc()`. The bound action selects the receiver type. The translator
requires a single basic block returning one fresh pointer, with integer
and Boolean fields and constant field assignments. It writes Go zero
values before explicit assignments. A nil return, multiple allocations,
branches or an unsupported effect stop the proof. The proof covers that
factory alone. Other ways to create the receiver need separate checks.

Run `qedo prove acc.qed --flow init.json --action take --init` with a flow
program for the constructor body. The entry initializes its receiver.
The action selects the receiver binding. Its transition is ignored for this check.
Include any language-provided default writes in the supplied flow.
The proof starts with arbitrary field values of the implementation types.
It checks the model initial conditions, requires the initializer to succeed
and compares every mapped field with its model initial value on every path.
A missing write can fail even if an ordinary action could assume that field
already satisfied an invariant. Transition rules such as conservation do
not relate uninitialized storage to the constructed object.

This covers the supplied receiver initializer. It does not establish that
all allocation sites call it or that a factory returns this receiver.

## Checking all bound methods

Run `qedo prove acc.qed --lower --action @all` with native annotations
for a single receiver in one source file. Each bound action uses the same
model, state bindings and invariants. Alternatively use `--flow flows`
with one file per action, for example `flows/take.json`. Each supplied
entry name must match its bound method. The caller is responsible for
supplying faithful compiler output.

A counterexample in any method gives exit code 1. Otherwise an unsupported
or inconclusive check gives 2. Only a successful proof for every bound
action gives 0. This does not cover ignored actions, unbound code,
initialization or interleaving calls.

### Reading the object report

The report links each receiver method to its model action. It counts
proved actions, counterexamples and inconclusive checks separately.
Read the assumptions and solver witnesses above the summary for the
conditions and field values that led to each result.

The inventory lists ignored names and analyzes unbound methods declared
in the receiver file. With `--lower`, Qedo translates each such method.
With `--flow flows`, supply `flows/unbound-Other.json` for a method named
`Other`. A missing file or mismatched entry leaves its effects unknown.

The executor follows supported helper calls and whole-object copies.
It lists mapped field paths written on any explored branch, even when
the guard may be impossible. It reports read-only access only when
there are no mapped writes, unsupported paths or outstanding execution
assumptions. An unknown effect may hide a writer. The inventory cannot
rule out writes through aliases, other files or external code. Check receiver initialization separately
with `--init`. A successful group proof covers calls one at a time.

## Go collection fields

Bind a total model map such as `map 0..1 to int` to an `[2]int32`
field or a `map[int32]int32` field. The Go translator uses the same
`k0` and `k1` slots for both. It supports constant indexes from 0 to 31
and arrays of at most 32 entries. The model observes only its declared
keys. Missing Go keys read as zero. A stored zero and a missing key
therefore represent the same value. This projection does not track key
presence, iteration or length.

The map must be non-nil, exclusively owned and never replaced during
the call. The proof lists this assumption. Use direct field access.
Dynamic array indexing, slicing an array and dynamic map writes are
unsupported. See the [Go example](../tools/lower/cases/go/slots.go).

## Integer result contracts

For a top-level action `take`, define `def result_take = n` to require
the method to return the final value of `n`. Use a parameterless integer
definition over the state. The Go translator emits `int` for a single
integer return. A supplied flow program can use the same convention.

With a contract, a normal return must correspond to an enabled action.
The prover checks the returned integer against the observed final state
and verifies that the same state is a legal model outcome. This keeps
choices consistent between fields and results. A mismatch shows
`expected_result` and `actual_result`. Without a contract the report
records that it did not check the integer result. Boolean and error
returns retain their acceptance semantics.

## Strict coverage

Run `qedo prove acc.qed --lower --action @all --strict` to check a Go
factory and all bound actions for one receiver. With `--flow flows`,
include `flows/@init.json` with entry name `Init`. Supply a flow for
each unbound method so the inventory can establish read-only access.

Strict mode requires a checked Boolean, error or modeled integer result
for each bound method. Ignored actions, skipped proof rules, outstanding
proof assumptions, missing initialization, unbound writers and unknown
effects prevent success. A counterexample gives exit code 1. Incomplete
coverage gives 2. An individual proved method does not establish complete
coverage. Check the command exit code.

The scope remains sequential calls and methods declared in the receiver
file. External writers, concurrent calls and model-only reachability
goals such as `possible` need separate checks.

## Object verification

```sh
qedo prove meter.qed --lower --object --strict --json
```

Use `--object` in place of `--action`. It checks initialization and every
bound method, then inventories other declared methods of the receiver.
Use Go lowering or supply a flow directory as in strict coverage.
Even without `--strict`, missing initialization, ignored bindings,
unbound writers or unknown effects make the object proof incomplete.
Add `--strict` to also require checked method results and reject outstanding
proof assumptions. The scope is sequential calls in the receiver file.

Without `--json`, the command prints individual results and a final object
verdict. With it, standard output is one JSON object. Read `status` first.
It is `proved` (exit 0), `counterexample` (1) or `inconclusive` (2).
The `initialization` and `methods` entries include status, assumptions
and any diagnostic or counterexample. The counterexample includes the
query label, solver witness and source site when available.
The `unbound` list records read-only methods, potential writers with
field paths and unknown effects with reasons. Check `ignored` and
`coverage_gap` alongside the method results. Invalid arguments print usage.

## Shared accesses

The flow library function `concurrency::accesses` records mapped receiver
fields read or written on explored paths. It resolves field addresses,
helper calls and struct copies to receiver paths. A pair conflicts on
a field if both access it and at least one writes it. Compare a method
with itself to include overlapping calls of the same method.

An infeasible branch can add a potential conflict. Unsupported effects,
unresolved assumptions and missing terminal paths prevent an independence
claim. This inventory covers only mapped fields of the same receiver.

### Locksets

`Accesses::protection` intersects the receiver locks held at every
access to a conflicting field in both calls. It includes nested locks,
cached reads and struct copies. An empty intersection means protection
could not be established. A common lock protects individual accesses.
Releasing it between a read and a write can still allow interference.

### Cross-method interference

`a.interference_from(b)` lists fields read or written by A that B could
overwrite. A receiver lock must span A's first through last mapped access
on every accessing path and protect every access to that field in B to
exclude that interference. Releasing the lock and acquiring it again
leaves a gap. The direction matters. A reported field is a potential
hazard, not a feasible counterexample.

### Structural atomicity

`Accesses::atomic_with` distinguishes independent calls from calls
serialized by one common receiver lock. For a serialized pair, the first
mapped access on each accessing path is a candidate linearization point.
A path with no mapped effects needs no such site. Returning with a lock
held or splitting conflicting accesses across sections prevents this
certificate. The analysis assumes that receiver locks are exclusive and
that the mapped fields capture the shared state. It checks neither
progress nor the action contract, which requires a separate proof.

### Two-call schedules

`exec::schedules::explore` enumerates two overlapping calls on one
receiver under sequential consistency. Every mapped scalar load, store,
lock, unlock and return is a scheduling point. Local calculations run
until the next point. Each call has separate symbolic arguments and
registers. Locks exclude the other call until released.

Both entries must have one block, scalar inputs and at most 32
instructions each. Calls to helpers, exceptions, unknown effects and
accesses outside the field bindings are unsupported. The search rejects
blocked pairs, locks held at return, terms over 64 KiB and searches
exceeding 2,048 explored states. No partial result counts as a proof.

### Two-call linearizability

`linear::pair` builds the sequential proof obligations for both methods
and requires a nonempty common starting domain. Both legal serial
executions use the same symbolic receiver and arguments as the concurrent
execution. Each schedule must match one of them on all final mapped
fields and both results together. Two overlapping calls may appear in
either order. Non-overlapping calls follow their real-time order through
the individual sequential proofs.

This check requires deterministic actions, Boolean acceptance or modeled
integer returns, and the two-call schedule bounds above. It limits the
combined schedule query to approximately 2 MB. A failing schedule names
the call index (0 or 1), file and line of each scheduling point. The
result does not extend to three calls, weak memory or progress.

Run `qedo prove acc.qed --object --concurrent --flow flows --strict --json`
or replace `--flow flows` with `--lower`. Omit `--json` for text output.
Initialization remains sequential. The checker tests each unordered pair
of bound actions, including each action paired with itself. Unbound readers
are inventoried but excluded from the histories.

Each JSON `pairs` row includes a status and, when available, an `analysis`
with calls, reads, writes, common locks by conflicting field, possible
interference into each call, structural atomicity and schedule count.
An empty lock set indicates no proven common protection. The schedule
proof runs independently of that evidence. Success makes no general
race-freedom guarantee. A `counterexample.schedule` lists events in order
as `call@file:line`, indexed into `analysis.calls`. The witness includes
the initial state and arguments. Exit 1 indicates a counterexample,
2 an incomplete check and 0 a proof within these bounds.

### Three overlapping calls

Add `--triples` to `--object --concurrent` to check all unordered triples
with repetition as well as all pairs. Each triple has three independent
argument sets and compares final fields and caller results with all six
serial orders. All three invocations precede every return. This excludes
partially overlapping histories with real-time ordering constraints.
Triple searches allow 8,192 states and use the same query size limit as
pairs. JSON `triples` rows index events by call 0, 1 or 2. Exceeding a
bound yields an inconclusive row.

### Buffered stores

Use `--object --concurrent --store-buffer` for two overlapping calls
with a private FIFO store buffer per call. Each store enters its queue.
A read sees the latest pending local write to that field, or the latest
globally visible value. A nondeterministic flush publishes the oldest
pending store, shown as `call@flush(file):line`. Lock, unlock and return
require an empty local buffer. The checker compares completed histories
with both legal serial orders and explores up to 8,192 states per pair.

This is a flow-level weak-memory model with atomic scalar accesses and
full fences at the specified boundaries. It excludes compiler reordering,
language-specific data race semantics and architectures with weaker
ordering. It cannot be combined with `--triples`.

### Bounded progress

Run `qedo prove acc.qed --object --concurrent --progress-steps 12 --flow flows --json`
to require both calls in each pair to return within 12 total scheduling
steps in addition to checking linearizability. Choose a positive step
bound. Each successful read, write, lock, unlock or return costs one
step. Local calculations run to the next scheduling point. The scheduler
must advance an enabled call whenever possible. Waiting attempts and
idle time do not count. Locks are reentrant within a call.

This mode uses two fully overlapping straight-line calls under sequential
consistency. It excludes buffered stores and triples. The search checks
all enabled orderings up to the usual 2,048-state limit. Control flow and
receiver lock identities are fixed in this fragment, so a blocked prefix
or overlong execution applies to every valid input. Sequential proofs
and a nonempty joint input domain remain prerequisites.

The report records `progress_steps`. A `deadlock` counterexample gives
the executed prefix and each blocked lock request. A `progress-bound`
counterexample gives a completed schedule exceeding the bound. Either
fails the proof. A budget overrun remains inconclusive. This guarantee
excludes idle schedulers, wall-clock deadlines, loops and starvation
under an unbounded stream of new invocations.

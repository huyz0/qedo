# Proofs for every size

`qedo check` visits every state of a model of one size, such as three
workers. `qedo induct` proves rules for every size at once:

```sh
qedo induct lock.qed
```

It uses [Z3](https://github.com/Z3Prover/z3) and
[downloads it](https://huyz0.github.io/qedo/docs/command-line/#install) for
the first proof. A constant that the
`check:` block sweeps stands for any whole number that the `assume` lines
allow. A constant without a sweep keeps its value. Without an `assume`, that
includes 0, where a constant such as `1..N` has no members and often no step is
possible. Add `assume N >= 1` to leave it out.

```qedo
model "Lock"

const N = 3
var holder: Worker or none = none

actor Worker count N:
    process:
        loop:
            when holder == none
            holder = me
            then critical
            holder = none

check:
    N in 1..3

expect "one at a time": for each p, q in Worker where p != q:
    never (p is at critical and q is at critical)
```

## How it works

A proof by induction has two parts. The rules hold in every initial state, and
a step from any state that follows the rules leads to a state that follows
them. Then no run can break them, however long it is.

The model above has a correct lock, but the command does not prove it:

```text
lock.qed, for every N
NOT PROVED one at a time
    with N = 2
    before: holder = none, Worker[1] is at critical, Worker[2] is at start
    step:   Worker[2].start
    after:  holder = Worker[2], Worker[2] is at critical
```

The output ends with a [summary](#the-summary) that says how sure the result is
and what to try next.

A worker in the critical step without the lock never occurs, but no rule says
so. Add that rule, and the command proves both for any number of workers:

```qedo
expect "the holder works": always (all p in Worker: (p is at critical) == (holder == p))
```

```text
lock.qed, for every N
PROVED one at a time
PROVED the holder works
PROVED no step fails
PROVED a step is always possible
```

The rules support each other, so their order does not matter. A rule that
fails is left out, and the others are checked again without it.

If there is no answer for the steps of a rule about single states, the command
also asks whether the proved rules imply it in every such state, without a step.
If they do, it is proved too, since they are true in every state that a run can
reach. This helps with a rule such as "a parked car means that the counter is
above 0", next to one that says that the counter is the number of parked cars.
This question has at most two seconds each time it is asked. A rule without a
proof that the new one could not help before then gets another try, with all of
its time (`--timeout-ms`).

### Counts of tuples and records

The solver does not know the count of a set of any size, only facts about it.
Some rules need more of them: with one vote from each voter, there are at most
as many votes as voters, and with as many votes as voters, each voter has voted.
So if a question about a count of tuples or records has no proof, it is asked
again with a fact for each part of a member that has a range or at most eight
values: if no two members have the same value there, there are as many members as
values that some member has. An optional value such as `Voter or none` counts
only if it has at most eight values, not for any number of voters.

The solver can take much longer with these facts. So they come last, for at most
two seconds for each question, and a question has at most eight of them. If some
rule compares two members by one of their parts, the facts are only about such
parts. Otherwise they are only about the counts in the step and in the rule
itself.

The model needs a rule that says that no two members have the same value, such
as `always (all v, w in votes where v != w: v.by != w.by)`.

### Messages

A state that never occurs can also have messages that nobody sends. Rules can
look into a channel, so they can exclude such a state:

```qedo
model "Requests"

const N = 3
type Msg = Ask(from: Client) | Done
channel net: Msg max N
channel back per Client: Msg max 1

actor Client count N:
    var served: bool = false
    process:
        send Ask(from: me) on net
        then wait
        receive Done from back[me]
        served = true

actor Server:
    on Ask(from: c) from net:
        send Done on back[c]

check:
    N in 1..3
    deadlock off

expect "nobody is served too early": for each c in Client:
    never (c.served and c is at start)
expect "clients only ask": always (all m in net: m != Done)
expect "the server only answers": always (all c in Client: all m in back[c]: m == Done)
```

Here `net` is the list of messages that wait, the next one first. A channel
with one queue for each copy needs the copy, as in `back[c]`.

## Results

| Line | Meaning |
|---|---|
| `PROVED` | True in every state that any run can reach, for every size. |
| `BROKEN` | False in the initial state that is shown, or has an error there. With `--suggest` or `--try` it can also be false in a state that a run gets to, and the line says so. The checker confirms each of these, also where a value is `(not shown)`. That takes long if the checker needs long for one state, for example for an `assume` about many copies. It looks at that state only, so `qedo check` can still stop before it, at an error in `assume` for another state or at too many initial states. |
| `NOT PROVED` | A step from the state that is shown breaks the rule. That state follows the proved rules but may never occur. Use `qedo check` to look for a run that breaks the rule, or add a rule that excludes the state. [`--suggest`](#helper-rules) looks for one. |
| `UNKNOWN` | No answer in time, or a possible failure without an example at a small size. The line says which. When Z3 finds no answer in a search for an example, it gets up to one more second with other settings. Try `--timeout-ms` or `--max-size`. The line can also say that the checker does not confirm the example. Either the checker refuses that size or stops at an error in an initial value there, such as a number outside of `int`, or values that are not shown leave too many states to try or are too large to list. Then run `qedo check`, at a smaller size if needed. |
| `not covered` | The proof leaves the rule out, with the reason. |

### The summary

The last lines say what was checked, how sure the result is, and which command
to try next:

```text
Summary
  The question for every N: is each rule true at the start, and still true after any step?
  Proved: `no step fails`, for runs of any length.
  Not sure: 1 rule and `a step is always possible`. There is no proof, but also no run that the checker confirms.
Next steps
  - `qedo check lock.qed` tries the model for N in 1..3 and shows a run that goes wrong, if it finds one. It has not seen every state if it says `Incomplete`. For more sizes, make the range under `check:` larger.
  - The state that is shown under `NOT PROVED` may never occur in a run. If so, add a rule that excludes it, and run this command again.
  - `qedo induct --suggest lock.qed` looks for rules that a proof may need.
  - If only a size that does not matter has the problem, such as 0, exclude that size with an `assume` right after the constants.
```

`Not sure` counts `NOT PROVED` and `UNKNOWN`. Neither says that a rule is wrong.
When there is no proof for every size, a check of a range of sizes is often
enough. The rules of the model are counted, and the two results that come
without a rule are named.

### Other lines

Two results come without a rule. `no step fails` covers values outside their
type, failed assertions, division by zero, missing keys and similar errors.
Rules are proved for runs without such an error, so look at this line too.
`a step is always possible` is the deadlock check. `deadlock off` turns it off.

Examples come from sizes of 0 to 3 and from the eight smallest others up to 12
that `check:` names and `assume` allows, among the hundred smallest. A rule that
runs into the time limit at one of these eight is not tried at the next, and the
rest are left out once choosing them and writing the questions have taken that
long together. The solver is never asked for an example or a start with a
question of more than 16 MB, because it has no time limit while it reads. With `--max-size`,
examples come from sizes up to that number only. The exit code is 0 when every
covered rule is proved, 1 when an initial state breaks a rule, and 2 otherwise.

## Helper rules

A true rule can still be `NOT PROVED`, because the proof lacks a rule that
excludes states which never occur. `--suggest` looks for such helper rules:

```sh
qedo induct --suggest lock.qed
```

It first asks for the usual proof, with less time for each question and at most
half of all the time. If a rule about single states has none, it visits states
that occur, changes them at random, and builds rules that exclude those from
which a step breaks something. The solver then has to prove these rules too,
together with those of the model. Its examples lead to more rules. If the first
proof had no answer for a rule and something is still not proved, the usual
proof is asked for once more, with the time that is left. At the end the
command prints each helper rule that is proved as a line for the model:

```text
Helper rules, each of them proved:
expect "helper 1": always (all a in Worker: not (holder == none and a is at critical))
```

Add these lines to the model. Then `qedo induct` proves the rules without a new
search, and you see what your design depends on. If a rule still has no proof,
run `--suggest` again: it goes on from the rules that it found before.

The proofs are as good as any other: they come from the solver, for every value
of the constants that `check:` sweeps. The search itself is a guess, so it can
miss:

- It stops after 10 minutes. `--time-limit 30m` changes that. If the time is up,
  the summary says so. That says nothing against a rule.
- It knows the kinds of conditions that the model itself uses, and others that
  follow from the types. If a proof needs something else, such as a sum, it finds
  nothing.
- It looks for help for rules about single states. It does not look for help
  for `conserved` rules, rules with `was`, `no step fails` or `a step is always
  possible`. They can still profit from what it finds.

If the search comes to a state that occurs and breaks a rule, the rule is
`BROKEN`. `qedo check` looks for a run that shows it. The search goes on for the
other rules.

When there is no proof, a check of a range of sizes is often enough. The summary
names the command. `--timeout-ms` is the time for one question, 20 seconds
unless you change it. The exit codes are those of a proof, and 1 also when the
search finds a rule to be broken. `--suggest` does not go together with
`--steps` or `--max-size`.

### Rules of your own

A person or an AI assistant often has a better idea than the search. `--try`
tests such a rule without a change to the file:

```sh
qedo induct --try 'expect "owner": always (all a in Worker: a is at critical implies holder == a)' lock.qed
```

`--try` can be there several times, each time with one rule. All of them are
tried together, so they may need each other. Nothing about a rule is taken for
granted:

1. It has to be one `expect` with a name that is not taken. Anything else, such
   as an `assume`, could change what is proved about the model, so it is an
   error.
2. The checker looks for runs that break the rules, for up to 15 seconds in
   total. If there is one, the output shows it and the rule is left out.
3. The solver has to prove the others like any rule of the model. A rule that is
   not proved helps no other rule.
4. A tried rule can also make the other questions too hard for the solver. So if
   something of the model has no proof, the model is proved once more without the
   tried rules. If that helps, the summary says so.

A tried rule that goes through very many values, such as pairs from
`1..90000`, can take longer than that for a single state. Then the proof goes on
without the rest of the check. Smaller ranges are better.

The summary counts how many of the tried rules are proved. Add those to the
model. If a rule of the model is still `NOT PROVED`, look at the state that is
shown now and try a rule that excludes it. The skill for assistants has a
[page about finding such rules](../skills/qedo/references/proofs.md) with
examples, which is useful for people too.

The check may also find a run that breaks a rule of the model itself, or that
ends in a runtime error or a deadlock. Then that rule, `no step fails` or `a step
is always possible` is `BROKEN`, and no helper rule can change that.

The exit code is about the rules of the model and the built-in ones. A tried
rule that is left out or not proved does not change it. `--try` goes together
with `--max-size`, but not with `--suggest` or `--steps`.

## Runs that break a rule

`NOT PROVED` can come from a state that never occurs. `--steps` looks for a real
mistake instead, a run from the start that breaks a rule:

```sh
qedo induct --steps 8 transfer.qed
```

It looks at every run of at most 8 steps, at each size that `check:` names, and
shows a shortest one that breaks a rule. A line says so if there can be a
shorter one, because the solver has no answer about it or the checker did not
confirm it. `qedo check` does the same and more. It is the better tool for most
models, because it goes through all states and also covers the other kinds of
rules. The search helps where numbers are large: it does not visit the states
one by one, so an amount between 1 and 100,000 is no harder for it than one
between 1 and 3. The number of different steps and the length of the run are
what make it slow.

| Line | Meaning |
|---|---|
| `BROKEN` | The rule is false in the last state of the run that is shown, or has an error there. The checker has repeated each step. |
| `HOLDS for 8 steps` | No run of at most 8 steps breaks the rule at any of the sizes. A longer one may. |
| `UNKNOWN` | The solver had no answer, the time was up, or the checker did not confirm the run. The line says up to which length no run breaks the rule. |
| `not covered` | The search leaves the rule out, with the reason. |

The search stops after 60 seconds. `--time-limit 10m` changes that, and
`--timeout-ms` is the time for one question. The exit code is 1 when a rule is
broken, 3 when every covered rule holds for that many steps, and 2 otherwise. It
is never 0, because longer runs are not covered. A summary at the end says the
same in words, with the commands to try next.

The limits of the checker still count when it repeats a run. `int` goes from -8
to 8 unless `check:` says more, and the result is `UNKNOWN` if only runs with a
number outside of that break a rule. A `pick` from more than a million numbers
is an error.

The search covers rules about the states of a run and about its first state. It
does not yet cover `was`, `conserved`, `possible`, deadlocks and runtime errors
in steps. A run ends where a step has an error. Unlike the proof, the search
respects `explore only where`, if it is not about steps (`was`). A step to a
state where that has no value is an error too, and a run that starts in one ends
there. It ignores `max depth`, since `--steps` says how far to look.

## What it covers

The proof reads rules of the form `always`, `never`, `for each … always` and
`conserved`, with `was` for the state before a step, rules about the initial
state only, and [`refines`](refinement.md). It covers variables of
every type, actions, processes with steps, crashes and restarts, timers, and
buffered channels. Both induction and bounded search allow a tick only when no urgent action, handler or process position can complete. A blocked send or receive does not prevent time from passing. Counts and
sums can go over any number of copies.

It does not cover:

- rules about what is possible or what happens later, and event patterns
- synchronous channels and deferred messages
- pools, and timers with a type that starts above 0 or leaves out a number on
  the way down to it
- types like `0..3 or bool`, with values of several types
- `partial map K to V`, and `without(m, k)` for a map
- monitors, and with one in the model, `no step fails`
- a second `for` in a map, or in a set where the values that it goes through
  have no known list, such as `{x for s in Sets for x in s}` with a variable
  `Sets`
- `maps(S, T)`, except in `x in maps(S, T)` and `x not in maps(S, T)`. In a rule
  that `refines` stands for, also there if a constant of the simpler model may
  mean another kind of value
- `powerset` of a set without a known list of at most 16 possible members, such
  as a range with ends that are not numbers (`0..x`), or the copies of an actor
  with a swept count
- a list built from another value (`[i for i in s]`) with a length that depends
  on the state, or from a set without a known list of at most 64 possible
  members and their order
- `for` in a step over a set of any size, or over values in an order that depends
  on the state, such as `{x, y}` where both can be any `int`
- a count or sum of any size that depends on the name of a quantifier
- `explore only where`, `max depth` and the bound of `int`, which it ignores.
  Numbers have no largest value and lists no largest length, so it does not report
  what is too large for the checker.
  A proof holds without them, so it covers more states than `qedo check`.

The command names the line for anything else that it cannot translate.

## Division by a number that is not known

Solvers often have no answer about `x mod N` or `x / N` when `N` stands for any
number. So a question of a proof with such a division has only 0.3 seconds at
first. If that gives no answer, the command asks another one, for at most three
seconds. In it `mod` and `/` are functions without a meaning, with a few facts
about them:

- what they are for a number from `-N` to `2 * N - 1`, for example that
  `x mod N` is `x - N` from `N` on
- how they change from one number to another that is less than about `N` away,
  such as `x + 1`

The facts are true for every divisor above 0. So if the solver finds a proof
with them, it is one for the real division too. Any other answer to that
question says nothing, and an example for `NOT PROVED` never comes from it.
Then the question itself has all of the time (`--timeout-ms`).

Models such as a ticket lock, a buffer that starts again at 0, or a ring of
actors need this. A product of two numbers that are not known has no such help.

## What to trust

A proof relies on the translation of the model to formulas and on Z3. The tests
compare both with the model checker: whatever is proved must also hold in every
state the checker visits. `--smt-out <dir>` writes each question to a file for
another solver or a review.

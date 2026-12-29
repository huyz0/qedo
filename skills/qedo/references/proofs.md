# Helper rules for proofs

`qedo induct` proves a rule in two parts: it is true at the start, and a step from **any** state that follows all the proved rules leads to a state that follows them too. A state that never occurs in a run can still follow the rules. Then a true rule is `NOT PROVED`, and a helper rule has to say why that state cannot occur. This page is about finding such rules.

## The loop

1. Run `qedo check` first. If a run breaks a rule, no helper rule can save it.
2. Run `qedo induct model.qed`. For each `NOT PROVED` rule it shows a state (`before`) and a step that breaks the rule.
3. Ask: why can this state never occur? The answer is the helper rule. Say it for all states, not only for the numbers in the example.
4. Try it without a change to the file: the argument `rules` of the MCP tool `prove`, or `--try` for each rule:

    ```sh
    qedo induct --try 'expect "owner": always (all w in Worker: (w is at critical) == (holder == w))' lock.qed
    ```

5. Read the [results](#what-the-results-mean), improve the rules and repeat. Try all rules together, as they may need each other. A complete set at once is better than one rule in each round. A mistake in one rule stops all of them, with a message that shows it.
6. When `no step fails` and every rule of the model that is covered are `PROVED`, add the tried rules that are `PROVED` to the model and run `qedo induct` without `--try`.

Never weaken a rule of the model or change the model only to get a proof. If there is still no proof, say so. `qedo check` then covers the sizes under `check:`, and no more.

On the command line, `qedo induct --suggest` looks for helper rules by itself, for up to 10 minutes. It finds simple conditions, but no sums or counts.

## What the results mean

| Result | What to do |
| --- | --- |
| `Left out` | A run breaks your rule. The run shows what you forgot. If a rule has two halves with `and`, one of them may still be true: make it two rules. |
| `PROVED` | Keep it. |
| `NOT PROVED` | The rule needs help too. Its example is the next question. A rule without a proof does not help the others. |
| `UNKNOWN` | Read the reason. After `it can fail for some counts` or `it may fail, but …`, a helper rule is probably missing, but there is no example to look at. After `the solver found no answer`, write the rule in a [simpler way](#when-the-solver-gives-up). |
| `not covered` | The prover cannot read this, and the line says why. See [below](#when-a-rule-is-not-covered). Rules with `possible` or `eventually` always say this: leave them to `qedo check`. |
| `BROKEN` | False at the start, or a run breaks a rule of the model. Look at the model, not for helper rules. |

Two results come without a rule of yours, and need helper rules in the same way:

- `no step fails`: no number leaves its type, no key is missing and no `assert` is false. For each `x += …`, say why there is room. Until this is proved, the other proofs count only for runs without such an error.
- `a step is always possible`: there is no deadlock.

The proof does not know `explore only where` and `max depth`. If only such a line keeps a number inside its type, `no step fails` cannot be proved, and no helper rule changes that. Say so in your report.

The exit code is 0 when nothing of the model is `NOT PROVED`, `UNKNOWN` or `BROKEN`. It ignores what is `not covered`, so name those rules in your report. It also says nothing about the rules that you tried: read `Tried rules:` in the summary. The MCP tool shows no exit code, so read the lines.

The proof covers every value of a constant that `check:` varies, also values that it does not name, such as 0. If the example has a size that makes no sense, add an `assume N > 0` right after the constants and say so in your report. Never use an `assume` for anything else.

## Rules that often help

Go through this list before the first round. For each variable, message and step of a process, write down what is always true about it.

### Everything is somewhere

If something is moved but never made or lost, add up every place where it can be, also in messages.

```qedo
model "Seats for shops"

const Seats = 4
type Msg = Give(n: 1..Seats) | Hello
channel to_shop per Shop: Msg max 2
var free: 0..Seats = Seats

action Hand(s: Shop, n: 1..Seats):
    when n <= free
    free -= n
    send Give(n: n) on to_shop[s]

action Greet(s: Shop):
    send Hello on to_shop[s]

actor Shop count 2:
    var stock: 0..Seats = 0
    var greeted: bool = false
    on Give(n: k) from to_shop[me]:
        stock += k
    on Hello from to_shop[me]:
        greeted = true

expect "not too many": always (sum s in Shop: s.stock) <= Seats

check:
    Seats in 1..2
    deadlock off
```

```qedo
expect "every seat is somewhere": always free + (sum s in Shop: s.stock) + (sum s in Shop: (sum m in to_shop[s]: (0 if m == Hello else m.n))) == Seats
```

`m.n` can only be read where `m` is a `Give`. So exclude the other kinds of messages first. If they have fields, it is shorter to name the kind that you want, with all of its values: `(m.n if (some i in 1..Seats: m == Give(n: i)) else 0)`. If two kinds have a field with the same name, the prover cannot read that field. In a rule with `all`, compare the whole message instead: `(all m in net: (all i in 1..Seats: m == Give(n: i) implies i + free <= Seats))`. In a sum, add up over the values: `(sum i in 1..Seats: (i if m == Give(n: i) else 0))`. That works if `Seats` is not under `check:`.

### A message says something about its sender

While a message waits, something is true that the receiver relies on. Say it for every message. In a rule, a channel is the list of its waiting messages, with the next one first.

```qedo
model "Lock with messages"

const N = 3
type Request = Ask(by: 1..N)
type Back = Free(by: 1..N)
channel requests: Request max N
channel returned: Back max 1
channel granted per Client: bool max 1
var busy: bool = false

actor Server:
    on Ask(by: c) from requests:
        when not busy
        busy = true
        send true on granted[Client[c]]
    on Free(by: c) from returned:
        busy = false

actor Client count N:
    process:
        loop:
            send Ask(by: me.id) on requests
            then wait
            receive g from granted[me]
            then critical
            send Free(by: me.id) on returned

expect "one at a time": always (count c in Client: c is at critical) <= 1

check:
    N in 1..3
    deadlock off
```

```qedo
expect "one permission": always (count c in Client: c is at critical) + (sum c in Client: len(granted[c])) + len(returned) == (1 if busy else 0)
```

There is one permission, and the rule names each place where it can be. That is stronger than “at most one” and easier to prove. A count or sum over the messages of a channel needs a fixed `max`, such as `max 2`. With `max N` and `N` under `check:`, `count` and `sum` do not work, but `len`, `in`, `all` and `some` do. So give the messages that a rule counts a channel of their own.

If the order of messages matters, compare their positions: `(all i, j in 0..2: i < j and j < len(net) implies …)` with `net[i]` and `net[j]`, for a channel with `max 3`. Without `j < len(net)` the rule reads past the end, which is an error. A channel with `reorder` has no positions.

### A place in a process says something about the variables

A process that is at a label has done the steps before it. Say what they left behind, in both directions if both are true.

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

expect "one at a time": for each p, q in Worker where p != q: never (p is at critical and q is at critical)

check:
    N in 1..3
```

```qedo
expect "owner": always (all w in Worker: (w is at critical) == (holder == w))
```

### How far something has come

If a loop goes through rows or copies, say what is true for the part that is done, and how a value that is on its way relates to the rest.

```qedo
model "Copy a table while writes go on"

const K = 4
const V = 3
var old: map 1..K to 0..V = map k in 1..K: 0
var new: map 1..K to 0..V = map k in 1..K: 0
var next_row: 1..K+1 = 1
var switched: bool = false

action Write(k: 1..K, v: 0..V):
    when not switched
    old[k] = v
    if k < next_row:
        new[k] = v

action Copy:
    when next_row <= K
    new[next_row] = old[next_row]
    next_row += 1

action Switch:
    when next_row == K + 1
    switched = true

expect "same after the switch": always switched implies (all k in 1..K: new[k] == old[k])

check:
    K in 1..2
    V in 1..2
    deadlock off
```

```qedo
expect "copied rows are the same": always (all k in 1..K: k < next_row implies new[k] == old[k])
```

### No two members have the same value

If a rule counts the members of a set, such as votes, say which part tells them apart.

```qedo
model "Everyone has voted"

const N = 3
type Vote = { by: Voter, yes: bool }
var votes: set of Vote = {}
var closed: bool = false

actor Voter count N:
    var voted: bool = false
    action Say(yes: bool):
        when all v in votes: v.by != me
        votes = with(votes, Vote { by: me, yes: yes })
        voted = true

action Close:
    when len(votes) == N
    closed = true

expect "all voted": always closed implies (all p in Voter: p.voted)

check:
    N in 1..3
    deadlock off
```

```qedo
expect "one vote each": always (all v, w in votes where v != w: v.by != w.by)
expect "votes are from voters who voted": always (all v in votes: v.by.voted)
```

With the first rule Qedo can tell the solver that `N` votes are votes of all `N` voters.

### Compare two at a time

A rule about all copies at once, such as an order of tickets or versions, is often easier as a rule about each pair. Say also what limits the values. If there is a value for “none yet”, such as 0, it needs an exception.

```qedo
model "Numbers"

const N = 3
var last: int = 0
var owner: int = 0

actor Client count N:
    var ticket: int = 0
    action Draw:
        when ticket == 0
        last += 1
        ticket = last
    action Enter:
        when ticket > 0 and owner == 0
        owner = ticket

expect "one owner": always (all a, b in Client where a != b: owner > 0 implies not (a.ticket == owner and b.ticket == owner))

check:
    N in 1..3
    int in 0..4
    deadlock off
```

```qedo
expect "tickets differ": always (all a, b in Client where a != b: a.ticket != b.ticket or a.ticket == 0)
expect "tickets were drawn": always (all a in Client: a.ticket <= last)
```

## When a rule is not covered

- If the line names a line of the model, the reason is a step or a definition there. No rule changes that.
- If a count or sum depends on a name from `all`, such as `(all r in 1..R: inside[r] == (count p in Person: p.room == r))`, take `R` out of `check:` in a copy of the file. The number of copies can stay.
- After `an expression that gets this long`, use one name instead of two, such as `net[i]` and `net[i + 1]` instead of `net[i]` and `net[j]`, or a smaller size.

If you change a size for this, say in your report which size is proved.

## When the solver gives up

First test the state in the example against each rule that is `PROVED`. If it breaks one, the example does not count: no rule that excludes this state helps, because the solver failed at something else.

Then find out whether your rules or the solver are to blame. In a copy of the file, take the number of copies out of `check:`, so that the proof is for one size. If it works there, your rules are probably right, but too hard in this form. Try the changes below before you report a proof for only that size.

These changes often help:

- If the example has no room left although each copy has a limit, add up what is free instead of what is used: `used + (sum w in Worker: 2 - w.part) == 2 * N`. The solver does not know that a sum over any number of copies stays below copies times limit.
- Read a field instead of a sum over all the values that it can have, if only one kind of message has that field.
- Give every condition its own rule instead of one long rule with `and`.
- Products, `/` and `mod` can be hard when both values vary. Try the plain equation first, such as `sent == p * Size`. If it is `UNKNOWN`, name the cases: one rule for each of `q == p`, `q == p + 1` and so on, each with the equation that then holds.
- If the number of copies is fixed and not under `check:`, a rule can name them: `Node[1].part + Node[2].part`.
- Leave out rules that do not help. Each one makes every question longer. If the summary says that rules of the model only have a proof without the tried ones, try fewer.
- More time helps now and then: `--timeout-ms 40000`, or `timeout: 40` (seconds) of the MCP tool.

[Proofs for every size](https://github.com/huyz0/qedo/blob/main/design/induction.md) has all the details, also about [`--try`](https://github.com/huyz0/qedo/blob/main/design/induction.md#rules-of-your-own).

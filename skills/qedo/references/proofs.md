# Helper rules for proofs

`qedo induct` proves a rule in two parts: it is true at the start, and a step from **any** state that follows all the proved rules leads to a state that follows them too. A state that never occurs in a run can still follow the rules. Then a true rule is `NOT PROVED`, and a helper rule has to say why that state cannot occur. This page is about finding such rules.

## The loop

1. Run `qedo check` first. If a run breaks a rule, no helper rule can save it.
2. Run `qedo induct model.qed`. For each `NOT PROVED` rule it shows a state (`before`) and a step that breaks the rule.
3. Ask: why can this state never occur? The answer is the helper rule. Say it for all states, not only for the numbers in the example.
4. Try it without a change to the file: the argument `rules` of the MCP tool `prove`, or `--try` for each rule:

    ```sh
    qedo induct --try 'expect "owner": always (all w in Worker: w is at critical implies holder == w)' lock.qed
    ```

5. Read the answer:
   - `Left out`: a run breaks your rule. The run shows what you forgot.
   - `PROVED`: keep it.
   - `NOT PROVED`: your rule needs help too. Its example is the next question. A rule without a proof does not help the others.
   - `UNKNOWN`: the solver gave up. Write the rule in a simpler way, see [below](#when-the-solver-gives-up).
6. Try all rules together, as they may need each other. A complete set at once is better than one rule in each round.
7. When every rule of the model is `PROVED`, add the tried rules that are `PROVED` to the model and run `qedo induct` without `--try`.

Never weaken a rule of the model, add an `assume`, or change the model only to get a proof. If there is still no proof, say so. `qedo check` then covers the sizes under `check:`, and no more.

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

`m.n` can only be read where `m` is a `Give`. So exclude the other kinds of messages first. For a kind with fields, name all of its values: `(0 if (some i in 1..N: m == Need(from: i)) else m.n)`.

### A message says something about its sender

While a message waits, something is true that the receiver relies on. Say it for every message. In a rule, a channel is the list of its waiting messages.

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

There is one permission, and the rule names each place where it can be. That is stronger than “at most one” and easier to prove. A count or sum over the messages of a channel needs a fixed `max`, such as `max 2`. With `max N` and `N` under `check:` only `len` works, so give the messages that a rule counts a channel of their own.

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

### No two members have the same value

If a rule counts the members of a set, such as votes, say which part tells them apart.

```qedo
model "All must agree"

const N = 3
type Vote = { by: Voter, yes: bool }
var votes: set of Vote = {}
var passed: bool = false

actor Voter count N:
    var agrees: bool = any
    action Say:
        when all v in votes: v.by != me
        votes = with(votes, Vote { by: me, yes: agrees })

action Pass:
    when len(votes) == N and (all v in votes: v.yes)
    passed = true

expect "all agreed": always passed implies (all p in Voter: p.agrees)

check:
    N in 1..3
    deadlock off
```

```qedo
expect "one vote each": always (all v, w in votes where v != w: v.by != w.by)
expect "honest votes": always (all v in votes: v.yes == v.by.agrees)
```

With the first rule Qedo can tell the solver that `N` votes are votes of all `N` voters. Without it, the number of votes says nothing about who voted.

### Compare two at a time

A rule about all copies at once, such as an order of tickets or versions, is often easier as a rule about each pair: `always (all a, b in Client where a != b: a.ticket != b.ticket)`. Say also what limits the values: `always (all a in Client: a.ticket < next_ticket)`.

## When the solver gives up

`UNKNOWN`, or `NOT PROVED` with an example that your rules seem to exclude, often means that a rule is written in a way that is hard for the solver.

- Read a field instead of a sum over all the values that it can have.
- Give every condition its own rule instead of one long rule with `and`.
- Products, `/` and `mod` of two values that both vary are hard. Name the cases: one rule for each of `q == p`, `q == p + 1` and so on, each with the equation that then holds.
- A rule for a fixed number of copies can name them, such as `Node[1].part + Node[2].part`. It does not work for every number of copies.
- Leave out rules that do not help. Each one makes every question longer. If the summary says that rules of the model only have a proof without the tried ones, try fewer.
- More time helps now and then: `--timeout-ms 40000`, or `timeout` of the MCP tool.

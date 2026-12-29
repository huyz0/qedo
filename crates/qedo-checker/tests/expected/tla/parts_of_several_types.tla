-------------------- MODULE parts_of_several_types --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [type |-> 0]

CONSTANT none, red, blue

Box == 1..2

VARIABLES rec, pair, row, sets, by, msg, held
vars == <<rec, pair, row, sets, by, msg, held>>

TypeOK ==
    /\ (DOMAIN rec = {"a"} /\ ((rec.a # none /\ rec.a \notin {red, blue}) /\ (\A x \in rec.a: x \in 0..1))) \/ rec \in [a: {red, blue} \cup {none}]
    /\ pair \in (({red, blue} \cup (SUBSET (0..1))) \X (0..1)) \cup {none}
    /\ Len(row) <= 2 /\ (\A i \in DOMAIN row: row[i] \in {red, blue} \/ (Len(row[i]) <= 1 /\ row[i] \in Seq(0..1)))
    /\ sets \in SUBSET ({red, blue} \cup (SUBSET (0..1)))
    /\ by \in [0..1 -> (SUBSET (0..1)) \cup {none}]
    /\ msg \in {red, blue} \cup ([type: {"Go"}, s: {red, blue} \cup (SUBSET (0..1))] \cup [type: {"Stop"}])
    /\ held \in [Box -> {red, blue} \cup (SUBSET (0..1))]

Init ==
    /\ rec = [a |-> {1}]
    /\ pair = <<{0}, 1>>
    /\ row = <<<<1>>>>
    /\ sets = {{1}}
    /\ by = (1 :> {}) @@ (0 :> {0})
    /\ msg = [type |-> "Stop"]
    /\ held = [self \in Box |-> {}]

Change ==
    /\ rec' = [a |-> red]
    /\ pair' = <<blue, 0>>
    /\ row' = <<red, <<0>>>>
    /\ sets' = {blue, {0}}
    /\ by' = [by EXCEPT ![1] = none]
    /\ msg' = [type |-> "Go", s |-> red]
    /\ UNCHANGED held

Again ==
    /\ rec' = [a |-> none]
    /\ pair' = none
    /\ msg' = [type |-> "Go", s |-> {1}]
    /\ UNCHANGED <<row, sets, by, held>>

Name ==
    /\ msg' = blue
    /\ UNCHANGED <<rec, pair, row, sets, by, held>>

Lose(self) ==
    /\ held' = [held EXCEPT ![self] = red]
    /\ UNCHANGED <<rec, pair, row, sets, by, msg>>

Next ==
    \/ Change
    \/ Again
    \/ Name
    \/ \E self \in Box: Lose(self)

Spec == Init /\ [][Next]_vars

\* record
record == rec # [a |-> red]

\* pair
pair_2 == pair # <<blue, 0>>

\* row
row_2 == row # <<red, <<0>>>>

\* sets
sets_2 == sets # {{0}, blue}

\* map
map == by # (1 :> none) @@ (0 :> {0})

\* message
message == msg # [type |-> "Go", s |-> {1}]

\* in a type
in_a_type == msg \in {[type |-> "Stop"], [type |-> "Go", s |-> red], [type |-> "Go", s |-> blue], [type |-> "Go", s |-> {}], [type |-> "Go", s |-> {0}], [type |-> "Go", s |-> {0, 1}], [type |-> "Go", s |-> {1}]} \/ msg \in {red, blue}
======================================================================

---- parts_of_several_types.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTANT red = red
CONSTANT blue = blue
CHECK_DEADLOCK FALSE
INVARIANT TypeOK
INVARIANT record
INVARIANT pair_2
INVARIANT row_2
INVARIANT sets_2
INVARIANT map
INVARIANT message
INVARIANT in_a_type

-------------------- MODULE beyond --------------------
\* Beyond
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [type |-> 0]

CONSTANT none

VARIABLES x, s
vars == <<x, s>>

TypeOK ==
    /\ x \in Int
    /\ s \in [type: {"A"}, n: Int] \cup [type: {"B"}]

Init ==
    /\ x = 0
    /\ s = [type |-> "B"]

Up ==
    /\ IF (x + 1) \in 0..3
       THEN /\ x' = x + 1
            /\ UNCHANGED s
       ELSE UNCHANGED vars

Put ==
    /\ IF [type |-> "A", n |-> x] \in [type: {"A"}, n: 0..3] \cup [type: {"B"}]
       THEN /\ s' = [type |-> "A", n |-> x]
            /\ UNCHANGED x
       ELSE UNCHANGED vars

Next ==
    \/ Up
    \/ Put

Spec == Init /\ [][Next]_vars

\* a field
a_field == [type |-> "A", n |-> x + 1] # [type |-> "A", n |-> x]

\* a record
a_record == [n |-> x + 100, s |-> 0].n = x + 100

\* a step
a_step == s = [type |-> "B"] \/ s \in {[type |-> "A", n |-> i]: i \in 0..(x + 9)}
======================================================

---- beyond.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT a_field
INVARIANT a_record
INVARIANT a_step

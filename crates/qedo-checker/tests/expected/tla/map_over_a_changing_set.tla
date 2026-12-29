-------------------- MODULE map_over_a_changing_set --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES s, m, x
vars == <<s, m, x>>

TypeOK ==
    /\ s \in SUBSET (0..1)
    /\ m \in [0..1 -> 0..1]
    /\ x \in 0..1

Init ==
    /\ s = {}
    /\ m = [x_1 \in 0..1 |-> 0]
    /\ x = 0

A ==
    /\ Assert([i \in s |-> 0] \in [0..1 -> 0..1], "m would leave its type")
    /\ m' = [i_1 \in 0..1 |-> 0]
    /\ x' = 1 - x
    /\ UNCHANGED s

Next ==
    \/ A

Spec == Init /\ [][Next]_vars
=======================================================================

---- map_over_a_changing_set.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK

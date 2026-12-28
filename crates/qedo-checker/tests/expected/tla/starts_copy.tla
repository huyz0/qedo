-------------------- MODULE starts_copy --------------------
\* Another kid
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

Kid == 1..2

VARIABLES plate, all_full
vars == <<plate, all_full>>

full(k) == plate[k] > 0

TypeOK ==
    /\ plate \in [Kid -> 0..3]
    /\ all_full \in [Kid -> BOOLEAN]

Init ==
    /\ plate = [self \in Kid |-> 1]
    /\ all_full = [self \in Kid |-> full(self)]

Next ==
    FALSE

Spec == Init /\ [][Next]_vars
===========================================================

---- starts_copy.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK

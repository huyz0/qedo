-------------------- MODULE starts_nobody --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

Kid == 1..2

VARIABLES plate, hungry
vars == <<plate, hungry>>

TypeOK ==
    /\ plate \in [Kid -> 0..3]
    /\ hungry \in [Kid -> BOOLEAN]

Init ==
    /\ plate = [self \in Kid |-> 1]
    /\ hungry = [self \in Kid |-> \E x \in {}: x.plate = 0]

Go(self) ==
    /\ plate' = [plate EXCEPT ![self] = 1]
    /\ UNCHANGED hungry

Next ==
    \/ \E self \in Kid: Go(self)

Spec == Init /\ [][Next]_vars

\* nobody
nobody == \A k \in Kid: ~hungry[k]
=============================================================

---- starts_nobody.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT nobody

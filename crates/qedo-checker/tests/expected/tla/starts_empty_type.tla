-------------------- MODULE starts_empty_type --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

Kid == 1..2

VARIABLES those, hungry, plate
vars == <<those, hungry, plate>>

TypeOK ==
    /\ those \in SUBSET {}
    /\ hungry \in BOOLEAN
    /\ plate \in [Kid -> 0..3]

Init ==
    /\ those = {}
    /\ hungry = (\E x \in those: x.plate = 0)
    /\ plate = [self \in Kid |-> 1]

Go(self) ==
    /\ plate' = [plate EXCEPT ![self] = 0]
    /\ UNCHANGED <<those, hungry>>

Next ==
    \/ \E self \in Kid: Go(self)

Spec == Init /\ [][Next]_vars

\* nobody
nobody == ~hungry
=================================================================

---- starts_empty_type.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT nobody

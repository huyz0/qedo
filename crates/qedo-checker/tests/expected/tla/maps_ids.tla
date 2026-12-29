-------------------- MODULE maps_ids --------------------
\* MapsIds
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

Team == {{1}, {2}}
Seat == {((1 :> 0)), ((1 :> 1))}

VARIABLES Team_s, Seat_s
vars == <<Team_s, Seat_s>>

TypeOK ==
    /\ Team_s \in [Team -> 0..1]
    /\ Seat_s \in [Seat -> 0..1]

Init ==
    /\ Team_s = [self \in Team |-> 0]
    /\ Seat_s = [self \in Seat |-> 0]

Flip(self) ==
    /\ Team_s' = [Team_s EXCEPT ![self] = 1 - Team_s[self]]
    /\ UNCHANGED Seat_s

Next ==
    \/ \E self \in Team: Flip(self)

Spec == Init /\ [][Next]_vars

\* set
set == (IF {1} \in Team THEN {1} ELSE Assert(FALSE, "there is no such copy of Team")) \in SUBSET {1} /\ (IF {2} \in Team THEN {2} ELSE Assert(FALSE, "there is no such copy of Team")) \notin SUBSET {1}

\* map
map == (1 :> 1) \in [{1} -> {1}] /\ (1 :> 0) \notin [{1} -> {1}]

\* built
built == (IF {1} \in Team THEN {1} ELSE Assert(FALSE, "there is no such copy of Team")) \in SUBSET {1} /\ (1 :> 1) \in {f \in [{1} -> {1}]: TRUE}
========================================================

---- maps_ids.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT set
INVARIANT map
INVARIANT built

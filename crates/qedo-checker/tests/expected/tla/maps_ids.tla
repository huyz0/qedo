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
set == {1} \in SUBSET {1} /\ {2} \notin SUBSET {1}

\* map
map == (1 :> 1) \in [{1} -> {1}] /\ (1 :> 0) \notin [{1} -> {1}]

\* built
built == {1} \in SUBSET {1} /\ (1 :> 1) \in {f \in [{1} -> {1}]: TRUE}

\* Left out: "inside": this mixes copies of an actor with other values that are written the same in TLA+.
========================================================

---- maps_ids.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT set
INVARIANT map
INVARIANT built

---- left out: inside: this mixes copies of an actor with other values that are written the same in TLA+

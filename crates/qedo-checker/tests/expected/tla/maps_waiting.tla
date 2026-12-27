-------------------- MODULE maps_waiting --------------------
\* MapsWaiting
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES x, pc
vars == <<x, pc>>

Plans == [1..2 -> 0..1]

TypeOK ==
    /\ x \in 0..1

Init ==
    /\ x = 0
    /\ pc = "start"

Some ==
    /\ (\E p \in Plans: p[1] = x + 5) = TRUE
    /\ x' = 1
    /\ UNCHANGED pc

Count ==
    /\ Cardinality(Plans) = x
    /\ x' = 1
    /\ UNCHANGED pc

Chosen ==
    /\ \E p \in {p \in Plans: p[1] > x + 1}:
         /\ x' = p[1]
         /\ UNCHANGED pc

Later ==
    /\ \E p \in Plans:
         /\ p[1] > x + 1
         /\ x' = p[1]
         /\ UNCHANGED pc

In ==
    /\ (2 :> x) @@ (1 :> x) \notin Plans
    /\ x' = 1
    /\ UNCHANGED pc

Helper_start ==
    /\ pc = "start"
    /\ (\A p \in Plans: p[2] = x)
    /\ x' = 1
    /\ pc' = "Done"

Helper_process ==
    \/ Helper_start

Next ==
    \/ Some
    \/ Count
    \/ Chosen
    \/ Later
    \/ In
    \/ Helper_process

\* The run may stop here, so this is no deadlock.
Ended == pc = "Done"
Terminating == Ended /\ UNCHANGED vars

Spec == Init /\ [][Next \/ Terminating]_vars
============================================================

---- maps_waiting.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK

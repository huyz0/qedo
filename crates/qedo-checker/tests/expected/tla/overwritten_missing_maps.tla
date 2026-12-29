-------------------- MODULE overwritten_missing_maps --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES maybe, deep, full, n
vars == <<maybe, deep, full, n>>

TypeOK ==
    /\ maybe = none \/ (DOMAIN maybe \subseteq 0..1 /\ (\A k \in DOMAIN maybe: maybe[k] \in 0..1))
    /\ DOMAIN deep \subseteq 0..1 /\ (\A k \in DOMAIN deep: DOMAIN deep[k] \subseteq 0..1 /\ (\A k_1 \in DOMAIN deep[k]: deep[k][k_1] \in 0..1))
    /\ DOMAIN full = 0..1 /\ (\A k \in DOMAIN full: DOMAIN full[k] \subseteq 0..1 /\ (\A k_1 \in DOMAIN full[k]: full[k][k_1] \in 0..1))
    /\ n \in 0..2

Init ==
    /\ maybe = none
    /\ deep = <<>>
    /\ full = [x \in 0..1 |-> <<>>]
    /\ n = 0

Full ==
    /\ \E i \in {0, 1}:
         /\ Assert((1 - 1) \in 0..1, "full would leave its type")
         /\ full' = [k \in 0..1 |-> <<>>]
         /\ n' = 1
         /\ UNCHANGED <<maybe, deep>>

Maybe ==
    /\ n = 1
    /\ Assert(maybe # none, "maybe has no such place")
    /\ maybe' = <<>>
    /\ n' = 2
    /\ UNCHANGED <<deep, full>>

Deep ==
    /\ \E i \in {0, 1}:
         /\ n = 1
         /\ Assert(i \in DOMAIN deep, "deep has no such place")
         /\ deep' = <<>>
         /\ n' = 2
         /\ UNCHANGED <<maybe, full>>

Next ==
    \/ Full
    \/ Maybe
    \/ Deep

Spec == Init /\ [][Next]_vars

\* stays
stays == n < 2
========================================================================

---- overwritten_missing_maps.cfg
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
INVARIANT TypeOK
INVARIANT stays

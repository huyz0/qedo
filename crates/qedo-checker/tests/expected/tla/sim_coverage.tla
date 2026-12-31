-------------------- MODULE sim_coverage --------------------
\* Coverage escapes a loop
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES x
vars == <<x>>

TypeOK ==
    /\ x \in 0..3

Init ==
    /\ x = 0

Advance ==
    /\ x < 3
    /\ x' = x + 1

Reset ==
    /\ x' = 0

Next ==
    \/ Advance
    \/ Reset

Spec == Init /\ [][Next]_vars

\* finish
\* Possible if TLC finds this violated.
finish == TypeOK => ~(x = 3)
============================================================

---- sim_coverage.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK

---- sim_coverage_finish.cfg: finish
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT finish

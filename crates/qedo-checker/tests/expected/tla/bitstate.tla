-------------------- MODULE bitstate --------------------
\* Bitstate stops before a distant goal
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES x
vars == <<x>>

TypeOK ==
    /\ x \in 0..100000

Init ==
    /\ x = 0

Advance ==
    /\ x < 100000
    /\ x' = x + 1

Next ==
    \/ Advance

Spec == Init /\ [][Next]_vars

\* early goal
\* Possible if TLC finds this violated.
early_goal == TypeOK => ~(x = 2)

\* distant goal
\* Possible if TLC finds this violated.
distant_goal == TypeOK => ~(x = 100000)

\* counter stays small
counter_stays_small == x < 3
========================================================

---- bitstate.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT counter_stays_small

---- bitstate_early_goal.cfg: early goal
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT early_goal

---- bitstate_distant_goal.cfg: distant goal
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT distant_goal

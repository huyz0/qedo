-------------------- MODULE sim_pct --------------------
\* PCT switches between enabled actions
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES x
vars == <<x>>

TypeOK ==
    /\ x \in 0..2

Init ==
    /\ x = 0

Left ==
    /\ x' = 1

Right ==
    /\ x' = 2

Next ==
    \/ Left
    \/ Right

Spec == Init /\ [][Next]_vars

\* left runs
\* Possible if TLC finds this violated.
left_runs == TypeOK => ~(x = 1)

\* right runs
\* Possible if TLC finds this violated.
right_runs == TypeOK => ~(x = 2)
=======================================================

---- sim_pct.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK

---- sim_pct_left_runs.cfg: left runs
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT left_runs

---- sim_pct_right_runs.cfg: right runs
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT right_runs

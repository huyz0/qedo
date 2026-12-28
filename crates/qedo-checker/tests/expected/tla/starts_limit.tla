-------------------- MODULE starts_limit --------------------
\* Too many pairs
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES x, y
vars == <<x, y>>

TypeOK ==
    /\ x \in 0..3
    /\ y \in 0..3

Init ==
    /\ x \in 0..3
    /\ y \in {x_1 \in 0..3: x_1 < x}

Next ==
    FALSE

Spec == Init /\ [][Next]_vars
============================================================

---- starts_limit.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK

-------------------- MODULE starts_none --------------------
\* Nothing below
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

Go ==
    /\ y' = 0
    /\ UNCHANGED x

Next ==
    \/ Go

Spec == Init /\ [][Next]_vars

\* below
below == y < x

\* not from the lowest
not_from_the_lowest == x > 0
===========================================================

---- starts_none.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT not_from_the_lowest
PROPERTY below

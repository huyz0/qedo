-------------------- MODULE starts_outside --------------------
\* Too high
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
    /\ y = x + 1

Next ==
    FALSE

Spec == Init /\ [][Next]_vars
==============================================================

---- starts_outside.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK

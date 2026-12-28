-------------------- MODULE starts_none_assumed --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES x, y
vars == <<x, y>>

TypeOK ==
    /\ x \in 0..3
    /\ y \in 0..3

Init ==
    /\ x = 1
    /\ y \in {x_1 \in 0..3: x_1 > x + 5}
    /\ x > 0

Go ==
    /\ x' = 1
    /\ UNCHANGED y

Next ==
    \/ Go

Spec == Init /\ [][Next]_vars
===================================================================

---- starts_none_assumed.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK

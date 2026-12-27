-------------------- MODULE int_as_in_tlc --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES x, y
vars == <<x, y>>

TypeOK ==
    /\ x \in Int
    /\ y \in -2147483647 - 1..5

Init ==
    /\ x = 0
    /\ y = -2147483647

Up ==
    /\ x < 3
    /\ x' = x + 1
    /\ UNCHANGED y

Down ==
    /\ y > -2147483647 - 1
    /\ y' = y - 1
    /\ UNCHANGED x

Next ==
    \/ Up
    \/ Down

Spec == Init /\ [][Next]_vars

\* x
x_2 == x \in (-2147483647 - 1)..2147483647

\* y
y_2 == ~(y = -2147483647 - 1)
=============================================================

---- int_as_in_tlc.cfg
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
INVARIANT TypeOK
INVARIANT x_2
INVARIANT y_2

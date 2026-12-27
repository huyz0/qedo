-------------------- MODULE starts_divide --------------------
\* Which one
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

\* Division that rounds towards zero.
Quot(n, d) ==
    LET q == (IF n < 0 THEN -n ELSE n) \div (IF d < 0 THEN -d ELSE d)
    IN  IF (n < 0) = (d < 0) THEN q ELSE -q
A == 1..2

VARIABLES x, y, z
vars == <<x, y, z>>

TypeOK ==
    /\ x \in 0..3
    /\ y \in 0..3
    /\ z \in [A -> 0..3]

Init ==
    /\ x \in 0..3
    /\ y = 3
    /\ z = [self \in A |-> Quot(y, x)]

Next ==
    FALSE

Spec == Init /\ [][Next]_vars
=============================================================

---- starts_divide.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK

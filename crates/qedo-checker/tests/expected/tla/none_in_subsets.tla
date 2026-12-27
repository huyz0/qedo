-------------------- MODULE none_in_subsets --------------------
\* M
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES x, maybe
vars == <<x, maybe>>

f(s) == s

TypeOK ==
    /\ x \in 0..1
    /\ maybe \in (SUBSET (0..2)) \cup {none}

Init ==
    /\ x = 0
    /\ maybe = none

Go ==
    /\ x' = 1 - x
    /\ maybe' = (IF 1 - x = 1 THEN {1 - x} ELSE none)

Next ==
    \/ Go

Spec == Init /\ [][Next]_vars

\* a
a == ((IF maybe # none THEN maybe ELSE {}) \in f(SUBSET {1}) /\ maybe # none) = (x = 1)
===============================================================

---- none_in_subsets.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT a

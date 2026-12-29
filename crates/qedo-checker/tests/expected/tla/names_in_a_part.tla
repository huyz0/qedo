-------------------- MODULE names_in_a_part --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none, red, blue

VARIABLES n, x
vars == <<n, x>>

TypeOK ==
    /\ n \in 0..1
    /\ x \in [a: {red, blue} \cup (0..1)] \cup [b: 0..1]

Init ==
    /\ n = 0
    /\ x = [b |-> 0]

Turn ==
    /\ n' = 1 - n
    /\ x' = [b |-> 1 - n]

Next ==
    \/ Turn

Spec == Init /\ [][Next]_vars

\* r
r == x = [b |-> 0] \/ x = [b |-> 1]
===============================================================

---- names_in_a_part.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTANT red = red
CONSTANT blue = blue
INVARIANT TypeOK
INVARIANT r

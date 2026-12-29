-------------------- MODULE field_of_none_replaced --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES o
vars == <<o>>

TypeOK ==
    /\ o \in [a: 0..2] \cup {none}

Init ==
    /\ o = [a |-> 0]

Clear ==
    /\ Assert(o # none, "o has no such place")
    /\ o' = none

Next ==
    \/ Clear

Spec == Init /\ [][Next]_vars
======================================================================

---- field_of_none_replaced.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK

-------------------- MODULE field_of_name_replaced --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none, red, blue

VARIABLES o
vars == <<o>>

TypeOK ==
    /\ o \in {red, blue} \cup [a: 0..2]

Init ==
    /\ o = [a |-> 0]

Name ==
    /\ Assert(o \notin {red, blue}, "o has no such place")
    /\ o' = red

Next ==
    \/ Name

Spec == Init /\ [][Next]_vars
======================================================================

---- field_of_name_replaced.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTANT red = red
CONSTANT blue = blue
INVARIANT TypeOK

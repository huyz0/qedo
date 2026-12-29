-------------------- MODULE field_of_none_stopped --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES o, x
vars == <<o, x>>

TypeOK ==
    /\ o \in [a: 0..2] \cup {none}
    /\ x \in 0..1

Init ==
    /\ o = none
    /\ x = 0

Turn ==
    /\ x' = 1 - x
    /\ UNCHANGED o

Change ==
    /\ Assert(o # none, "o has no such place")
    /\ \E i \in {}:
         /\ o' = [o EXCEPT !.a = 1]
         /\ UNCHANGED x

Next ==
    \/ Turn
    \/ Change

Spec == Init /\ [][Next]_vars
=====================================================================

---- field_of_none_stopped.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK

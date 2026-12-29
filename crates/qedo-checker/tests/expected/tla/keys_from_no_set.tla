-------------------- MODULE keys_from_no_set --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none, red, blue

VARIABLES x
vars == <<x>>

TypeOK ==
    /\ x \in {red, blue} \cup (SUBSET (0..1))

Init ==
    /\ x = {1}

A ==
    /\ x' = red

Next ==
    \/ A

Spec == Init /\ [][Next]_vars

\* keys
keys == [k \in {k \in x: TRUE} |-> 0] # (5 :> 0)
================================================================

---- keys_from_no_set.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTANT red = red
CONSTANT blue = blue
CHECK_DEADLOCK FALSE
INVARIANT TypeOK
INVARIANT keys

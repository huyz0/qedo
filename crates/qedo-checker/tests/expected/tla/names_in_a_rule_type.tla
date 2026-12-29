-------------------- MODULE names_in_a_rule_type --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none, red, blue

VARIABLES x
vars == <<x>>

TypeOK ==
    /\ x \in 0..1

Init ==
    /\ x = 0

A ==
    /\ x' = 1 - x

Next ==
    \/ A

Spec == Init /\ [][Next]_vars

\* r
r == [a |-> x].a # red
====================================================================

---- names_in_a_rule_type.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTANT red = red
CONSTANT blue = blue
INVARIANT TypeOK
INVARIANT r

-------------------- MODULE names_in_a_rule_value --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none, red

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
\* Possible if TLC finds this violated.
r == TypeOK => ~(x \in {1, red})
=====================================================================

---- names_in_a_rule_value.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTANT red = red
INVARIANT TypeOK

---- names_in_a_rule_value_r.cfg: r
SPECIFICATION Spec
CONSTANT none = none
CONSTANT red = red
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT r

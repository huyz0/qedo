-------------------- MODULE name_case_for_numbers --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

Max(set) ==
    CHOOSE x \in {CHOOSE m \in S: \A n \in S: m >= n: S \in {set}}: TRUE

VARIABLES x
vars == <<x>>

TypeOK ==
    /\ x \in 0..1

Init ==
    /\ x = 0

A ==
    /\ x' = (IF FALSE THEN 0 ELSE IF TRUE THEN 1 ELSE x)

Next ==
    \/ A

Spec == Init /\ [][Next]_vars
=====================================================================

---- name_case_for_numbers.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK

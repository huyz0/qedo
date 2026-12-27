-------------------- MODULE int_left_outside --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES p
vars == <<p>>

TypeOK ==
    /\ p \in Int \X (0..1)

Init ==
    /\ p = <<0, 0>>

A ==
    /\ Assert(<<9, 5>> \in Int \X (0..1), "p would leave its type")
    /\ IF <<9, 5>> \in (0..3) \X (0..1)
       THEN /\ p' = <<9, 5>>
       ELSE UNCHANGED vars

Next ==
    \/ A

Spec == Init /\ [][Next]_vars
================================================================

---- int_left_outside.cfg
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
INVARIANT TypeOK

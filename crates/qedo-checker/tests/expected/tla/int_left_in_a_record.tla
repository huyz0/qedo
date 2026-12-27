-------------------- MODULE int_left_in_a_record --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES q
vars == <<q>>

TypeOK ==
    /\ Len(q) <= 2 /\ q \in Seq([n: Int, s: 0..1])

Init ==
    /\ q = <<>>

A ==
    /\ Assert(Len(<<[n |-> 9, s |-> 0], [n |-> 1, s |-> 2]>>) <= 2 /\ <<[n |-> 9, s |-> 0], [n |-> 1, s |-> 2]>> \in Seq([n: Int, s: 0..1]), "q would leave its type")
    /\ IF Len(<<[n |-> 9, s |-> 0], [n |-> 1, s |-> 2]>>) <= 2 /\ <<[n |-> 9, s |-> 0], [n |-> 1, s |-> 2]>> \in Seq([n: 0..3, s: 0..1])
       THEN /\ q' = <<[n |-> 9, s |-> 0], [n |-> 1, s |-> 2]>>
       ELSE UNCHANGED vars

Next ==
    \/ A

Spec == Init /\ [][Next]_vars
====================================================================

---- int_left_in_a_record.cfg
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
INVARIANT TypeOK

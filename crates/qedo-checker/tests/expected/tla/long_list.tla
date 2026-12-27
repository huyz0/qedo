-------------------- MODULE long_list --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [type |-> 0]

CONSTANT none

VARIABLES l, m
vars == <<l, m>>

TypeOK ==
    /\ l \in Seq(0..1)
    /\ (m.type = "Some" /\ m.l \in Seq(0..1)) \/ m.type = "Bare"

Init ==
    /\ l = (LET s == [i \in 1..998 |-> i] IN [i \in DOMAIN s |-> LET x == s[i] IN 0])
    /\ m = [type |-> "Bare"]

Up ==
    /\ IF Len(Append(l, 1)) <= 1000 /\ Append(l, 1) \in Seq(0..1)
       THEN /\ l' = Append(l, 1)
            /\ UNCHANGED m
       ELSE UNCHANGED vars

Again ==
    /\ Len(l) > 998
    /\ l' = (LET s == [i \in 1..998 |-> i] IN [i \in DOMAIN s |-> LET i_1 == s[i] IN 0])
    /\ UNCHANGED m

Put ==
    /\ IF ([type |-> "Some", l |-> Append(l, 0)].type = "Some" /\ (Len([type |-> "Some", l |-> Append(l, 0)].l) <= 1000 /\ [type |-> "Some", l |-> Append(l, 0)].l \in Seq(0..1))) \/ [type |-> "Some", l |-> Append(l, 0)].type = "Bare"
       THEN /\ m' = [type |-> "Some", l |-> Append(l, 0)]
            /\ UNCHANGED l
       ELSE UNCHANGED vars

Next ==
    \/ Up
    \/ Again
    \/ Put

Spec == Init /\ [][Next]_vars

\* short
short == ~(Len(l) = 1000)

\* in a field
in_a_field == ~(m = [type |-> "Some", l |-> LET s == [i \in 1..999 |-> i] IN [i \in DOMAIN s |-> LET i_1 == s[i] IN 0]])
=========================================================

---- long_list.cfg
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
INVARIANT TypeOK
INVARIANT short
INVARIANT in_a_field

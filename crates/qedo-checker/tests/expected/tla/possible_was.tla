-------------------- MODULE possible_was --------------------
\* Was in a question
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [kind |-> 0, actor |-> 0, channel |-> 0]

CONSTANT none

Elems(seq) == UNION {{s[i]: i \in DOMAIN s}: s \in {seq}}

VARIABLES n, last, was_n
vars == <<n, last, was_n>>

Was_Can_Go ==
    /\ was_n < 2
    /\ (was_n + 1) \in 0..3
Was_Can_Double ==
    /\ was_n # 2
    /\ (LET now == IF was_n # 1 THEN 3 ELSE 0 IN now = now)
Can_Go ==
    /\ n < 2
    /\ (n + 1) \in 0..3
Can_Double ==
    /\ n # 2
    /\ (LET now == IF n # 1 THEN 3 ELSE 0 IN now = now)

TypeOK ==
    /\ n \in 0..3

Init ==
    /\ n = 0
    /\ last = [events |-> <<>>]
    /\ was_n = n

\* What the rules need to know about the last step: its events, and
\* whether it was marked as progress.
Record(events, progress) ==
    /\ last' = [events |-> events]
    /\ was_n' = n

Go ==
    /\ n < 2
    /\ n' = n + 1
    /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Go"]>>, FALSE)

Double ==
    /\ n # 2
    /\ n' = (IF n # 1 THEN 3 ELSE 0)
    /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Double"]>>, FALSE)

Next ==
    \/ Go
    \/ Double

Spec == Init /\ [][Next]_vars

\* Go starts below two
Go_starts_below_two == (\E e \in Elems(last.events): e.kind = "step" /\ e.name = "Go" /\ e.actor = none) => Was_Can_Go

\* not from two
not_from_two == was_n = 2 => ~Was_Can_Double

\* no other way
no_other_way == Can_Go \/ Can_Double \/ n = 2
============================================================

---- possible_was.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT Go_starts_below_two
INVARIANT not_from_two
INVARIANT no_other_way

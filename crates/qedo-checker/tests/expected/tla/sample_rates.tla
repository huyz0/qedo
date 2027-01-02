-------------------- MODULE sample_rates --------------------
\* One vote per sampled run
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [kind |-> 0, actor |-> 0, channel |-> 0]

CONSTANT none

Elems(seq) == UNION {{s[i]: i \in DOMAIN s}: s \in {seq}}

VARIABLES x, last
vars == <<x, last>>

TypeOK ==
    /\ x \in 0..2

Init ==
    /\ x = 0
    /\ last = [events |-> <<>>, ended |-> FALSE]

\* What the rules need to know about the last step: its events, and
\* whether it was marked as progress.
Record(events, progress) ==
    /\ last' = [events |-> events, ended |-> FALSE]

Choose ==
    /\ x = 0
    /\ \E v \in {1, 2}:
         /\ x' = v
         /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Choose"]>>, FALSE)

Stay ==
    /\ x # 0
    /\ x' = x
    /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Stay"]>>, FALSE)

Next ==
    \/ Choose
    \/ Stay

\* When a run ends, there is no last step any more.
Finish ==
    /\ ~last.ended
    /\ ~ENABLED Next
    /\ last' = [events |-> <<>>, ended |-> TRUE]
    /\ UNCHANGED <<x>>

\* A step that would change nothing counts as taken.
Fairness ==
    /\ WF_vars(Choose /\ ~ENABLED (Choose /\ UNCHANGED vars))
    /\ WF_vars(Stay /\ ~ENABLED (Stay /\ UNCHANGED vars))
    /\ WF_vars(Finish)

Spec == Init /\ [][Next \/ Finish]_vars /\ Fairness

\* initial
initial == x = 0

\* rare
rare == x # 2

\* same event
\* Possible if TLC finds this violated.
same_event == TypeOK => ~(x = 2)

\* chosen edge
chosen_edge == last.ended \/ ((\E e \in Elems(last.events): e.kind = "step" /\ e.name = "Choose" /\ e.actor = none) => x = 1)

\* each
each ==
    /\ x # 1
    /\ x # 2

\* time
time == <>(x # 0)
============================================================

---- sample_rates.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT rare
INVARIANT chosen_edge
INVARIANT each
PROPERTY initial
PROPERTY time

---- sample_rates_same_event.cfg: same event
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT same_event

-------------------- MODULE same_action_names --------------------
\* The same name
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [kind |-> 0, actor |-> 0, channel |-> 0]

CONSTANT none

Elems(seq) == UNION {{s[i]: i \in DOMAIN s}: s \in {seq}}
A == {"ana", "ben"}
B == {"ana", "ben"}
C == 1..2

VARIABLES x, v, w, u, last, was_x
vars == <<x, v, w, u, last, was_x>>

Can_B_Go(self) ==
    /\ \E m \in {0, 1}:
         /\ x = 1
Can_B_Go_2(self, m) ==
    /\ \E m_1 \in {0, 1}:
         /\ m_1 = m
         /\ x = 1
Can_A_Go(self, m) ==
    /\ \E m_1 \in {0, 1}:
         /\ m_1 = m
Can_Go ==
    TRUE
Can_C_Off(self, m, n) ==
    /\ \E m_1 \in {0, 1}:
         /\ m_1 = m
         /\ \E n_1 \in {0, 1}:
              /\ n_1 = n
              /\ m_1 # n_1

TypeOK ==
    /\ x \in 0..1
    /\ v \in [A -> 0..1]
    /\ w \in [B -> 0..1]
    /\ u \in [C -> 0..1]

Init ==
    /\ x = 0
    /\ v = [self \in A |-> 0]
    /\ w = [self \in B |-> 0]
    /\ u = [self \in C |-> 0]
    /\ last = [events |-> <<>>]
    /\ was_x = x

\* What the rules need to know about the last step: its events, and
\* whether it was marked as progress.
Record(events, progress) ==
    /\ last' = [events |-> events]
    /\ was_x' = x

Go ==
    /\ x' = 1 - x
    /\ UNCHANGED <<v, w, u>>
    /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Go"]>>, FALSE)

A_Go(self) ==
    /\ \E m \in {0, 1}:
         /\ v' = [v EXCEPT ![self] = m]
         /\ UNCHANGED <<x, w, u>>
         /\ Record(<<[kind |-> "step", actor |-> "A", id |-> self, name |-> "Go"]>>, FALSE)

B_Go(self) ==
    /\ \E m \in {0, 1}:
         /\ x = 1
         /\ w' = [w EXCEPT ![self] = m]
         /\ UNCHANGED <<x, v, u>>
         /\ Record(<<[kind |-> "step", actor |-> "B", id |-> self, name |-> "Go"]>>, FALSE)

C_Go(self) ==
    /\ \E m \in {0, 1}:
         /\ \E n \in {0, 1}:
              /\ m # n
              /\ u' = [u EXCEPT ![self] = m]
              /\ UNCHANGED <<x, v, w>>
              /\ Record(<<[kind |-> "step", actor |-> "C", id |-> self, name |-> "Go"]>>, FALSE)

Off(self) ==
    /\ \E m \in {0, 1}:
         /\ \E n \in {0, 1}:
              /\ m # n
              /\ u' = [u EXCEPT ![self] = m]
              /\ UNCHANGED <<x, v, w>>
              /\ Record(<<[kind |-> "step", actor |-> "C", id |-> self, name |-> "Off"]>>, FALSE)

Next ==
    \/ Go
    \/ \E self \in A: A_Go(self)
    \/ \E self \in B: B_Go(self)
    \/ \E self \in C: C_Go(self)
    \/ \E self \in C: Off(self)

Spec == Init /\ [][Next]_vars

\* each has its own
each_has_its_own == \A b \in B: Can_B_Go(b) = (x = 1) /\ Can_B_Go_2(b, 1) = (x = 1)

\* any copy
any_copy == (\E c \in A: Can_A_Go(c, 0)) /\ (\E c \in B: Can_B_Go_2(c, 0)) = (x = 1) /\ Can_Go

\* the last step
the_last_step == \A b \in B: (\E e \in Elems(last.events): e.kind = "step" /\ e.name = "Go" /\ e.actor = "B" /\ e.id = b) => was_x = 1

\* the last step of an id
the_last_step_of_an_id == \A b \in B: (\E e \in Elems(last.events): e.kind = "step" /\ e.name = "Go" /\ e.actor = "B" /\ e.id = b) => ~(\E e \in Elems(last.events): e.kind = "step" /\ e.name = "Go" /\ e.actor = "A")

\* copies in a set
copies_in_a_set == \A c \in {1, 2}: Can_C_Off(c, 0, 1) /\ ~Can_C_Off(c, 1, 1)
=================================================================

---- same_action_names.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT each_has_its_own
INVARIANT any_copy
INVARIANT the_last_step
INVARIANT the_last_step_of_an_id
INVARIANT copies_in_a_set

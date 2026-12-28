-------------------- MODULE enabled_of_another_actor --------------------
\* Not their action
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

A == 1..2
B == 1..2

VARIABLES x, v, w, pc
vars == <<x, v, w, pc>>

Can_A_Go(self, n) ==
    /\ \E n_1 \in {0, 1}:
         /\ n_1 = n
go(k) == Can_A_Go(k, 1)
Can_A_Off(self, n) ==
    /\ \E n_1 \in {0, 1}:
         /\ n_1 = n
         /\ \E m \in {0, 1}:
              TRUE
off(k) == Can_A_Off(k, 1)
Can_A_Take(self, n) ==
    /\ \E n_1 \in {0, 1}:
         /\ n_1 = n
take(k) == Can_A_Take(k, 1)
Can_A_Take_2(self) ==
    /\ \E n \in {0, 1}:
         TRUE
any_take(k) == Can_A_Take_2(k)
go_2(k) == FALSE
off_2(k) == FALSE
take_2(k) == FALSE
Can_B_Take(self) ==
    /\ pc[self] = "Take"
any_take_2(k) == Can_B_Take(k)

TypeOK ==
    /\ x \in 0..1
    /\ v \in [A -> 0..1]
    /\ w \in [B -> 0..1]

Init ==
    /\ x = 0
    /\ v = [self \in A |-> 0]
    /\ w = [self \in B |-> 0]
    /\ pc = [self \in B |-> "start"]

A_Go(self) ==
    /\ \E n \in {0, 1}:
         /\ v' = [v EXCEPT ![self] = n]
         /\ UNCHANGED <<x, w, pc>>

A_Off(self) ==
    /\ \E n \in {0, 1}:
         /\ \E m \in {0, 1}:
              /\ v' = [v EXCEPT ![self] = n]
              /\ UNCHANGED <<x, w, pc>>

A_Take(self) ==
    /\ \E n \in {0, 1}:
         /\ v' = [v EXCEPT ![self] = n]
         /\ UNCHANGED <<x, w, pc>>

B_start(self) ==
    /\ pc[self] = "start"
    /\ x' = 1
    /\ pc' = [pc EXCEPT ![self] = "Take"]
    /\ UNCHANGED <<v, w>>

B_Take(self) ==
    /\ pc[self] = "Take"
    /\ x' = 0
    /\ pc' = [pc EXCEPT ![self] = "Done"]
    /\ UNCHANGED <<v, w>>

B_process(self) ==
    \/ B_start(self)
    \/ B_Take(self)

B_Go(self) ==
    /\ \E n \in {0, 1}:
         /\ \E m \in {0, 1}:
              /\ w' = [w EXCEPT ![self] = n]
              /\ UNCHANGED <<x, v, pc>>

B_Off(self) ==
    /\ \E n \in {0, 1}:
         /\ \E m \in 0..1:
              /\ w' = [w EXCEPT ![self] = n]
              /\ UNCHANGED <<x, v, pc>>

Next ==
    \/ \E self \in A: A_Go(self)
    \/ \E self \in A: A_Off(self)
    \/ \E self \in A: A_Take(self)
    \/ \E self \in B: B_process(self)
    \/ \E self \in B: B_Go(self)
    \/ \E self \in B: B_Off(self)

\* The run may stop here, so this is no deadlock.
Ended == \A c \in B: pc[c] = "Done"
Terminating == Ended /\ UNCHANGED vars

Spec == Init /\ [][Next \/ Terminating]_vars

\* their own
their_own == \A a \in A: go(a) /\ off(a) /\ take(a) /\ any_take(a)

\* more parameters
more_parameters == \A b \in B: ~go_2(b)

\* fewer parameters
fewer_parameters == \A b \in B: ~off_2(b)

\* a step of a process
a_step_of_a_process == \A b \in B: ~take_2(b)

\* no values
no_values == \A b \in B: any_take_2(b) = (pc[b] = "Take")
========================================================================

---- enabled_of_another_actor.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT their_own
INVARIANT more_parameters
INVARIANT fewer_parameters
INVARIANT a_step_of_a_process
INVARIANT no_values

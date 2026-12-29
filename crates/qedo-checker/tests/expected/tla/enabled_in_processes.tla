-------------------- MODULE enabled_in_processes --------------------
\* Asking around
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [type |-> 0]

CONSTANT none

A == 1..2
B == 1..2

VARIABLES a, got, P_pc, Q_pc, turn, net
vars == <<a, got, P_pc, Q_pc, turn, net>>

Can_Q_start ==
    /\ Q_pc = "start"
    /\ a = 0
Sends_Q_ends(Fits(_)) ==
    /\ Q_pc = "ends"
    /\ Len(net) < 1
    /\ Fits([kind |-> "send", actor |-> "Q", id |-> 1, channel |-> "net", msg |-> [type |-> "Ping", n |-> 1]])
Can_Q_take ==
    /\ Q_pc = "take"
    /\ net # <<>>
    /\ LET msg == Head(net)
       IN  /\ msg.type = "Pong"
Can_Q_ends ==
    /\ Q_pc = "ends"
    /\ Len(net) < 1
Can_B_W(self) ==
    /\ a > 0
free(b, a_1) == turn[a_1] /\ Can_B_W(b)
Can_A_V(self) ==
    /\ \E b \in B:
         /\ free(b, self)
         /\ Can_B_W(1)
         /\ Can_B_W(2)
Can_A_W(self) ==
    /\ \E b \in B:
         /\ turn[self] /\ Can_B_W(b)
         /\ (\A c \in B: Can_B_W(c))

TypeOK ==
    /\ a \in 0..2
    /\ got \in 0..2
    /\ turn \in [A -> BOOLEAN]
    /\ Len(net) <= 1 /\ net \in Seq([type: {"Ping"}, n: 0..1] \cup [type: {"Pong"}])

Init ==
    /\ a = 0
    /\ got = 0
    /\ P_pc = "start"
    /\ Q_pc = "start"
    /\ turn = [self \in A |-> TRUE]
    /\ net = <<>>

P_start ==
    /\ P_pc = "start"
    /\ Can_Q_start
    /\ Len(net) < 1
    /\ P_pc' = "wait"
    /\ net' = Append(net, [type |-> "Pong"])
    /\ UNCHANGED <<a, got, Q_pc, turn>>

P_wait ==
    /\ P_pc = "wait"
    /\ ~Sends_Q_ends(LAMBDA e: e.kind = "send" /\ e.actor = "Q" /\ e.id = 1)
    /\ a' = 1
    /\ P_pc' = "again"
    /\ UNCHANGED <<got, Q_pc, turn, net>>

P_again ==
    /\ P_pc = "again"
    /\ a' = (IF Can_Q_take THEN 0 ELSE 2)
    /\ P_pc' = "Done"
    /\ UNCHANGED <<got, Q_pc, turn, net>>

P_process ==
    \/ P_start
    \/ P_wait
    \/ P_again

Q_start ==
    /\ Q_pc = "start"
    /\ a = 0
    /\ a' = 1
    /\ Q_pc' = "take"
    /\ UNCHANGED <<got, P_pc, turn, net>>

Q_take ==
    /\ Q_pc = "take"
    /\ net # <<>>
    /\ LET msg == Head(net)
       IN  /\ msg.type = "Pong"
           /\ a' = 0
           /\ Q_pc' = "ends"
           /\ net' = Tail(net)
           /\ UNCHANGED <<got, P_pc, turn>>

Q_ends ==
    /\ Q_pc = "ends"
    /\ Len(net) < 1
    /\ a' = 1
    /\ Q_pc' = "Done"
    /\ net' = Append(net, [type |-> "Ping", n |-> 1])
    /\ UNCHANGED <<got, P_pc, turn>>

Q_process ==
    \/ Q_start
    \/ Q_take
    \/ Q_ends

On_Ping ==
    /\ net # <<>>
    /\ LET msg == Head(net)
       IN  /\ msg.type = "Ping"
           /\ got' = (IF Can_Q_ends THEN 2 ELSE msg.n)
           /\ net' = Tail(net)
           /\ UNCHANGED <<a, P_pc, Q_pc, turn>>

A_W(self) ==
    /\ \E b \in B:
         /\ turn[self] /\ Can_B_W(b)
         /\ (\A c \in B: Can_B_W(c))
         /\ turn' = [turn EXCEPT ![self] = FALSE]
         /\ UNCHANGED <<a, got, P_pc, Q_pc, net>>

V(self) ==
    /\ \E b \in B:
         /\ free(b, self)
         /\ Can_B_W(1)
         /\ Can_B_W(2)
         /\ turn' = [turn EXCEPT ![self] = FALSE]
         /\ UNCHANGED <<a, got, P_pc, Q_pc, net>>

B_W(self) ==
    /\ a > 0
    /\ a' = a
    /\ UNCHANGED <<got, P_pc, Q_pc, turn, net>>

Next ==
    \/ P_process
    \/ Q_process
    \/ On_Ping
    \/ \E self \in A: A_W(self)
    \/ \E self \in A: V(self)
    \/ \E self \in B: B_W(self)

\* The run may stop here, so this is no deadlock.
Ended == P_pc = "Done" /\ Q_pc = "Done"
Terminating == Ended /\ UNCHANGED vars

Spec == Init /\ [][Next \/ Terminating]_vars

\* a message comes
\* Possible if TLC finds this violated.
a_message_comes == TypeOK => ~(got = 1)

\* it was not asked
it_was_not_asked == ~(got = 2)

\* both see the same
both_see_the_same == \A k \in A: Can_A_V(k) = (turn[k] /\ a > 0)

\* any
any == \A k \in A: Can_A_W(k) = Can_A_V(k)
====================================================================

---- enabled_in_processes.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT it_was_not_asked
INVARIANT both_see_the_same
INVARIANT any

---- enabled_in_processes_a_message_comes.cfg: a message comes
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT a_message_comes

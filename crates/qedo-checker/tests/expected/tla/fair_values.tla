-------------------- MODULE fair_values --------------------
\* Fair values
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [type |-> 0, kind |-> 0, actor |-> 0, channel |-> 0]

CONSTANT none

Elems(seq) == UNION {{s[i]: i \in DOMAIN s}: s \in {seq}}
Kid == 1..2

VARIABLES held, lamp, n, net, last
vars == <<held, lamp, n, net, last>>

\* What a step has to change to count for a `fair` line.
model == <<held, lamp, n, net>>

free(c) == held[c] = 0

TypeOK ==
    /\ held \in [1..2 -> 0..2]
    /\ lamp \in BOOLEAN
    /\ n \in [Kid -> 0..1]
    /\ Len(net) <= 1 /\ net \in Seq([type: {"Hi"}, n: 1..2])

Init ==
    /\ held = (2 :> 0) @@ (1 :> 0)
    /\ lamp = FALSE
    /\ n = [self \in Kid |-> 0]
    /\ net = <<>>
    /\ last = [events |-> <<>>, ended |-> FALSE]

\* What the rules need to know about the last step: its events, and
\* whether it was marked as progress.
Record(events, progress) ==
    /\ last' = [events |-> events, ended |-> FALSE]

Get ==
    /\ \E c \in {1, 2}:
         /\ \E n_1 \in {1, 2}:
              /\ held[c] = 0
              /\ held' = [held EXCEPT ![c] = n_1]
              /\ UNCHANGED <<lamp, n, net>>
              /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Get"]>>, FALSE)

Back ==
    /\ \E c \in {1, 2}:
         /\ \E n_1 \in {1, 2}:
              /\ held[c] = n_1
              /\ held' = [held EXCEPT ![c] = 0]
              /\ UNCHANGED <<lamp, n, net>>
              /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Back"]>>, FALSE)

Switch ==
    /\ lamp' = (~lamp)
    /\ UNCHANGED <<held, n, net>>
    /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Switch"]>>, FALSE)

Call(self) ==
    /\ \E k \in {1, 2}:
         /\ n' = [n EXCEPT ![self] = 1 - n[self]]
         /\ net' = (IF Len(net) < 1 THEN Append(net, [type |-> "Hi", n |-> k]) ELSE net)
         /\ UNCHANGED <<held, lamp>>
         /\ Record(<<[kind |-> "step", actor |-> "Kid", id |-> self, name |-> "Call"], [kind |-> "send", actor |-> "Kid", id |-> self, channel |-> "net", msg |-> [type |-> "Hi", n |-> k]]>>, FALSE)

Next ==
    \/ Get
    \/ Back
    \/ Switch
    \/ \E self \in Kid: Call(self)

\* The parts of steps that `fair` lines are about.

\* Part of Back.
Fair_Back ==
    /\ ~free(1)
    /\ \E c \in {x_ \in {1, 2}: x_ = 1}:
         /\ \E n_1 \in {x_ \in {1, 2}: x_ = held[1]}:
              /\ held[c] = n_1
              /\ held' = [held EXCEPT ![c] = 0]
              /\ UNCHANGED <<lamp, n, net>>
              /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Back"]>>, FALSE)

\* Part of Back.
Fair_Back_2 ==
    /\ ~free(2)
    /\ \E c \in {x_ \in {1, 2}: x_ = 2}:
         /\ \E n_1 \in {x_ \in {1, 2}: x_ = held[2]}:
              /\ held[c] = n_1
              /\ held' = [held EXCEPT ![c] = 0]
              /\ UNCHANGED <<lamp, n, net>>
              /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Back"]>>, FALSE)

\* Part of Get.
Fair_Get ==
    /\ lamp
    /\ \E c \in {x_ \in {1, 2}: x_ = 1}:
         /\ \E n_1 \in {1, 2}:
              /\ held[c] = 0
              /\ held' = [held EXCEPT ![c] = n_1]
              /\ UNCHANGED <<lamp, n, net>>
              /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Get"]>>, FALSE)

\* Part of Get.
Fair_Get_2 ==
    /\ \E c \in {x_ \in {1, 2}: x_ = 2}:
         /\ \E n_1 \in {x_ \in {1, 2}: x_ = 2}:
              /\ held[c] = 0
              /\ held' = [held EXCEPT ![c] = n_1]
              /\ UNCHANGED <<lamp, n, net>>
              /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Get"]>>, FALSE)

\* Part of Back.
Fair_Back_3 ==
    /\ lamp
    /\ \E c \in {x_ \in {1, 2}: x_ = 1}:
         /\ \E n_1 \in {x_ \in {1, 2}: x_ = 2}:
              /\ held[c] = n_1
              /\ held' = [held EXCEPT ![c] = 0]
              /\ UNCHANGED <<lamp, n, net>>
              /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Back"]>>, FALSE)

\* Part of Back.
Fair_Back_4 ==
    /\ lamp
    /\ \E c \in {x_ \in {1, 2}: x_ = 2}:
         /\ \E n_1 \in {x_ \in {1, 2}: x_ = 1}:
              /\ held[c] = n_1
              /\ held' = [held EXCEPT ![c] = 0]
              /\ UNCHANGED <<lamp, n, net>>
              /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Back"]>>, FALSE)

\* Part of Call.
Fair_Call(self) ==
    /\ \E k \in {x_ \in {1, 2}: x_ = 1}:
         /\ n' = [n EXCEPT ![self] = 1 - n[self]]
         /\ net' = (IF Len(net) < 1 THEN Append(net, [type |-> "Hi", n |-> k]) ELSE net)
         /\ UNCHANGED <<held, lamp>>
         /\ Record(<<[kind |-> "step", actor |-> "Kid", id |-> self, name |-> "Call"], [kind |-> "send", actor |-> "Kid", id |-> self, channel |-> "net", msg |-> [type |-> "Hi", n |-> k]]>>, FALSE)

\* Part of Call.
Kid_Fair_Call(self) ==
    /\ \E k \in {x_ \in {1, 2}: x_ = 2}:
         /\ n' = [n EXCEPT ![self] = 1 - n[self]]
         /\ net' = (IF Len(net) < 1 THEN Append(net, [type |-> "Hi", n |-> k]) ELSE net)
         /\ UNCHANGED <<held, lamp>>
         /\ Record(<<[kind |-> "step", actor |-> "Kid", id |-> self, name |-> "Call"], [kind |-> "send", actor |-> "Kid", id |-> self, channel |-> "net", msg |-> [type |-> "Hi", n |-> k]]>>, FALSE)

\* A run may stop where none of these is possible.
FairStep ==
    \/ <<Fair_Back>>_model
    \/ <<Fair_Back_2>>_model
    \/ <<Fair_Get \/ Fair_Get_2>>_model
    \/ <<Switch>>_model
    \/ <<Fair_Back_3 \/ Fair_Back_4>>_model
    \/ <<Fair_Call(1)>>_model
    \/ <<Kid_Fair_Call(2)>>_model

\* A run that has stopped where more was possible is no deadlock.
Stopped == last.ended /\ ENABLED Next /\ UNCHANGED vars

\* When a run ends, there is no last step any more.
Finish ==
    /\ ~last.ended
    /\ ~ENABLED FairStep
    /\ last' = [events |-> <<>>, ended |-> TRUE]
    /\ UNCHANGED <<held, lamp, n, net>>

Fairness ==
    /\ WF_model(Fair_Back)
    /\ WF_model(Fair_Back_2)
    /\ SF_model(Fair_Get \/ Fair_Get_2)
    /\ WF_model(Switch)
    /\ WF_model(Fair_Back_3 \/ Fair_Back_4)
    /\ WF_model(Fair_Call(1))
    /\ WF_model(Kid_Fair_Call(2))
    /\ (WF_vars(Finish) \/ []<><<Next>>_vars \/ []<>(ENABLED (Get /\ UNCHANGED vars)) \/ []<>(ENABLED (Back /\ UNCHANGED vars)) \/ []<>(ENABLED (Switch /\ UNCHANGED vars)) \/ []<>(ENABLED ((\E self \in Kid: Call(self)) /\ UNCHANGED vars)))

Spec == Init /\ [][(~last.ended /\ Next) \/ Stopped \/ Finish]_vars /\ Fairness

\* everything comes back
everything_comes_back ==
    /\ (held[1] > 0 ~> held[1] = 0)
    /\ (held[2] > 0 ~> held[2] = 0)

\* somebody gets one
somebody_gets_one == [](<>(held[1] > 0 \/ held[2] > 0))

\* client 1 gets one
client_1_gets_one == <>(held[1] > 0)

\* kid 1 calls with 1
kid_1_calls_with_1 == [](<>(\E e \in Elems(last.events): e.kind = "send" /\ e.actor = "Kid" /\ e.id = 1 /\ e.msg.type = "Hi" /\ e.msg.n = 1))

\* kid 1 calls with 2
kid_1_calls_with_2 == [](<>(\E e \in Elems(last.events): e.kind = "send" /\ e.actor = "Kid" /\ e.id = 1 /\ e.msg.type = "Hi" /\ e.msg.n = 2))

\* kid 2 goes on
kid_2_goes_on == [](<>(n[2] = 1))
===========================================================

---- fair_values.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
PROPERTY everything_comes_back
PROPERTY somebody_gets_one
PROPERTY client_1_gets_one
PROPERTY kid_1_calls_with_1
PROPERTY kid_1_calls_with_2
PROPERTY kid_2_goes_on

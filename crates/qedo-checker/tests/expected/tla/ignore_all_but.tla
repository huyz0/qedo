-------------------- MODULE ignore_all_but --------------------
\* Ignore all but
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [type |-> 0]

CONSTANT none

Min(set) ==
    CHOOSE x \in {CHOOSE m \in S: \A n \in S: m <= n: S \in {set}}: TRUE
Kid == 1..2

VARIABLES jar, baked, eaten, pc, door
vars == <<jar, baked, eaten, pc, door>>

TypeOK ==
    /\ jar \in 0..2
    /\ baked \in 0..20
    /\ eaten \in [Kid -> 0..20]
    /\ Len(door) <= 1 /\ door \in Seq([type: {"Ask"}, who: Kid])

Init ==
    /\ jar = 2
    /\ baked = 0
    /\ eaten = [self \in Kid |-> 0]
    /\ pc = "start"
    /\ door = <<>>

Eat(self) ==
    /\ jar > 0 /\ eaten[self] < 20
    /\ jar' = jar - 1
    /\ eaten' = [eaten EXCEPT ![self] = eaten[self] + 1]
    /\ UNCHANGED <<baked, pc, door>>

Knock(self) ==
    /\ jar = 0
    /\ Len(door) < 1
    /\ door' = Append(door, [type |-> "Ask", who |-> self])
    /\ UNCHANGED <<jar, baked, eaten, pc>>

Oven_start ==
    /\ pc = "start"
    /\ door # <<>>
    /\ LET msg == Head(door)
       IN  /\ msg.type = "Ask"
           /\ pc' = "bake"
           /\ door' = Tail(door)
           /\ UNCHANGED <<jar, baked, eaten>>

Oven_bake ==
    /\ pc = "bake"
    /\ jar' = 2
    /\ baked' = Min({baked + 1, 20})
    /\ pc' = "start"
    /\ UNCHANGED <<eaten, door>>

Oven_process ==
    \/ Oven_start
    \/ Oven_bake

Next ==
    \/ \E self \in Kid: Eat(self)
    \/ \E self \in Kid: Knock(self)
    \/ Oven_process

\* The run may stop here, so this is no deadlock.
Ended == pc = "Done"
Terminating == Ended /\ UNCHANGED vars

Spec == Init /\ [][Next \/ Terminating]_vars

View == <<<<jar, [x \in Kid |-> eaten[x] % 2]>>, pc, door>>

\* not too many
not_too_many == jar <= 2

\* warm
\* Possible if TLC finds this violated.
warm == TypeOK => ~(jar = 0 /\ pc = "bake")

\* wrong
wrong == eaten[1] < 2
==============================================================

---- ignore_all_but.cfg
SPECIFICATION Spec
CONSTANT none = none
VIEW View
INVARIANT TypeOK
INVARIANT not_too_many
INVARIANT wrong

---- ignore_all_but_warm.cfg: warm
SPECIFICATION Spec
CONSTANT none = none
VIEW View
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT warm

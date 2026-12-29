-------------------- MODULE match_in_constant --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [type |-> 0]

CONSTANT none

VARIABLES held, got
vars == <<held, got>>

TypeOK ==
    /\ held \in {none, [type |-> "Stop"], [type |-> "Ping", n |-> 1]}
    /\ got \in 0..1

Init ==
    /\ held = none
    /\ got = 0

Take ==
    /\ \E m \in {none, [type |-> "Stop"], [type |-> "Ping", n |-> 1]}:
         /\ held' = m
         /\ UNCHANGED got

Look ==
    /\ got' = (IF held # none /\ held.type = "Ping" THEN held.n ELSE IF TRUE THEN 0 ELSE got)
    /\ UNCHANGED held

Next ==
    \/ Take
    \/ Look

Spec == Init /\ [][Next]_vars

\* got
\* Possible if TLC finds this violated.
got_2 == TypeOK => ~(got = 1)
=================================================================

---- match_in_constant.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK

---- match_in_constant_got_2.cfg: got
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT got_2

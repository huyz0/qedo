-------------------- MODULE name_only_in_a_case --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [type |-> 0, kind |-> 0, actor |-> 0, channel |-> 0]

CONSTANT none, red, blue

VARIABLES x, m, y, g__monitor_
vars == <<x, m, y, g__monitor_>>

TypeOK ==
    /\ x \in {red, blue} \cup (0..1)
    /\ m \in {red, blue} \cup ([type: {"Go"}, c: {red, blue} \cup (0..1)] \cup [type: {"Stop"}])
    /\ y \in 0..2
    /\ g__monitor_ \in 0..1

Init ==
    /\ x = 0
    /\ m = red
    /\ y = 0
    /\ g__monitor_ = 0

One ==
    /\ LET event == [kind |-> "step", actor |-> none, id |-> none, name |-> "One"]
           test == event.kind = "step" /\ event.name = "Set" /\ event.actor = none
       IN  /\ y' = (IF FALSE THEN 1 ELSE IF Head(<<x, 0>>) = blue THEN 0 ELSE IF TRUE THEN 2 ELSE y)
           /\ g__monitor_' = (IF test THEN IF FALSE THEN 1 ELSE IF TRUE THEN 0 ELSE g__monitor_ ELSE g__monitor_)
           /\ UNCHANGED <<x, m>>

Two ==
    /\ LET test == Head(<<m, red>>) \notin {red, blue} /\ Head(<<m, red>>).type = "Go" /\ FALSE
           test_1 == Head(<<m, red>>) \notin {red, blue} /\ Head(<<m, red>>).type = "Go" /\ Head(<<m, red>>).c = red
           event == [kind |-> "step", actor |-> none, id |-> none, name |-> "Two"]
           test_2 == event.kind = "step" /\ event.name = "Set" /\ event.actor = none
       IN  /\ y' = (IF test THEN 1 ELSE IF test_1 THEN 0 ELSE IF TRUE THEN 2 ELSE y)
           /\ g__monitor_' = (IF test_2 THEN IF FALSE THEN 1 ELSE IF TRUE THEN 0 ELSE g__monitor_ ELSE g__monitor_)
           /\ UNCHANGED <<x, m>>

Set ==
    /\ \E c \in {0, 1, red, blue}:
         /\ \E n \in {red, blue, [type |-> "Stop"], [type |-> "Go", c |-> 0], [type |-> "Go", c |-> 1], [type |-> "Go", c |-> red], [type |-> "Go", c |-> blue]}:
              /\ LET event == [kind |-> "step", actor |-> none, id |-> none, name |-> "Set"]
                     test == event.kind = "step" /\ event.name = "Set" /\ event.actor = none
                 IN  /\ x' = c
                     /\ m' = n
                     /\ g__monitor_' = (IF test THEN IF FALSE THEN 1 ELSE IF TRUE THEN 0 ELSE g__monitor_ ELSE g__monitor_)
                     /\ UNCHANGED y

Next ==
    \/ One
    \/ Two
    \/ Set

Spec == Init /\ [][Next]_vars

\* gold: assertion
gold_assertion == g__monitor_ = 0

\* never
never == y # 1

\* blue
blue_2 == ~(y = 0 /\ x = blue)
===================================================================

---- name_only_in_a_case.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTANT red = red
CONSTANT blue = blue
INVARIANT TypeOK
INVARIANT gold_assertion
INVARIANT never
INVARIANT blue_2

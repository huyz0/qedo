-------------------- MODULE step_limits_all_but --------------------
\* Shop
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [kind |-> 0, actor |-> 0, channel |-> 0]

CONSTANT none

Elems(seq) == UNION {{s[i]: i \in DOMAIN s}: s \in {seq}}

VARIABLES jar, eaten, open, last
vars == <<jar, eaten, open, last>>

TypeOK ==
    /\ jar \in 0..4
    /\ eaten \in 0..9
    /\ open \in BOOLEAN

Init ==
    /\ jar = 0
    /\ eaten = 0
    /\ open = TRUE
    /\ last = [events |-> <<>>]

\* What the rules need to know about the last step: its events, and
\* whether it was marked as progress.
Record(events, progress) ==
    /\ last' = [events |-> events]

Bake ==
    /\ \E n \in {1, 2}:
         /\ open /\ jar + n <= 4
         /\ jar' = jar + n
         /\ UNCHANGED <<eaten, open>>
         /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Bake"]>>, FALSE)

Eat ==
    /\ jar > 0 /\ eaten < 9
    /\ jar' = jar - 1
    /\ eaten' = eaten + 1
    /\ UNCHANGED open
    /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Eat"]>>, FALSE)

Lose ==
    /\ jar > 0
    /\ eaten' = 0
    /\ UNCHANGED <<jar, open>>
    /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Lose"]>>, FALSE)

Close ==
    /\ open' = FALSE
    /\ UNCHANGED <<jar, eaten>>
    /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Close"]>>, FALSE)

Next ==
    \/ Bake
    \/ Eat
    \/ Lose
    \/ Close

Spec == Init /\ [][Next]_vars

\* Nothing is followed after another step.
Within == UNCHANGED <<<<jar, open>>>> \/ ((((jar' <= jar + 1 /\ eaten' = eaten) \/ (\E e \in Elems(last'.events): e.kind = "step" /\ e.name = "Eat" /\ e.actor = none)) /\ vars = vars))

View == <<<<jar, open>>, last>>

\* two at once are seen
\* Possible if TLC finds this violated.
two_at_once_are_seen == TypeOK => ~(jar = 2 /\ open)

\* the jar gets full
\* Possible if TLC finds this violated.
the_jar_gets_full == TypeOK => ~(jar = 4)

\* nothing is baked behind closed doors
nothing_is_baked_behind_closed_doors == (\E e \in Elems(last.events): e.kind = "step" /\ e.name = "Bake" /\ e.actor = none) => open
===================================================================

---- step_limits_all_but.cfg
SPECIFICATION Spec
CONSTANT none = none
ACTION_CONSTRAINT Within
VIEW View
CHECK_DEADLOCK FALSE
INVARIANT TypeOK
INVARIANT nothing_is_baked_behind_closed_doors

---- step_limits_all_but_two_at_once_are_seen.cfg: two at once are seen
SPECIFICATION Spec
CONSTANT none = none
ACTION_CONSTRAINT Within
VIEW View
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT two_at_once_are_seen

---- step_limits_all_but_the_jar_gets_full.cfg: the jar gets full
SPECIFICATION Spec
CONSTANT none = none
ACTION_CONSTRAINT Within
VIEW View
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT the_jar_gets_full

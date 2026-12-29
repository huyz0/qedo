-------------------- MODULE step_limits --------------------
\* Shop
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [kind |-> 0, actor |-> 0, channel |-> 0]

CONSTANT none

Elems(seq) == UNION {{s[i]: i \in DOMAIN s}: s \in {seq}}

VARIABLES jar, eaten, open, last, matched
vars == <<jar, eaten, open, last, matched>>

TypeOK ==
    /\ jar \in 0..4
    /\ eaten \in 0..9
    /\ open \in BOOLEAN

Init ==
    /\ jar = 0
    /\ eaten = 0
    /\ open = TRUE
    /\ last = [events |-> <<>>, ended |-> FALSE]
    /\ matched = (IF jar = 0 /\ jar = 2 THEN {1} ELSE {})

\* What the rules need to know about the last step: its events, and
\* whether it was marked as progress.
Record(events, progress) ==
    /\ last' = [events |-> events, ended |-> FALSE]
    /\ matched' = (IF jar = 0 /\ jar' = 2 THEN {1} ELSE {}) \cup (IF 1 \in matched /\ (\E e \in Elems(events): e.kind = "step" /\ e.name = "Eat" /\ e.actor = none) THEN {2} ELSE {}) \cup (matched \cap {1})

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

Close ==
    /\ open' = FALSE
    /\ UNCHANGED <<jar, eaten>>
    /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Close"]>>, FALSE)

Next ==
    \/ Bake
    \/ Eat
    \/ Close

\* When a run ends, there is no last step any more.
Finish ==
    /\ ~last.ended
    /\ ~ENABLED Next
    /\ last' = [events |-> <<>>, ended |-> TRUE]
    /\ UNCHANGED <<jar, eaten, open, matched>>

\* A step that would change nothing counts as taken.
Fairness ==
    /\ WF_vars(Bake /\ ~ENABLED (Bake /\ UNCHANGED vars))
    /\ WF_vars(Eat)
    /\ WF_vars(Close /\ ~ENABLED (Close /\ UNCHANGED vars))
    /\ WF_vars(Finish)

Spec == Init /\ [][Next \/ Finish]_vars /\ Fairness

Explored == jar < 4 /\ eaten < 2

\* Nothing is followed after another step.
Within == UNCHANGED <<jar, eaten, open>> \/ ((jar' <= jar + 1 /\ vars = vars) /\ ~((\E e \in Elems(last'.events): e.kind = "step" /\ e.name = "Close" /\ e.actor = none) /\ jar' > 1))

\* two at once are seen
\* Possible if TLC finds this violated.
two_at_once_are_seen == TypeOK => ~(jar = 2 /\ eaten = 0)

\* the jar gets full
\* Possible if TLC finds this violated.
the_jar_gets_full == TypeOK => ~(jar = 4)

\* nothing after two at once
nothing_after_two_at_once == 2 \notin matched

\* nothing is baked behind closed doors
nothing_is_baked_behind_closed_doors == last.ended \/ ((\E e \in Elems(last.events): e.kind = "step" /\ e.name = "Bake" /\ e.actor = none) => open)

\* all is eaten in the end
all_is_eaten_in_the_end == <>(jar = 0)
===========================================================

---- step_limits.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTRAINT Explored
ACTION_CONSTRAINT Within
CHECK_DEADLOCK FALSE
INVARIANT TypeOK
INVARIANT nothing_after_two_at_once
INVARIANT nothing_is_baked_behind_closed_doors
PROPERTY all_is_eaten_in_the_end

---- step_limits_two_at_once_are_seen.cfg: two at once are seen
SPECIFICATION Spec
CONSTANT none = none
CONSTRAINT Explored
ACTION_CONSTRAINT Within
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT two_at_once_are_seen

---- step_limits_the_jar_gets_full.cfg: the jar gets full
SPECIFICATION Spec
CONSTANT none = none
CONSTRAINT Explored
ACTION_CONSTRAINT Within
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT the_jar_gets_full

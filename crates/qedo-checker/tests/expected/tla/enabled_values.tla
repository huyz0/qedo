-------------------- MODULE enabled_values --------------------
\* Can it happen with these?
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [type |-> 0, kind |-> 0, actor |-> 0, channel |-> 0]

CONSTANT none

Elems(seq) == UNION {{s[i]: i \in DOMAIN s}: s \in {seq}}
Kid == {"ana", "ben"}

VARIABLES held, next, guest, eaten, last, was_next, was_eaten
vars == <<held, next, guest, eaten, last, was_next, was_eaten>>

Can_Clear ==
    /\ next # none
Can_Take(n, much) ==
    /\ \E n_1 \in {"ana", "ben"}:
         /\ n_1 = n
         /\ \E much_1 \in {1, 2}:
              /\ much_1 = much
              /\ held[n_1] = 0
              /\ (much_1 < 2 \/ n_1 = "ben") = TRUE
Can_Take_2(n) ==
    /\ \E n_1 \in {"ana", "ben"}:
         /\ n_1 = n
         /\ \E much \in {1, 2}:
              /\ held[n_1] = 0
              /\ (much < 2 \/ n_1 = "ben") = TRUE
free(n) == Can_Take_2(n)
Can_Take_3 ==
    /\ \E n \in {"ana", "ben"}:
         /\ \E much \in {1, 2}:
              /\ held[n] = 0
              /\ (much < 2 \/ n = "ben") = TRUE
Can_Kid_Eat(self, n) ==
    /\ \E n_1 \in {1, 2}:
         /\ n_1 = n
         /\ \E fast \in {FALSE, TRUE}:
              /\ eaten[self] + n_1 <= 2
              /\ (fast => n_1 = 1)
              /\ (eaten[self] + n_1) \in 0..2
Can_Kid_Eat_2(self, n, fast) ==
    /\ \E n_1 \in {1, 2}:
         /\ n_1 = n
         /\ \E fast_1 \in {FALSE, TRUE}:
              /\ fast_1 = fast
              /\ eaten[self] + n_1 <= 2
              /\ (fast_1 => n_1 = 1)
              /\ (eaten[self] + n_1) \in 0..2
Can_Give(k) ==
    /\ \E k_1 \in {none, "ana", "ben"}:
         /\ k_1 = k
         /\ \E all_ \in {FALSE, TRUE}:
              /\ k_1 # none
              /\ held[k_1] > 0
              /\ k_1 \in DOMAIN held
              /\ (LET now == IF all_ THEN 0 ELSE held[k_1] - 1 IN now = now)
              /\ (IF all_ THEN 0 ELSE held[k_1] - 1) \in 0..2
Can_Give_2(k, all_) ==
    /\ \E k_1 \in {none, "ana", "ben"}:
         /\ k_1 = k
         /\ \E all__1 \in {FALSE, TRUE}:
              /\ all__1 = all_
              /\ k_1 # none
              /\ held[k_1] > 0
              /\ k_1 \in DOMAIN held
              /\ (LET now == IF all__1 THEN 0 ELSE held[k_1] - 1 IN now = now)
              /\ (IF all__1 THEN 0 ELSE held[k_1] - 1) \in 0..2
Can_Next(who_1) ==
    /\ \E who_2 \in {{}, {"ana"}, {"ana", "ben"}, {"ben"}}:
         /\ who_2 = who_1
         /\ \E n \in who_2:
              /\ n # next
Can_Say(ask) ==
    /\ \E ask_1 \in {[type |-> "Stop"], [type |-> "Of", who |-> "ana"], [type |-> "Of", who |-> "ben"]}:
         /\ ask_1 = ask
         /\ (ask_1 = [type |-> "Stop"] \/ ask_1 = [type |-> "Of", who |-> "ana"]) = TRUE
Was_Can_Kid_Eat(self) ==
    /\ \E n \in {1, 2}:
         /\ \E fast \in {FALSE, TRUE}:
              /\ was_eaten[self] + n <= 2
              /\ (fast => n = 1)
              /\ (was_eaten[self] + n) \in 0..2
Was_Can_Next(who_1) ==
    /\ \E who_2 \in {{}, {"ana"}, {"ana", "ben"}, {"ben"}}:
         /\ who_2 = who_1
         /\ \E n \in who_2:
              /\ n # was_next

TypeOK ==
    /\ held \in [{"ana", "ben"} -> 0..2]
    /\ next \in {"ana", "ben"} \cup {none}
    /\ guest \in Kid \cup {none}
    /\ eaten \in [Kid -> 0..2]

Init ==
    /\ held = [x \in {"ana", "ben"} |-> 0]
    /\ next = none
    /\ guest = none
    /\ eaten = [self \in Kid |-> 0]
    /\ last = [events |-> <<>>, ended |-> FALSE]
    /\ was_next = next
    /\ was_eaten = eaten

\* What the rules need to know about the last step: its events, and
\* whether it was marked as progress.
Record(events, progress) ==
    /\ last' = [events |-> events, ended |-> FALSE]
    /\ was_next' = next
    /\ was_eaten' = eaten

Take ==
    /\ \E n \in {"ana", "ben"}:
         /\ \E much \in {1, 2}:
              /\ held[n] = 0
              /\ (Assert(much < 2 \/ n = "ben", "too much")) = TRUE
              /\ held' = [held EXCEPT ![n] = much]
              /\ UNCHANGED <<next, guest, eaten>>
              /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Take"]>>, FALSE)

Give ==
    /\ \E k \in {none, "ana", "ben"}:
         /\ \E all_ \in {FALSE, TRUE}:
              /\ k # none
              /\ held[k] > 0
              /\ Assert(k \in DOMAIN held, "held has no such place")
              /\ held' = [held EXCEPT ![k] = IF all_ THEN 0 ELSE held[k] - 1]
              /\ UNCHANGED <<next, guest, eaten>>
              /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Give"]>>, FALSE)

Next_2 ==
    /\ \E who \in {{}, {"ana"}, {"ana", "ben"}, {"ben"}}:
         /\ \E n \in who:
              /\ n # next
              /\ next' = n
              /\ UNCHANGED <<held, guest, eaten>>
              /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Next"]>>, FALSE)

Clear ==
    /\ next # none
    /\ next' = none
    /\ UNCHANGED <<held, guest, eaten>>
    /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Clear"]>>, FALSE)

Invite ==
    /\ \E k \in {none, "ana", "ben"}:
         /\ guest' = k
         /\ UNCHANGED <<held, next, eaten>>
         /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Invite"]>>, FALSE)

Say ==
    /\ \E ask \in {[type |-> "Stop"], [type |-> "Of", who |-> "ana"], [type |-> "Of", who |-> "ben"]}:
         /\ (ask = [type |-> "Stop"] \/ ask = [type |-> "Of", who |-> "ana"]) = TRUE
         /\ next' = none
         /\ UNCHANGED <<held, guest, eaten>>
         /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Say"]>>, FALSE)

Eat(self) ==
    /\ \E n \in {1, 2}:
         /\ \E fast \in {FALSE, TRUE}:
              /\ eaten[self] + n <= 2
              /\ (fast => n = 1)
              /\ eaten' = [eaten EXCEPT ![self] = eaten[self] + n]
              /\ UNCHANGED <<held, next, guest>>
              /\ Record(<<[kind |-> "step", actor |-> "Kid", id |-> self, name |-> "Eat"]>>, FALSE)

Next ==
    \/ Take
    \/ Give
    \/ Next_2
    \/ Clear
    \/ Invite
    \/ Say
    \/ \E self \in Kid: Eat(self)

\* When a run ends, there is no last step any more.
Finish ==
    /\ ~last.ended
    /\ ~ENABLED Next
    /\ last' = [events |-> <<>>, ended |-> TRUE]
    /\ was_next' = next
    /\ was_eaten' = eaten
    /\ UNCHANGED <<held, next, guest, eaten>>

\* A step that would change nothing counts as taken.
Fairness ==
    /\ WF_vars(Take /\ ~ENABLED (Take /\ UNCHANGED vars))
    /\ WF_vars(Give /\ ~ENABLED (Give /\ UNCHANGED vars))
    /\ WF_vars(Next_2 /\ ~ENABLED (Next_2 /\ UNCHANGED vars))
    /\ WF_vars(Clear /\ ~ENABLED (Clear /\ UNCHANGED vars))
    /\ WF_vars(Invite /\ ~ENABLED (Invite /\ UNCHANGED vars))
    /\ WF_vars(Say /\ ~ENABLED (Say /\ UNCHANGED vars))
    /\ \A self \in Kid: WF_vars(Eat(self) /\ ~ENABLED (Eat(self) /\ UNCHANGED vars))
    /\ WF_vars(Finish)

Spec == Init /\ [][Next \/ Finish]_vars /\ Fairness

\* empty brackets
empty_brackets == Can_Clear = (next # none)

\* one value
one_value == \A n \in {"ana", "ben"}: Can_Take(n, 1) = (held[n] = 0)

\* any value
any_value == \A n \in {"ana", "ben"}: free(n) = (held[n] = 0) /\ Can_Take_3 = Can_Take_3

\* a step that goes wrong does not count
a_step_that_goes_wrong_does_not_count == ~Can_Take("ana", 2)

\* a value that it never has
a_value_that_it_never_has == \A i \in 0..5: Can_Take("ben", i) => i \in 1..2

\* of each copy
of_each_copy == \A k \in Kid: Can_Kid_Eat(k, 2) = (eaten[k] = 0)

\* of any copy
of_any_copy == (\E c \in Kid: Can_Kid_Eat(c, 1)) = (\E k \in Kid: eaten[k] < 2)

\* both values
both_values == ~Can_Kid_Eat_2("ana", 2, TRUE)

\* a copy is its name
a_copy_is_its_name == \A k \in Kid: Can_Take(k, 1) = (\E v \in {k}: Can_Take(v, 1))

\* a name is its copy
a_name_is_its_copy == \A n \in {"ana", "ben"}: Can_Give(n) = (held[n] > 0)

\* none
none_2 == ~Can_Give_2(none, TRUE)

\* maybe none
maybe_none == next = none \/ Can_Give(next) = (held[next] > 0)

\* a copy, or none
a_copy_or_none == guest = none \/ (\E c \in Kid: Can_Kid_Eat_2(c, 2, FALSE) /\ c = guest) = (eaten[guest] = 0)

\* a copy, but none
a_copy_but_none == (\E c \in Kid: Can_Kid_Eat(c, 1) /\ c = guest) = (eaten[guest] < 2)

\* a set
a_set == Can_Next({"ana"}) = (next # "ana") /\ ~Can_Next({})

\* a variant
a_variant == (\E v \in {[type |-> "Of", who |-> "ana"]}: Can_Say(v)) /\ ~(\E v \in {[type |-> "Of", who |-> "ben"]}: Can_Say(v)) /\ Can_Say([type |-> "Stop"])

\* before the step
before_the_step == last.ended \/ ((\E e \in Elems(last.events): e.kind = "step" /\ e.name = "Eat" /\ e.actor = "Kid" /\ e.id = "ana") => Was_Can_Kid_Eat("ana"))

\* before, with a value of now
before_with_a_value_of_now == last.ended \/ ((\E e \in Elems(last.events): e.kind = "step" /\ e.name = "Next" /\ e.actor = none) => Was_Can_Next({"ana", "ben"}))

\* for each
for_each ==
    /\ [](<>((Can_Take_2("ana") \/ Can_Give("ana")) = TRUE /\ vars = vars))
    /\ [](<>((Can_Take_2("ben") \/ Can_Give("ben")) = TRUE /\ vars = vars))

\* it can happen
\* Possible if TLC finds this violated.
it_can_happen == TypeOK => ~(Can_Take_2("ana") /\ ~Can_Take_2("ben"))

\* a wrong rule
a_wrong_rule == Can_Take("ana", 1)
==============================================================

---- enabled_values.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT empty_brackets
INVARIANT one_value
INVARIANT any_value
INVARIANT a_step_that_goes_wrong_does_not_count
INVARIANT a_value_that_it_never_has
INVARIANT of_each_copy
INVARIANT of_any_copy
INVARIANT both_values
INVARIANT a_copy_is_its_name
INVARIANT a_name_is_its_copy
INVARIANT none_2
INVARIANT maybe_none
INVARIANT a_copy_or_none
INVARIANT a_copy_but_none
INVARIANT a_set
INVARIANT a_variant
INVARIANT before_the_step
INVARIANT before_with_a_value_of_now
INVARIANT a_wrong_rule
PROPERTY for_each

---- enabled_values_it_can_happen.cfg: it can happen
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT it_can_happen

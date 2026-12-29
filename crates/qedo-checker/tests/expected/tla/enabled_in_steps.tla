-------------------- MODULE enabled_in_steps --------------------
\* Lifts
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [kind |-> 0, actor |-> 0, channel |-> 0]

CONSTANT none

Elems(seq) == UNION {{s[i]: i \in DOMAIN s}: s \in {seq}}
Lift == 1..2

VARIABLES floor, open, walked, full, last, was_floor, was_open, was_full
vars == <<floor, open, walked, full, last, was_floor, was_open, was_full>>

Can_Lift_Enter(self, n) ==
    /\ \E n_1 \in {1, 2}:
         /\ n_1 = n
         /\ ~full[self] /\ open[n_1]
free(n) == \E lift \in Lift: Can_Lift_Enter(lift, n)
Can_Lift_Enter_2(self) ==
    /\ \E n \in {1, 2}:
         /\ ~full[self] /\ open[n]
Was_Can_Lift_Enter(self, n) ==
    /\ \E n_1 \in {1, 2}:
         /\ n_1 = n
         /\ ~was_full[self] /\ was_open[n_1]
Can_Lift_Open(self) ==
    /\ (~Can_Lift_Enter_2(self) /\ ~(\E c \in Lift: Can_Lift_Enter(c, 2))) = TRUE

TypeOK ==
    /\ floor \in 0..2
    /\ open \in [1..2 -> BOOLEAN]
    /\ walked \in BOOLEAN
    /\ full \in [Lift -> BOOLEAN]

Init ==
    /\ floor = 0
    /\ open = (2 :> TRUE) @@ (1 :> FALSE)
    /\ walked = FALSE
    /\ full = [self \in Lift |-> FALSE]
    /\ last = [events |-> <<>>]
    /\ was_floor = floor
    /\ was_open = open
    /\ was_full = full

\* What the rules need to know about the last step: its events, and
\* whether it was marked as progress.
Record(events, progress) ==
    /\ last' = [events |-> events]
    /\ was_floor' = floor
    /\ was_open' = open
    /\ was_full' = full

Walk ==
    /\ \E n \in {1, 2}:
         /\ n # floor /\ ~free(n)
         /\ floor' = n
         /\ walked' = TRUE
         /\ UNCHANGED <<open, full>>
         /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Walk"]>>, FALSE)

Swap ==
    /\ LET test == free(2) /\ Can_Lift_Enter(1, 2)
           test_1 == free(1)
       IN  /\ floor' = (IF test THEN 0 ELSE floor)
           /\ open' = [open EXCEPT ![1] = open[2], ![2] = FALSE]
           /\ walked' = (IF test_1 THEN FALSE ELSE walked)
           /\ UNCHANGED full
           /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Swap"]>>, FALSE)

Enter(self) ==
    /\ \E n \in {1, 2}:
         /\ ~full[self] /\ open[n]
         /\ full' = [full EXCEPT ![self] = TRUE]
         /\ UNCHANGED <<floor, open, walked>>
         /\ Record(<<[kind |-> "step", actor |-> "Lift", id |-> self, name |-> "Enter"]>>, FALSE)

Leave(self) ==
    /\ full[self]
    /\ full' = [full EXCEPT ![self] = FALSE]
    /\ UNCHANGED <<floor, open, walked>>
    /\ Record(<<[kind |-> "step", actor |-> "Lift", id |-> self, name |-> "Leave"]>>, FALSE)

Open(self) ==
    /\ (~Can_Lift_Enter_2(self) /\ ~(\E c \in Lift: Can_Lift_Enter(c, 2))) = TRUE
    /\ open' = [open EXCEPT ![2] = TRUE]
    /\ UNCHANGED <<floor, walked, full>>
    /\ Record(<<[kind |-> "step", actor |-> "Lift", id |-> self, name |-> "Open"]>>, FALSE)

Next ==
    \/ Walk
    \/ Swap
    \/ \E self \in Lift: Enter(self)
    \/ \E self \in Lift: Leave(self)
    \/ \E self \in Lift: Open(self)

Spec == Init /\ [][Next]_vars

\* nobody walks past a free lift
nobody_walks_past_a_free_lift == (\E e \in Elems(last.events): e.kind = "step" /\ e.name = "Walk" /\ e.actor = none) => ~(\E lift \in Lift: Was_Can_Lift_Enter(lift, was_floor))

\* swapping brings her down
swapping_brings_her_down == ((\E e \in Elems(last.events): e.kind = "step" /\ e.name = "Swap" /\ e.actor = none) /\ Was_Can_Lift_Enter(1, 2)) => floor = 0

\* she never has to walk
she_never_has_to_walk == ~walked

\* a lift for each floor
a_lift_for_each_floor == free(1) \/ free(2) \/ (\E lift \in Lift: full[lift]) \/ (\E c \in Lift: Can_Lift_Open(c))
================================================================

---- enabled_in_steps.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT nobody_walks_past_a_free_lift
INVARIANT swapping_brings_her_down
INVARIANT she_never_has_to_walk
INVARIANT a_lift_for_each_floor

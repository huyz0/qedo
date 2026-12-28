-------------------- MODULE enabled_values_notes --------------------
\* Never possible
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

K == {"ana", "ben"}

VARIABLES x, empty
vars == <<x, empty>>

Can_Take(n) ==
    /\ \E n_1 \in 0..2:
         /\ n_1 = n
Can_Meet(k) ==
    /\ \E k_1 \in K:
         /\ k_1 = k

TypeOK ==
    /\ x \in 0..2
    /\ Len(empty) <= 2 /\ empty \in Seq(0..2)

Init ==
    /\ x = 0
    /\ empty = <<>>

Take ==
    /\ \E n \in 0..2:
         /\ x' = n
         /\ UNCHANGED empty

Meet ==
    /\ \E k \in K:
         /\ x' = 0
         /\ UNCHANGED empty

Next ==
    \/ Take
    \/ Meet

Spec == Init /\ [][Next]_vars

\* too large
too_large == ~Can_Take(9)

\* a constant
a_constant == ~Can_Take(9)

\* below zero
below_zero == ~Can_Take(-1)

\* one of many
one_of_many == \A i \in 0..5: Can_Take(i) = (i <= 2)

\* for each
for_each ==
    /\ Can_Take(2) = (2 <= 2)
    /\ Can_Take(3) = (3 <= 2)

\* for each, below zero
for_each_below_zero ==
    /\ (\E v \in {-(-1)}: Can_Take(v)) = (-1 <= 0)
    /\ (\E v \in {-0}: Can_Take(v)) = (0 <= 0)
    /\ (\E v \in {-1}: Can_Take(v)) = (1 <= 0)

\* a name of a copy
a_name_of_a_copy == Can_Meet("ana")

\* goes wrong
goes_wrong == \E v \in {empty[1]}: Can_Take(v)

\* goes wrong, but is not asked
goes_wrong_but_is_not_asked == x > 2 => (\E v \in {empty[1]}: Can_Take(v))
====================================================================

---- enabled_values_notes.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT too_large
INVARIANT a_constant
INVARIANT below_zero
INVARIANT one_of_many
INVARIANT for_each
INVARIANT for_each_below_zero
INVARIANT a_name_of_a_copy
INVARIANT goes_wrong
INVARIANT goes_wrong_but_is_not_asked

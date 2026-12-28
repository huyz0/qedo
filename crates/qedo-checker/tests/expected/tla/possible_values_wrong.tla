-------------------- MODULE possible_values_wrong --------------------
\* A value goes wrong
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

\* Division that rounds towards zero.
Quot(n, d) ==
    LET q == (IF n < 0 THEN -n ELSE n) \div (IF d < 0 THEN -d ELSE d)
    IN  IF (n < 0) = (d < 0) THEN q ELSE -q

VARIABLES x, l
vars == <<x, l>>

Can_Take(n) ==
    /\ \E n_1 \in 0..2:
         /\ n_1 = n
         /\ x > 5

TypeOK ==
    /\ x \in 0..2
    /\ Len(l) <= 2 /\ l \in Seq(0..2)

Init ==
    /\ x = 0
    /\ l = <<1>>

Take ==
    /\ \E n \in 0..2:
         /\ x > 5
         /\ x' = n
         /\ UNCHANGED l

Next_2 ==
    /\ x' = (x + 1) % 3
    /\ l' = (IF (x + 1) % 3 = 0 THEN <<>> ELSE <<(x + 1) % 3>>)

Next ==
    \/ Take
    \/ Next_2

Spec == Init /\ [][Next]_vars

\* it is worked out all the same
it_is_worked_out_all_the_same == ~(\E v \in {l[1]}: Can_Take(v))

\* unless nobody asks
unless_nobody_asks == l = <<>> \/ ~(\E v \in {l[1]}: Can_Take(v))

\* nor here
nor_here == x = 1 \/ ~(\E v \in {Quot(2, x - 1)}: Can_Take(v))
=====================================================================

---- possible_values_wrong.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT it_is_worked_out_all_the_same
INVARIANT unless_nobody_asks
INVARIANT nor_here

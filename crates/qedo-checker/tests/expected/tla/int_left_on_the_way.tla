-------------------- MODULE int_left_on_the_way --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES x, r
vars == <<x, r>>

far(k) == [n |-> k + 100, l |-> <<0, 1>>]

TypeOK ==
    /\ x \in Int
    /\ r.n \in Int /\ r.l \in Seq(0..1)

Init ==
    /\ x = 0
    /\ r = [n |-> 0, l |-> <<>>]

Up ==
    /\ x < 3
    /\ Assert(far(x) # far(3), "assertion on line 8 failed")
    /\ IF (far(x).n - 99) \in 0..3
       THEN /\ x' = far(x).n - 99
            /\ UNCHANGED r
       ELSE UNCHANGED vars

Keep ==
    /\ IF far(x).n \in 0..3 /\ (Len(far(x).l) <= 1000 /\ far(x).l \in Seq(0..1))
       THEN /\ r' = far(x)
            /\ UNCHANGED x
       ELSE UNCHANGED vars

Next ==
    \/ Up
    \/ Keep

Spec == Init /\ [][Next]_vars

\* all of them
\* Possible if TLC finds this violated.
all_of_them == TypeOK => ~(x = 3)

\* not kept
not_kept == r.n = 0
===================================================================

---- int_left_on_the_way.cfg
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
INVARIANT TypeOK
INVARIANT not_kept

---- int_left_on_the_way_all_of_them.cfg: all of them
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT all_of_them

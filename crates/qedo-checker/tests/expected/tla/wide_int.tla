-------------------- MODULE wide_int --------------------
\* Wide
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [kind |-> 0, actor |-> 0, channel |-> 0]

CONSTANT none

A == {1, 2}

VARIABLES n, m, o, seen, was_n
vars == <<n, m, o, seen, was_n>>

nat == 0..9223372036854775807
upto(k) == (-9223372036854775807)..k

TypeOK ==
    /\ n \in Int
    /\ m \in 0..9000000000000000000
    /\ o \in (0..3) \cup {none}
    /\ seen \in [A -> BOOLEAN]

Init ==
    /\ n = 2147483640
    /\ m = 9000000000000000000
    /\ o = none
    /\ seen = [self \in A |-> FALSE]
    /\ was_n = n

\* What the rules need to know about the last step: its events, and
\* whether it was marked as progress.
Record(events, progress) ==
    /\ was_n' = n

Up ==
    /\ n \in nat
    /\ n' = n + 3
    /\ o' = 3
    /\ UNCHANGED <<m, seen>>
    /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Up"]>>, FALSE)

See(self) ==
    /\ self \in 0..3000000000
    /\ seen' = [seen EXCEPT ![self] = TRUE]
    /\ UNCHANGED <<n, m, o>>
    /\ Record(<<[kind |-> "step", actor |-> "A", id |-> self, name |-> "See"]>>, FALSE)

Next ==
    \/ Up
    \/ \E self \in A: See(self)

Spec == Init /\ [][Next]_vars

\* nat
nat_2 == n \in nat /\ m \in nat /\ -1 \notin nat

\* with an argument
with_an_argument == n \in upto(n) /\ n + 1 \notin upto(n)

\* maps
maps == (2 :> m) @@ (1 :> n) \in [1..2 -> nat] /\ (2 :> m) @@ (1 :> -1) \notin [1..2 -> nat]

\* before the step
before_the_step == was_n \in nat

\* optional
optional == o \in nat \/ o = none

\* ends the wrong way
ends_the_wrong_way == 1 \notin 2..(-9000000000000000000)

\* copies
copies == \A a \in A: a \in 1..5000000000 /\ a \notin 3..5000000000

\* far
\* Possible if TLC finds this violated.
far == TypeOK => ~(n > 2147483645)

\* Left out: "other kinds": this mixes different kinds of values, which TLA+ tools cannot compare.
========================================================

---- wide_int.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT nat_2
INVARIANT with_an_argument
INVARIANT maps
INVARIANT before_the_step
INVARIANT optional
INVARIANT ends_the_wrong_way
INVARIANT copies

---- wide_int_far.cfg: far
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT far

---- left out: other kinds: this mixes different kinds of values, which TLA+ tools cannot compare

-------------------- MODULE broken_before_the_end --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES x
vars == <<x>>

TypeOK ==
    /\ x \in 0..5

Init ==
    /\ x = 0

Up ==
    /\ x < 5
    /\ x' = x + 1

Next ==
    \/ Up

\* The run may stop here, so this is no deadlock.
Ended == x = 5
Terminating == Ended /\ UNCHANGED vars

Fairness ==
    /\ WF_vars(Up)

Spec == Init /\ [][Next \/ Terminating]_vars /\ Fairness

Explored == x < 2

\* both
both == <>(x = 5) /\ [](x < 2)

\* at the start
at_the_start == x = 1 /\ <>(x = 5)

\* still possible
still_possible == <>(x = 5)

\* one of them
one_of_them == <>(x = 5) \/ [](x < 2)

\* nothing asked
nothing_asked == <>(x = 5) /\ [](x < 2 \/ [](TRUE /\ vars = vars))

\* Left out: "not next": TLA+ has no `next`.

\* Left out: "until": TLA+ has no `until`.
=====================================================================

---- broken_before_the_end.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTRAINT Explored
INVARIANT TypeOK
PROPERTY both
PROPERTY at_the_start
PROPERTY still_possible
PROPERTY one_of_them
PROPERTY nothing_asked

---- left out: not next: TLA+ has no `next`

---- left out: until: TLA+ has no `until`

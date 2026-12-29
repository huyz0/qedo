-------------------- MODULE broken_before_the_end --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [kind |-> 0, actor |-> 0, channel |-> 0]

CONSTANT none

VARIABLES x, last, was_x
vars == <<x, last, was_x>>

TypeOK ==
    /\ x \in 0..5

Init ==
    /\ x = 0
    /\ last = [ended |-> FALSE]
    /\ was_x = x

\* What the rules need to know about the last step: its events, and
\* whether it was marked as progress.
Record(events, progress) ==
    /\ last' = [ended |-> FALSE]
    /\ was_x' = x

Up ==
    /\ x < 5
    /\ x' = x + 1
    /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Up"]>>, FALSE)

Next ==
    \/ Up

\* The run may stop here, so this is no deadlock.
Ended == x = 5
Terminating == Ended /\ UNCHANGED vars

\* When a run ends, there is no last step any more.
Finish ==
    /\ ~last.ended
    /\ ~ENABLED Next
    /\ last' = [ended |-> TRUE]
    /\ was_x' = x
    /\ UNCHANGED <<x>>

Fairness ==
    /\ WF_vars(Up)
    /\ WF_vars(Finish)

Spec == Init /\ [][Next \/ Terminating \/ Finish]_vars /\ Fairness

Explored == x < 2

\* both
both == <>(x = 5) /\ [](x < 2)

\* nested
nested == [](~(x = 1) \/ (<>(x = 5) /\ [](x < 2)))

\* at the start
at_the_start == x = 1 /\ <>(x = 5)

\* the step
the_step == [](((~(was_x = 1) /\ vars = vars) \/ <>([](FALSE /\ vars = vars))) \/ (x = 1 \/ [](~(x = 2))))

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
PROPERTY nested
PROPERTY at_the_start
PROPERTY the_step
PROPERTY still_possible
PROPERTY one_of_them
PROPERTY nothing_asked

---- left out: not next: TLA+ has no `next`

---- left out: until: TLA+ has no `until`

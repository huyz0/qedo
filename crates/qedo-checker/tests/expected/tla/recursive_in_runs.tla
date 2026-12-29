-------------------- MODULE recursive_in_runs --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES x
vars == <<x>>

RECURSIVE low(_)
low(n) == IF n <= 0 THEN x < 1 ELSE low(n - 1)
twice == low(1) \/ x = 2

TypeOK ==
    /\ x \in 0..2

Init ==
    /\ x = 0

Up ==
    /\ x' = (x + 1) % 3

Next ==
    \/ Up

\* A step that would change nothing counts as taken.
Fairness ==
    /\ WF_vars(Up /\ ~ENABLED (Up /\ UNCHANGED vars))

Spec == Init /\ [][Next]_vars /\ Fairness

\* again
again == [](<>(low(2) = TRUE /\ vars = vars))

\* some day
some_day == <>((~low(2)) = TRUE /\ vars = vars)

\* never low
never_low == <>((~twice) = TRUE /\ vars = vars) /\ []((~low(1)) = TRUE /\ vars = vars)

\* then
then == (twice = TRUE /\ vars = vars) ~> ((~twice) = TRUE /\ vars = vars)
=================================================================

---- recursive_in_runs.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
PROPERTY again
PROPERTY some_day
PROPERTY never_low
PROPERTY then

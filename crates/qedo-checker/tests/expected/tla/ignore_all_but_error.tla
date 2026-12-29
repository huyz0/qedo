-------------------- MODULE ignore_all_but_error --------------------
\* No value
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

\* Division that rounds towards zero.
Quot(n, d) ==
    LET q == (IF n < 0 THEN -n ELSE n) \div (IF d < 0 THEN -d ELSE d)
    IN  IF (n < 0) = (d < 0) THEN q ELSE -q

VARIABLES x
vars == <<x>>

TypeOK ==
    /\ x \in 0..3

Init ==
    /\ x = 3

Down ==
    /\ x > 0
    /\ x' = x - 1

Next ==
    \/ Down

\* The run may stop here, so this is no deadlock.
Ended == x = 0
Terminating == Ended /\ UNCHANGED vars

Spec == Init /\ [][Next \/ Terminating]_vars

View == <<Quot(6, x), vars = vars>>

\* small
small == x <= 3
====================================================================

---- ignore_all_but_error.cfg
SPECIFICATION Spec
CONSTANT none = none
VIEW View
INVARIANT TypeOK
INVARIANT small

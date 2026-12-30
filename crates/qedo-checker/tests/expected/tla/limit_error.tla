-------------------- MODULE limit_error --------------------
\* Log
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES n, log
vars == <<n, log>>

TypeOK ==
    /\ n \in 0..4
    /\ Len(log) <= 2 /\ log \in Seq(1..2)

Init ==
    /\ n = 0
    /\ log = <<1, 2>>

Next_2 ==
    /\ n < 4
    /\ n' = n + 1
    /\ UNCHANGED log

Next ==
    \/ Next_2

Spec == Init /\ [][Next]_vars

Explored == log[n + 1] > 0

\* the end is never reached
the_end_is_never_reached == n < 4
===========================================================

---- limit_error.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTRAINT Explored
CHECK_DEADLOCK FALSE
INVARIANT TypeOK
INVARIANT the_end_is_never_reached

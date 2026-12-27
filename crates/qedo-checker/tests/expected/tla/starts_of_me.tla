-------------------- MODULE starts_of_me --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES i, a, b, c
vars == <<i, a, b, c>>

TypeOK ==
    /\ i \in 1..3
    /\ a \in SUBSET {1}
    /\ b \in {1}
    /\ c \in BOOLEAN

Init ==
    /\ i = 1
    /\ a = {1}
    /\ b = 1
    /\ c = (1 \in a /\ 1 = b)

A_Go ==
    /\ i' = 3
    /\ UNCHANGED <<a, b, c>>

B_Go ==
    /\ c' = FALSE
    /\ UNCHANGED <<i, a, b>>

Next ==
    \/ A_Go
    \/ B_Go

\* The run may stop here, so this is no deadlock.
Ended == ~c
Terminating == Ended /\ UNCHANGED vars

Spec == Init /\ [][Next \/ Terminating]_vars

\* itself
itself == b = 1 /\ i \in {1, 3}
============================================================

---- starts_of_me.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT itself

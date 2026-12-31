-------------------- MODULE live_symmetry --------------------
\* Fair completion
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

Worker == 1..4

VARIABLES finished
vars == <<finished>>

TypeOK ==
    /\ finished \in [Worker -> BOOLEAN]

Init ==
    /\ finished = [self \in Worker |-> FALSE]

Finish_2 ==
    /\ \E w \in Worker:
         /\ ~finished[w]
         /\ finished' = [finished EXCEPT ![w] = TRUE]

Next ==
    \/ Finish_2

\* The run may stop here, so this is no deadlock.
Ended == \A x \in Worker: finished[x]
Terminating == Ended /\ UNCHANGED vars

\* A step that would change nothing counts as taken.
Fairness ==
    /\ WF_vars(Finish_2 /\ ~ENABLED (Finish_2 /\ UNCHANGED vars))

Spec == Init /\ [][Next \/ Terminating]_vars /\ Fairness

\* finish
finish == <>((\A w \in Worker: finished[w]) = TRUE)
=============================================================

---- live_symmetry.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
PROPERTY finish

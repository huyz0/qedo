-------------------- MODULE mixed_fairness --------------------
\* Fair workers and switches
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

Worker == 1..2
Switch == 1..3

VARIABLES finished, onFlag
vars == <<finished, onFlag>>

TypeOK ==
    /\ finished \in [Worker -> BOOLEAN]
    /\ onFlag \in [Switch -> BOOLEAN]

Init ==
    /\ finished = [self \in Worker |-> FALSE]
    /\ onFlag = [self \in Switch |-> FALSE]

Worker_Finish(self) ==
    /\ ~finished[self]
    /\ finished' = [finished EXCEPT ![self] = TRUE]
    /\ UNCHANGED onFlag

Toggle(self) ==
    /\ onFlag' = [onFlag EXCEPT ![self] = ~onFlag[self]]
    /\ UNCHANGED finished

Next ==
    \/ \E self \in Worker: Worker_Finish(self)
    \/ \E self \in Switch: Toggle(self)

\* A run may stop where none of these is possible.
FairStep ==
    \/ (\E self \in Worker: Worker_Finish(self))

\* A step that would change nothing counts as taken.
Fairness ==
    /\ \A self \in Worker: WF_vars(Worker_Finish(self) /\ ~ENABLED (Worker_Finish(self) /\ UNCHANGED vars))

Spec == Init /\ [][Next]_vars /\ Fairness

\* finish
finish == <>((\A w \in Worker: finished[w]) = TRUE)
==============================================================

---- mixed_fairness.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
PROPERTY finish

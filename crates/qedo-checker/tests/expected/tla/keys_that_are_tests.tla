-------------------- MODULE keys_that_are_tests --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

W == {FALSE, TRUE}

VARIABLES k, m, n, o, pc
vars == <<k, m, n, o, pc>>

TypeOK ==
    /\ k \in 0..2
    /\ m \in [BOOLEAN -> 0..3]
    /\ n \in [BOOLEAN -> 0..3]
    /\ o \in [W -> 0..3]

Init ==
    /\ k = 0
    /\ m = (FALSE :> 1) @@ (TRUE :> 0)
    /\ n = [x \in {TRUE, FALSE} |-> m[(x \in {TRUE})]]
    /\ o = [self \in W |-> 0]
    /\ pc = [self \in W |-> "start"]

Set ==
    /\ m[(k \in {0, 1})] < 3
    /\ m' = [m EXCEPT ![(k \in {0, 1})] = m[(k \in {0, 1})] + 1]
    /\ n' = [n EXCEPT ![(<<k, 1>> \in {<<0, 1>>})] = [m EXCEPT ![(k \in {0, 1})] = m[(k \in {0, 1})] + 1][(<<k, 1>> \in {<<2, 1>>})]]
    /\ UNCHANGED <<k, o, pc>>

Turn ==
    /\ k' = (k + 1) % 3
    /\ UNCHANGED <<m, n, o, pc>>

Own ==
    /\ o' = [o EXCEPT ![(k \in {1})] = 3 - o[(k \in {2})]]
    /\ UNCHANGED <<k, m, n, pc>>

W_start(self) ==
    /\ pc[self] = "start"
    /\ o' = [o EXCEPT ![self] = 1]
    /\ pc' = [pc EXCEPT ![self] = "second"]
    /\ UNCHANGED <<k, m, n>>

W_second(self) ==
    /\ pc[self] = "second"
    /\ o' = [o EXCEPT ![self] = 2]
    /\ pc' = [pc EXCEPT ![self] = "Done"]
    /\ UNCHANGED <<k, m, n>>

W_process(self) ==
    \/ W_start(self)
    \/ W_second(self)

Next ==
    \/ Set
    \/ Turn
    \/ Own
    \/ \E self \in W: W_process(self)

\* The run may stop here, so this is no deadlock.
Ended == \A c \in W: pc[c] = "Done"
Terminating == Ended /\ UNCHANGED vars

\* A step that would change nothing counts as taken.
Fairness ==
    /\ WF_vars(Set)
    /\ WF_vars(Turn /\ ~ENABLED (Turn /\ UNCHANGED vars))
    /\ WF_vars(Own /\ ~ENABLED (Own /\ UNCHANGED vars))
    /\ \A self \in W: WF_vars(W_process(self))

Spec == Init /\ [][Next \/ Terminating]_vars /\ Fairness

\* small
small == m[(k \in {0, 1})] <= 3

\* both
both == n[(k \in {0})] <= m[(k \in {1, 2})] + 3

\* again
again == [](<>(m[(k \in {0})] >= 0 /\ vars = vars))

\* own
own == o[(k \in {1})] <= 3

\* place
place == ~(pc[(k \in {1})] = "second" /\ pc[(k \in {0})] = "Done" /\ o[(k \in {0})] = 0 /\ k = 5)
===================================================================

---- keys_that_are_tests.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT small
INVARIANT both
INVARIANT own
INVARIANT place
PROPERTY again

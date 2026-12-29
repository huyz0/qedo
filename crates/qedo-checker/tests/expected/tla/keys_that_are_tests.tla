-------------------- MODULE keys_that_are_tests --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES k, m, n
vars == <<k, m, n>>

TypeOK ==
    /\ k \in 0..2
    /\ m \in [BOOLEAN -> 0..3]
    /\ n \in [BOOLEAN -> 0..3]

Init ==
    /\ k = 0
    /\ m = (FALSE :> 1) @@ (TRUE :> 0)
    /\ n = [x \in {TRUE, FALSE} |-> m[(x \in {TRUE})]]

Set ==
    /\ m[(k \in {0, 1})] < 3
    /\ m' = [m EXCEPT ![(k \in {0, 1})] = m[(k \in {0, 1})] + 1]
    /\ n' = [n EXCEPT ![(<<k, 1>> \in {<<0, 1>>})] = [m EXCEPT ![(k \in {0, 1})] = m[(k \in {0, 1})] + 1][(<<k, 1>> \in {<<2, 1>>})]]
    /\ UNCHANGED k

Turn ==
    /\ k' = (k + 1) % 3
    /\ UNCHANGED <<m, n>>

Next ==
    \/ Set
    \/ Turn

\* A step that would change nothing counts as taken.
Fairness ==
    /\ WF_vars(Set)
    /\ WF_vars(Turn /\ ~ENABLED (Turn /\ UNCHANGED vars))

Spec == Init /\ [][Next]_vars /\ Fairness

\* small
small == m[(k \in {0, 1})] <= 3

\* both
both == n[(k \in {0})] <= m[(k \in {1, 2})] + 3

\* again
again == [](<>(m[(k \in {0})] >= 0 /\ vars = vars))
===================================================================

---- keys_that_are_tests.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT small
INVARIANT both
PROPERTY again

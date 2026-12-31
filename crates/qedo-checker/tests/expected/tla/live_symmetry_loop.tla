-------------------- MODULE live_symmetry_loop --------------------
\* Alternating colors
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES light, reached
vars == <<light, reached>>

TypeOK ==
    /\ light \in {"red", "blue"}
    /\ reached \in BOOLEAN

Init ==
    /\ light \in {"red", "blue"}
    /\ reached = FALSE

Flip ==
    /\ \E c \in {"red", "blue"}:
         /\ c # light
         /\ light' = c
         /\ UNCHANGED reached

Next ==
    \/ Flip

\* A step that would change nothing counts as taken.
Fairness ==
    /\ WF_vars(Flip /\ ~ENABLED (Flip /\ UNCHANGED vars))

Spec == Init /\ [][Next]_vars /\ Fairness

\* progress
progress_2 == <>reached
==================================================================

---- live_symmetry_loop.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
PROPERTY progress_2

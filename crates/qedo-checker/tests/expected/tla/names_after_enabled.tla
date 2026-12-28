-------------------- MODULE names_after_enabled --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES held, last_2
vars == <<held, last_2>>

Can_Take(n) ==
    /\ \E n_1 \in {"ana", "ben", "cy"}:
         /\ n_1 = n
         /\ \E twice \in {FALSE, TRUE}:
              /\ (n_1 \notin held /\ (twice \/ last_2 = none)) = TRUE
              /\ (LET now == held \cup {n_1} IN now = now)
Can_Take_2(n, twice) ==
    /\ \E n_1 \in {"ana", "ben", "cy"}:
         /\ n_1 = n
         /\ \E twice_1 \in {FALSE, TRUE}:
              /\ twice_1 = twice
              /\ (n_1 \notin held /\ (twice_1 \/ last_2 = none)) = TRUE
              /\ (LET now == held \cup {n_1} IN now = now)

TypeOK ==
    /\ held \in SUBSET {"ana", "ben", "cy"}
    /\ last_2 \in {"ana", "ben", "cy"} \cup {none}

Init ==
    /\ held = {}
    /\ last_2 = none

Take ==
    /\ \E n \in {"ana", "ben", "cy"}:
         /\ \E twice \in {FALSE, TRUE}:
              /\ (n \notin held /\ (twice \/ last_2 = none)) = TRUE
              /\ held' = held \cup {n}
              /\ last_2' = n

Drop ==
    /\ \E n \in {"ana", "ben", "cy"}:
         /\ n \in held
         /\ held' = held \ {n}
         /\ UNCHANGED last_2

Next ==
    \/ Take
    \/ Drop

Spec == Init /\ [][Next]_vars

\* free can be taken
free_can_be_taken == "ana" \in held \/ Can_Take("ana")

\* wrong
wrong == \A n \in {"ana", "ben", "cy"}: Can_Take_2(n, FALSE)
===================================================================

---- names_after_enabled.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT free_can_be_taken
INVARIANT wrong

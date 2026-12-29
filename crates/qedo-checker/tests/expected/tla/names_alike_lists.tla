-------------------- MODULE names_alike_lists --------------------
\* Names in lists
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES waiting, inside, open
vars == <<waiting, inside, open>>

others(p) == <<waiting \ {p}>>[1]
all_here(p) == (LET s == <<IF p \in waiting THEN <<others(p)>> ELSE <<{}>>>> IN [i \in DOMAIN s |-> LET rest == s[i] IN Cardinality(rest[1])])[1] = 2

TypeOK ==
    /\ waiting \in SUBSET {"ana", "ben", "cleo"}
    /\ inside \in {"ana", "ben", "cleo"} \cup {none}
    /\ open \in {"left", "right"}

Init ==
    /\ waiting = {}
    /\ inside = none
    /\ open = "left"

Come ==
    /\ \E p \in {"ana", "ben", "cleo"}:
         /\ p \notin waiting /\ inside = none
         /\ waiting' = waiting \cup {p}
         /\ UNCHANGED <<inside, open>>

Enter ==
    /\ \E p \in {"ana", "ben", "cleo"}:
         /\ all_here(p)
         /\ waiting' = others(p)
         /\ inside' = p
         /\ UNCHANGED open

Turn ==
    /\ open' = SelectSeq(<<"left", "right">>, LAMBDA d: d # open)[1]
    /\ UNCHANGED <<waiting, inside>>

Next ==
    \/ Come
    \/ Enter
    \/ Turn

\* The run may stop here, so this is no deadlock.
Ended == inside # none
Terminating == Ended /\ UNCHANGED vars

Spec == Init /\ [][Next \/ Terminating]_vars

\* nobody is in both places
nobody_is_in_both_places == inside \notin waiting
=================================================================

---- names_alike_lists.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT nobody_is_in_both_places

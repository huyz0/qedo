-------------------- MODULE no_collection --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none, ana, ben

VARIABLES some_of, held, row
vars == <<some_of, held, row>>

TypeOK ==
    /\ some_of \in (SUBSET (0..1)) \cup {none}
    /\ held \in {ana, ben} \cup (SUBSET (0..1))
    /\ row \in {ana, ben} \/ (Len(row) <= 2 /\ row \in Seq(0..1))

Init ==
    /\ some_of = {}
    /\ held = {}
    /\ row = <<>>

Lose ==
    /\ some_of' = none
    /\ UNCHANGED <<held, row>>

Change ==
    /\ held' = ana
    /\ row' = ben
    /\ UNCHANGED some_of

Next ==
    \/ Lose
    \/ Change

Spec == Init /\ [][Next]_vars

\* elements of none
elements_of_none == {f \in some_of: TRUE} # {1}

\* elements of a name
elements_of_a_name == {f \in held: TRUE} # {1}

\* list of a name
list_of_a_name == SubSeq(row, 1, Len(row)) # <<1>>

\* in both
in_both == 1 \in {1} \cup (IF held \notin {ana, ben} THEN held ELSE Assert(FALSE, "there is no set here"))

\* also without none
also_without_none == 1 \in (IF some_of # none THEN some_of ELSE Assert(FALSE, "there is no set here")) \cup {1}

\* one more
one_more == 1 \in (IF held \notin {ana, ben} THEN held ELSE Assert(FALSE, "there is no set here")) \cup {1}

\* one less
one_less == 1 \notin (IF some_of # none THEN some_of ELSE Assert(FALSE, "there is no set here")) \ {1}

\* some
some == {k \in held: k > 1} = {}
=============================================================

---- no_collection.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
CHECK_DEADLOCK FALSE
INVARIANT TypeOK
INVARIANT elements_of_none
INVARIANT elements_of_a_name
INVARIANT list_of_a_name
INVARIANT in_both
INVARIANT also_without_none
INVARIANT one_more
INVARIANT one_less
INVARIANT some

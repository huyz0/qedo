-------------------- MODULE none_as_keys --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES s, x
vars == <<s, x>>

TypeOK ==
    /\ s \in (SUBSET (0..1)) \cup {none}
    /\ x \in 0..2

Init ==
    /\ s = {}
    /\ x = 0

Go ==
    /\ x = 0
    /\ s' = {1}
    /\ x' = 1

None ==
    /\ x = 1
    /\ s' = none
    /\ x' = 2

Next ==
    \/ Go
    \/ None

Spec == Init /\ [][Next]_vars

\* wrong keys
wrong_keys == (3 :> 1) \notin [(IF s # none THEN s ELSE Assert(FALSE, "there is no set here")) -> {1, 2}]
============================================================

---- none_as_keys.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT wrong_keys

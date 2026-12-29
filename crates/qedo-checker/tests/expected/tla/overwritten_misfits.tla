-------------------- MODULE overwritten_misfits --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES y, m, s
vars == <<y, m, s>>

TypeOK ==
    /\ y \in {<<"ana", 0>>, <<"ben", 1>>}
    /\ m \in [0..0 -> {<<"ana", 0>>, <<"ben", 1>>}]
    /\ s \in SUBSET {<<"ana", 0>>, <<"ben", 1>>}

Init ==
    /\ y = <<"ana", 0>>
    /\ m = (0 :> <<"ana", 0>>)
    /\ s = {}

A ==
    /\ \E a \in {"ana", "ben"}:
         /\ Assert(<<a, 0>> \in {<<"ana", 0>>, <<"ben", 1>>}, "y would leave its type")
         /\ y' = <<"ana", 0>>
         /\ UNCHANGED <<m, s>>

B ==
    /\ \E a \in {"ana", "ben"}:
         /\ Assert(<<a, 0>> \in {<<"ana", 0>>, <<"ben", 1>>}, "m would leave its type")
         /\ m' = [m EXCEPT ![0] = <<"ana", 0>>]
         /\ UNCHANGED <<y, s>>

C ==
    /\ \E a \in {"ana", "ben"}:
         /\ Assert({<<a, 0>>} \in SUBSET {<<"ana", 0>>, <<"ben", 1>>}, "s would leave its type")
         /\ s' = {}
         /\ UNCHANGED <<y, m>>

D ==
    /\ \E a \in {"ana", "ben"}:
         /\ Assert(((0 :> <<a, 0>>)) \in [0..0 -> {<<"ana", 0>>, <<"ben", 1>>}], "m would leave its type")
         /\ m' = (0 :> <<"ana", 0>>)
         /\ UNCHANGED <<y, s>>

Next ==
    \/ A
    \/ B
    \/ C
    \/ D

Spec == Init /\ [][Next]_vars
===================================================================

---- overwritten_misfits.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK

-------------------- MODULE partial_maps_in_values --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES x, mm, q
vars == <<x, mm, q>>

TypeOK ==
    /\ x \in 0..1
    /\ mm \in [0..1 -> 0..1]
    /\ DOMAIN q \subseteq 0..1 /\ (\A k \in DOMAIN q: q[k] \in 0..1)

Init ==
    /\ x = 0
    /\ mm = [x_1 \in 0..1 |-> 0]
    /\ q = <<>>

A ==
    /\ x' = 1 - x
    /\ q' = (1 - x :> 1) @@ q
    /\ UNCHANGED mm

B ==
    /\ q' = <<>>
    /\ UNCHANGED <<x, mm>>

Next ==
    \/ A
    \/ B

Spec == Init /\ [][Next]_vars

\* a
a == {mm, <<>>} # {}

\* b
b == <<<<>>, mm>> # <<>>

\* c
\* Possible if TLC finds this violated.
c == TypeOK => ~({q, <<>>} = {<<>>})

\* d
d == {q, <<>>} = {<<>>}

\* e
\* Possible if TLC finds this violated.
e == TypeOK => ~(<<<<>>, q>> = <<q, <<>>>>)

\* f
f == (IF x = 0 THEN <<>> ELSE q) = q

\* g
g == <<1, <<>>>> # <<1, q>>

\* h
h == (0 :> <<>>) = (0 :> q)

\* i
\* Possible if TLC finds this violated.
i == TypeOK => ~(<<>> \in {q})

\* j
j == (q :> 1) @@ (<<>> :> 1) = (q :> 1)

\* k
k_2 == Cardinality({q, <<>>, (0 :> 1)}) = 2
======================================================================

---- partial_maps_in_values.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT a
INVARIANT b
INVARIANT d
INVARIANT f
INVARIANT g
INVARIANT h
INVARIANT j
INVARIANT k_2

---- partial_maps_in_values_c.cfg: c
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT c

---- partial_maps_in_values_e.cfg: e
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT e

---- partial_maps_in_values_i.cfg: i
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT i

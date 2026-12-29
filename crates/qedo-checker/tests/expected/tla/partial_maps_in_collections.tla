-------------------- MODULE partial_maps_in_collections --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES x, q, s, l
vars == <<x, q, s, l>>

TypeOK ==
    /\ x \in 0..1
    /\ DOMAIN q \subseteq 0..1 /\ (\A k \in DOMAIN q: q[k] \in 0..1)
    /\ (\A x_1 \in s: DOMAIN x_1 \subseteq 0..1 /\ (\A k \in DOMAIN x_1: x_1[k] \in 0..1))
    /\ Len(l) <= 2 /\ (\A i \in DOMAIN l: DOMAIN l[i] \subseteq 0..1 /\ (\A k \in DOMAIN l[i]: l[i][k] \in 0..1))

Init ==
    /\ x = 0
    /\ q = <<>>
    /\ s = {<<>>}
    /\ l = <<<<>>>>

A ==
    /\ x' = 1 - x
    /\ q' = (1 - x :> 1) @@ q
    /\ UNCHANGED <<s, l>>

B ==
    /\ q' = <<>>
    /\ UNCHANGED <<x, s, l>>

C ==
    /\ s' = s \cup {q}
    /\ l' = Append(<<q>>, <<>>)
    /\ UNCHANGED <<x, q>>

D ==
    /\ s' = s \ {<<>>}
    /\ l' = <<<<>>>> \o <<q>>
    /\ UNCHANGED <<x, q>>

E ==
    /\ Assert(1 \in DOMAIN l, "l has no such place")
    /\ s' = {<<>>} \cup {q}
    /\ l' = [l EXCEPT ![1] = <<>>]
    /\ UNCHANGED <<x, q>>

Next ==
    \/ A
    \/ B
    \/ C
    \/ D
    \/ E

Spec == Init /\ [][Next]_vars

\* a
a == {q} \cup {<<>>} # {(1 :> 1)}

\* b
b == {<<>>} \cup {q} # {(0 :> 1)}

\* c
\* Possible if TLC finds this violated.
c == TypeOK => ~({<<>>} \cap s = {})

\* d
d == {<<>>} \subseteq s

\* e
\* Possible if TLC finds this violated.
e == TypeOK => ~(s \ {<<>>} = {q})

\* f
\* Possible if TLC finds this violated.
f == TypeOK => ~(Append(<<>>, q) = <<(0 :> 1)>>)

\* g
\* Possible if TLC finds this violated.
g == TypeOK => ~(Append(<<<<>>>>, q) = <<<<>>, (0 :> 1)>>)
===========================================================================

---- partial_maps_in_collections.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT a
INVARIANT b
INVARIANT d

---- partial_maps_in_collections_c.cfg: c
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT c

---- partial_maps_in_collections_e.cfg: e
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT e

---- partial_maps_in_collections_f.cfg: f
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT f

---- partial_maps_in_collections_g.cfg: g
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT g

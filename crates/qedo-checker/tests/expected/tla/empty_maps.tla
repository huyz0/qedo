-------------------- MODULE empty_maps --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES x, r, s, o, n
vars == <<x, r, s, o, n>>

TypeOK ==
    /\ x \in [{} -> 0..1]
    /\ r \in [m: [{} -> 0..1], n: 0..1]
    /\ s \in SUBSET (0..1)
    /\ o \in [{} -> 0..1] \cup {none}
    /\ n \in 0..1

Init ==
    /\ x = <<>>
    /\ r = [m |-> <<>>, n |-> 0]
    /\ s = {}
    /\ o = none
    /\ n = 0

Turn ==
    /\ x' = [k \in {} |-> 0]
    /\ r' = [r EXCEPT !.n = n]
    /\ s' = s \cup {n}
    /\ n' = 1 - n
    /\ UNCHANGED o

Constant ==
    /\ n = 1
    /\ x' = <<>>
    /\ r' = [r EXCEPT !.m = <<>>]
    /\ o' = <<>>
    /\ UNCHANGED <<s, n>>

Plain ==
    /\ x' = <<>>
    /\ r' = [r EXCEPT !.m = <<>>]
    /\ UNCHANGED <<s, o, n>>

Take ==
    /\ x = <<>> /\ r.m = x
    /\ r' = [m |-> <<>>, n |-> 1]
    /\ o' = x
    /\ UNCHANGED <<x, s, n>>

Next ==
    \/ Turn
    \/ Constant
    \/ Plain
    \/ Take

Spec == Init /\ [][Next]_vars

\* maps
maps == x = <<>> /\ (o = none \/ o = <<>>)

\* sets
sets == s # {} \/ n = 0

\* constant
constant == x = <<>> /\ <<x>> = <<r.m>>

\* taken
taken == o = none
==========================================================

---- empty_maps.cfg
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
INVARIANT TypeOK
INVARIANT maps
INVARIANT sets
INVARIANT constant
INVARIANT taken

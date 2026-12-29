-------------------- MODULE partial_maps --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

\* The map without some keys.
Without(map, keys) ==
    CHOOSE f \in {[k \in DOMAIN m \ keys |-> m[k]]: m \in {map}}: TRUE

VARIABLES m, n, t, x
vars == <<m, n, t, x>>

TypeOK ==
    /\ DOMAIN m \subseteq {"ana", "ben"} /\ (\A k \in DOMAIN m: m[k] \in 0..2)
    /\ DOMAIN n \subseteq 0..2 /\ (\A k \in DOMAIN n: DOMAIN n[k] \subseteq {"ana", "ben"} /\ (\A k_1 \in DOMAIN n[k]: n[k][k_1] \in BOOLEAN))
    /\ t \in [{"ana", "ben"} -> 0..1]
    /\ x \in 0..2

Init ==
    /\ m = <<>>
    /\ n = <<>>
    /\ t = [x_1 \in {"ana", "ben"} |-> 0]
    /\ x = 0

Add ==
    /\ \E k \in {"ana", "ben"}:
         /\ \E v \in 0..2:
              /\ m' = (k :> v) @@ m
              /\ UNCHANGED <<n, t, x>>

Inc ==
    /\ "ana" \in DOMAIN m /\ m["ana"] < 2
    /\ Assert("ana" \in DOMAIN m, "m has no such place")
    /\ m' = [m EXCEPT !["ana"] = m["ana"] + 1]
    /\ UNCHANGED <<n, t, x>>

Drop ==
    /\ \E k \in DOMAIN m:
         /\ m' = Without(m, {k})
         /\ UNCHANGED <<n, t, x>>

Nest ==
    /\ \E i \in 0..1:
         /\ Assert(i \in DOMAIN ((i :> ("ana" :> TRUE)) @@ n), "n has no such place")
         /\ n' = [((i :> ("ana" :> TRUE)) @@ n) EXCEPT ![i] = ("ben" :> FALSE) @@ ((i :> ("ana" :> TRUE)) @@ n)[i]]
         /\ UNCHANGED <<m, t, x>>

Clear ==
    /\ m' = <<>>
    /\ n' = <<>>
    /\ UNCHANGED <<t, x>>

Two ==
    /\ m' = ("ben" :> 1) @@ (("ana" :> 0) @@ m)
    /\ x' = Cardinality(DOMAIN (("ben" :> 1) @@ (("ana" :> 0) @@ m)))
    /\ UNCHANGED <<n, t>>

Next ==
    \/ Add
    \/ Inc
    \/ Drop
    \/ Nest
    \/ Clear
    \/ Two

Spec == Init /\ [][Next]_vars

\* a
\* Possible if TLC finds this violated.
a == TypeOK => ~(Cardinality(DOMAIN m) = 2)

\* b
\* Possible if TLC finds this violated.
b == TypeOK => ~(Cardinality(DOMAIN n) = 2)

\* c
c == \A k \in DOMAIN m: m[k] \in 0..2

\* d
d == x # 2

\* e
e == m = <<>> \/ Cardinality(DOMAIN m) > 0
============================================================

---- partial_maps.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT c
INVARIANT d
INVARIANT e

---- partial_maps_a.cfg: a
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT a

---- partial_maps_b.cfg: b
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT b

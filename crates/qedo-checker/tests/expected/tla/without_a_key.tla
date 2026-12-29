-------------------- MODULE without_a_key --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

\* The map without some keys.
Without(map, keys) ==
    CHOOSE f \in {[k \in DOMAIN m \ keys |-> m[k]]: m \in {map}}: TRUE
P == 1..2

VARIABLES full, by, got
vars == <<full, by, got>>

TypeOK ==
    /\ full \in [{"ana", "ben"} -> 0..2]
    /\ DOMAIN by \subseteq P /\ (\A k \in DOMAIN by: by[k] \in 0..2)
    /\ \A c \in P: DOMAIN got[c] \subseteq {"ana", "ben"} /\ (\A k \in DOMAIN got[c]: got[c][k] \in 0..1)

Init ==
    /\ full = ("ben" :> 0) @@ ("ana" :> 0)
    /\ by = <<>>
    /\ got = [self \in P |-> ("ana" :> 0)]

Set(self) ==
    /\ \E n \in {"ana", "ben"}:
         /\ Cardinality(DOMAIN Without(full, {n})) = 1 /\ n \notin DOMAIN Without(full, {n})
         /\ full' = [full EXCEPT ![n] = 1]
         /\ got' = [got EXCEPT ![self] = Without([full EXCEPT ![n] = 1], {n})]
         /\ UNCHANGED by

Drop(self) ==
    /\ got' = [got EXCEPT ![self] = Without(got[self], {"ana"})]
    /\ UNCHANGED <<full, by>>

Copy(self) ==
    /\ \E p \in P:
         /\ LET new_by == (self :> Cardinality(DOMAIN got[self])) @@ Without(by, {p})
            IN  /\ by' = new_by
                /\ UNCHANGED <<full, got>>

Next ==
    \/ \E self \in P: Set(self)
    \/ \E self \in P: Drop(self)
    \/ \E self \in P: Copy(self)

Spec == Init /\ [][Next]_vars

\* others
others == \A p \in P: Cardinality(DOMAIN got[p]) <= 1

\* by
by_2 == \A p \in DOMAIN by: by[p] <= 1

\* none
\* Possible if TLC finds this violated.
none_2 == TypeOK => ~(got[1] = <<>> /\ by = (1 :> 0))
=============================================================

---- without_a_key.cfg
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
INVARIANT TypeOK
INVARIANT others
INVARIANT by_2

---- without_a_key_none_2.cfg: none
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT none_2

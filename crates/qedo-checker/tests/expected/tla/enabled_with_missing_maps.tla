-------------------- MODULE enabled_with_missing_maps --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES maybe, deep, full, n
vars == <<maybe, deep, full, n>>

Can_Maybe ==
    /\ n = 1 /\ maybe # none
    /\ (LET now == (0 :> 1) @@ maybe IN now = now)
    /\ (LET now_1 == ((0 :> 1) @@ maybe)[0] IN now_1 = now_1)
    /\ (LET now_2 == (1 :> ((0 :> 1) @@ maybe)[0]) @@ ((0 :> 1) @@ maybe) IN now_2 = now_2)
Can_Deep ==
    /\ \E i \in {0, 1}:
         /\ n = 1 /\ i \in DOMAIN deep
         /\ i \in DOMAIN deep
         /\ (LET now == (0 :> 1) @@ deep[i] IN now = now)
Can_Either ==
    /\ \E i \in {0, 1}:
         /\ (LET now == i \in DOMAIN deep IN now = now)
         /\ (i \in DOMAIN deep => i \in DOMAIN deep)
         /\ (i \in DOMAIN deep => (LET now_1 == (0 :> 0) @@ deep[i] IN now_1 = now_1))
Can_Full ==
    /\ \E i \in {0, 1}:
         /\ (IF n < 2 THEN n ELSE 0) \in 0..1

TypeOK ==
    /\ maybe = none \/ (DOMAIN maybe \subseteq 0..1 /\ (\A k \in DOMAIN maybe: maybe[k] \in 0..1))
    /\ DOMAIN deep \subseteq 0..1 /\ (\A k \in DOMAIN deep: DOMAIN deep[k] \subseteq 0..1 /\ (\A k_1 \in DOMAIN deep[k]: deep[k][k_1] \in 0..1))
    /\ DOMAIN full = 0..1 /\ (\A k \in DOMAIN full: DOMAIN full[k] \subseteq 0..1 /\ (\A k_1 \in DOMAIN full[k]: full[k][k_1] \in 0..1))
    /\ n \in 0..2

Init ==
    /\ maybe = none
    /\ deep = <<>>
    /\ full = [x \in 0..1 |-> <<>>]
    /\ n = 0

Make ==
    /\ n = 0
    /\ maybe' = <<>>
    /\ deep' = [i \in 0..1 |-> <<>>]
    /\ n' = 1
    /\ UNCHANGED full

Maybe ==
    /\ n = 1 /\ maybe # none
    /\ Assert(maybe # none, "maybe has no such place")
    /\ Assert((0 :> 1) @@ maybe # none, "maybe has no such place")
    /\ maybe' = (1 :> ((0 :> 1) @@ maybe)[0]) @@ ((0 :> 1) @@ maybe)
    /\ UNCHANGED <<deep, full, n>>

Deep ==
    /\ \E i \in {0, 1}:
         /\ n = 1 /\ i \in DOMAIN deep
         /\ Assert(i \in DOMAIN deep, "deep has no such place")
         /\ deep' = [deep EXCEPT ![i] = (0 :> 1) @@ deep[i]]
         /\ n' = 2
         /\ UNCHANGED <<maybe, full>>

Either ==
    /\ \E i \in {0, 1}:
         /\ (i \in DOMAIN deep => Assert(i \in DOMAIN deep, "deep has no such place"))
         /\ deep' = (IF i \in DOMAIN deep THEN [deep EXCEPT ![i] = (0 :> 0) @@ deep[i]] ELSE deep)
         /\ n' = (IF i \in DOMAIN deep THEN n ELSE 1)
         /\ UNCHANGED <<maybe, full>>

Full ==
    /\ \E i \in {0, 1}:
         /\ full' = [full EXCEPT ![i] = ((IF n < 2 THEN n ELSE 0) :> 1) @@ full[i]]
         /\ UNCHANGED <<maybe, deep, n>>

Clear ==
    /\ maybe' = none
    /\ deep' = <<>>
    /\ n' = 0
    /\ UNCHANGED full

Next ==
    \/ Make
    \/ Maybe
    \/ Deep
    \/ Either
    \/ Full
    \/ Clear

Spec == Init /\ [][Next]_vars

\* a map to write to
a_map_to_write_to == Can_Maybe = (maybe # none /\ n = 1)

\* a map in a map
a_map_in_a_map == Can_Deep = (n = 1 /\ deep # <<>>)

\* either
either == Can_Either

\* for each
for_each == Can_Full
=========================================================================

---- enabled_with_missing_maps.cfg
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
INVARIANT TypeOK
INVARIANT a_map_to_write_to
INVARIANT a_map_in_a_map
INVARIANT either
INVARIANT for_each

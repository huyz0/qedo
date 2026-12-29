-------------------- MODULE narrower_partial_map --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none, ana, ben

VARIABLES wide, narrow, n
vars == <<wide, narrow, n>>

TypeOK ==
    /\ DOMAIN wide \subseteq {ana, ben} \cup (0..1) /\ (\A k \in DOMAIN wide: wide[k] \in {ana, ben} \cup (0..1))
    /\ DOMAIN narrow \subseteq 0..1 /\ (\A k \in DOMAIN narrow: narrow[k] \in 0..1)
    /\ n \in 0..1

Init ==
    /\ wide = <<>>
    /\ narrow = <<>>
    /\ n = 0

Number ==
    /\ wide' = (n :> n) @@ wide
    /\ n' = 1 - n
    /\ UNCHANGED narrow

Name ==
    /\ \E k \in {ana, ben}:
         /\ wide' = (k :> 1) @@ wide
         /\ UNCHANGED <<narrow, n>>

Value ==
    /\ \E k \in {ana, ben}:
         /\ wide' = (0 :> k) @@ wide
         /\ UNCHANGED <<narrow, n>>

Move ==
    /\ (\A k \in DOMAIN wide: k \in 0..1 /\ wide[k] \in 0..1)
    /\ wide' = <<>>
    /\ narrow' = wide
    /\ UNCHANGED n

Clear ==
    /\ wide' = <<>>
    /\ UNCHANGED <<narrow, n>>

Next ==
    \/ Number
    \/ Name
    \/ Value
    \/ Move
    \/ Clear

Spec == Init /\ [][Next]_vars

\* moved
\* Possible if TLC finds this violated.
moved == TypeOK => ~(narrow = (1 :> 1) @@ (0 :> 0))

\* fits
fits == \A k \in DOMAIN narrow: narrow[k] \in 0..1
====================================================================

---- narrower_partial_map.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
INVARIANT TypeOK
INVARIANT fits

---- narrower_partial_map_moved.cfg: moved
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT moved

-------------------- MODULE partial_map_or_another --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none, ana, ben

VARIABLES one, boxed, values, keyed, n
vars == <<one, boxed, values, keyed, n>>

TypeOK ==
    /\ (DOMAIN one \subseteq 0..1 /\ (\A k \in DOMAIN one: one[k] \in 0..1)) \/ (DOMAIN one \subseteq {ana, ben} /\ (\A k \in DOMAIN one: one[k] \in {ana, ben}))
    /\ Len(boxed) = 2 /\ ((DOMAIN boxed[1] \subseteq {ana, ben} /\ (\A k \in DOMAIN boxed[1]: boxed[1][k] \in 0..1)) \/ (DOMAIN boxed[1] \subseteq 0..1 /\ (\A k \in DOMAIN boxed[1]: boxed[1][k] \in {ana, ben}))) /\ boxed[2] \in BOOLEAN
    /\ (DOMAIN values \subseteq {ana, ben} /\ (\A k \in DOMAIN values: values[k] \notin {ana, ben} /\ (\A x \in values[k]: x \in 0..1))) \/ (DOMAIN values \subseteq {ana, ben} /\ (\A k \in DOMAIN values: values[k] \in {ana, ben}))
    /\ (\A k \in DOMAIN keyed: (k \notin {ana, ben} /\ (Len(k) = 2 /\ k[1] \in 0..1 /\ k[2] \in BOOLEAN)) /\ keyed[k] \in 0..1) \/ (DOMAIN keyed \subseteq {ana, ben} /\ (\A k \in DOMAIN keyed: keyed[k] \in 0..1))
    /\ n \in 0..1

Init ==
    /\ one = <<>>
    /\ boxed = <<<<>>, TRUE>>
    /\ values = <<>>
    /\ keyed = <<>>
    /\ n = 0

Number ==
    /\ (one = <<>> \/ 0 \in DOMAIN one) = TRUE
    /\ one' = (0 :> n)
    /\ n' = 1 - n
    /\ UNCHANGED <<boxed, values, keyed>>

Name ==
    /\ \E k \in {ana, ben}:
         /\ one' = (k :> ana)
         /\ UNCHANGED <<boxed, values, keyed, n>>

Swap ==
    /\ \E k \in {ana, ben}:
         /\ boxed' = <<IF boxed[2] THEN (n :> k) ELSE (k :> n), ~boxed[2]>>
         /\ UNCHANGED <<one, values, keyed, n>>

Fill ==
    /\ \E k \in {ana, ben}:
         /\ values' = (IF values = <<>> THEN (k :> {n}) ELSE (k :> k))
         /\ keyed' = (IF keyed = <<>> THEN (<<n, TRUE>> :> n) ELSE (k :> n))
         /\ UNCHANGED <<one, boxed, n>>

Clear ==
    /\ one' = <<>>
    /\ UNCHANGED <<boxed, values, keyed, n>>

Next ==
    \/ Number
    \/ Name
    \/ Swap
    \/ Fill
    \/ Clear

Spec == Init /\ [][Next]_vars

\* numbers
\* Possible if TLC finds this violated.
numbers == TypeOK => ~(one = (0 :> 1))

\* names
\* Possible if TLC finds this violated.
names == TypeOK => ~(one = (ben :> ana))

\* boxed
boxed_2 == boxed[1] = <<>> \/ (ana \in DOMAIN boxed[1] \/ ben \in DOMAIN boxed[1]) = boxed[2]

\* not equal
not_equal == one # boxed[1] \/ one = <<>>

\* a set
\* Possible if TLC finds this violated.
a_set == TypeOK => ~(values = (ana :> {1}))

\* a pair
\* Possible if TLC finds this violated.
a_pair == TypeOK => ~(keyed = (<<1, TRUE>> :> 1))
======================================================================

---- partial_map_or_another.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
INVARIANT TypeOK
INVARIANT boxed_2
INVARIANT not_equal

---- partial_map_or_another_numbers.cfg: numbers
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT numbers

---- partial_map_or_another_names.cfg: names
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT names

---- partial_map_or_another_a_set.cfg: a set
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT a_set

---- partial_map_or_another_a_pair.cfg: a pair
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT a_pair

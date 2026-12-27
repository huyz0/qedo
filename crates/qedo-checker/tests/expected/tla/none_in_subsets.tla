-------------------- MODULE none_in_subsets --------------------
\* NoneInSubsets
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

P == 1..2

VARIABLES x, maybe, held
vars == <<x, maybe, held>>

f(s) == s

TypeOK ==
    /\ x \in 0..1
    /\ maybe \in (SUBSET (0..2)) \cup {none}
    /\ held \in [P -> (SUBSET (0..1)) \cup {none}]

Init ==
    /\ x = 0
    /\ maybe = none
    /\ held = [self \in P |-> none]

Go ==
    /\ x' = 1 - x
    /\ maybe' = (IF 1 - x = 1 THEN {1 - x} ELSE none)
    /\ UNCHANGED held

Take(self) ==
    /\ held[self] = none
    /\ held' = [held EXCEPT ![self] = {self - 1}]
    /\ UNCHANGED <<x, maybe>>

Check(self) ==
    /\ held[self] # none
    /\ Assert({held[self]} \subseteq SUBSET {0, 1}, "assertion on line 12 failed")
    /\ held' = [held EXCEPT ![self] = none]
    /\ UNCHANGED <<x, maybe>>

Next ==
    \/ Go
    \/ \E self \in P: Take(self)
    \/ \E self \in P: Check(self)

Spec == Init /\ [][Next]_vars

\* in
in == ((IF maybe # none THEN maybe ELSE {}) \in SUBSET {1, 2} /\ maybe # none) = (x = 1)

\* not in
not_in == ((IF maybe # none THEN maybe ELSE {}) \notin SUBSET {1, 2} \/ maybe = none) = (x = 0)

\* an argument
an_argument == ((IF maybe # none THEN maybe ELSE {}) \in f(SUBSET {1}) /\ maybe # none) = (x = 1)

\* or none
or_none == maybe \in (SUBSET {1}) \cup {none} \/ x = 1

\* guarded
guarded == maybe # none => ({maybe} \subseteq SUBSET {1} /\ {maybe} \ (SUBSET {1}) = {})

\* left out
left_out == {s \in {maybe}: s # none} \subseteq SUBSET {1}

\* in maps
in_maps == maybe # none => (1 :> maybe) \in [{1} -> SUBSET {1}]

\* some keys
some_keys == [p \in {p \in P: held[p] # none} |-> held[p]] \in [{p \in P: held[p] # none} -> SUBSET {0, 1}]
===============================================================

---- none_in_subsets.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT in
INVARIANT not_in
INVARIANT an_argument
INVARIANT or_none
INVARIANT guarded
INVARIANT left_out
INVARIANT in_maps
INVARIANT some_keys

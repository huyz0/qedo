-------------------- MODULE maps_inside --------------------
\* MapsInside
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [kind |-> 0, actor |-> 0, channel |-> 0]

CONSTANT none

VARIABLES x, maybe, was_x
vars == <<x, maybe, was_x>>

A == [{1} -> {}]
B(n) == [{2 + n} -> {}]
C == A
only(n) == [{n} \ {n} -> {n}]
huge == [1..40 -> 0..9]
z0(n) == [{n} -> {}]
z1(n) == z0(n)
z2(n) == z1(n)
z3(n) == z2(n)
z4(n) == z3(n)
z5(n) == z4(n)
z6(n) == z5(n)
z7(n) == z6(n)
z8(n) == z7(n)
z9(n) == z8(n)
z10(n) == z9(n)
z11(n) == z10(n)
z12(n) == z11(n)
z13(n) == z12(n)
z14(n) == z13(n)
z15(n) == z14(n)
z16(n) == z15(n)
z17(n) == z16(n)
z18(n) == z17(n)
z19(n) == z18(n)
z20(n) == z19(n)
z21(n) == z20(n)
z22(n) == z21(n)
n0(n) == n
n1(n) == n0(n)
n2(n) == n1(n)
n3(n) == n2(n)
n4(n) == n3(n)
n5(n) == n4(n)
n6(n) == n5(n)
n7(n) == n6(n)
n8(n) == n7(n)
n9(n) == n8(n)
n10(n) == n9(n)
n11(n) == n10(n)
n12(n) == n11(n)
n13(n) == n12(n)
n14(n) == n13(n)
n15(n) == n14(n)
n16(n) == n15(n)
n17(n) == n16(n)
n18(n) == n17(n)
n19(n) == n18(n)
n20(n) == n19(n)
n21(n) == n20(n)
n22(n) == n21(n)

TypeOK ==
    /\ x \in 0..1
    /\ maybe \in (SUBSET (0..2)) \cup {none}

Init ==
    /\ x = 0
    /\ maybe = none
    /\ was_x = x

\* What the rules need to know about the last step: its events, and
\* whether it was marked as progress.
Record(events, progress) ==
    /\ was_x' = x

Go ==
    /\ x' = 1 - x
    /\ maybe' = (IF 1 - x = 1 THEN {1 - x} ELSE none)
    /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Go"]>>, FALSE)

Next ==
    \/ Go

Spec == Init /\ [][Next]_vars

\* written
written == {f \in [{1} -> {}]: TRUE} = {f \in [{2 + x} -> {}]: TRUE}

\* named
named == {f \in A: TRUE} = {f \in B(x): TRUE} /\ {f \in C: TRUE} = {f \in B(x): TRUE} /\ {f \in C: TRUE} = {f \in B(was_x): TRUE}

\* tuple
tuple == <<{f \in [{1} -> {}]: TRUE}, 1>> = <<{f \in [{2 + x} -> {}]: TRUE}, 1>> /\ <<{f \in A: TRUE}, 1>> = <<{f \in B(x): TRUE}, 1>>

\* set
set == {{f \in [{1} -> {}]: TRUE}} = {{f \in [{2 + x} -> {}]: TRUE}} /\ Cardinality({{f \in A: TRUE}, {f \in B(x): TRUE}}) = 1

\* list
list == <<{f \in [{1} -> {}]: TRUE}>> = <<{f \in [{2 + x} -> {}]: TRUE}>> /\ <<{f \in C: TRUE}>> = <<{f \in B(x): TRUE}>>

\* map
map == (1 :> {f \in [{1} -> {}]: TRUE}) = (1 :> {f \in [{2 + x} -> {}]: TRUE}) /\ (1 :> {f \in A: TRUE}) = (1 :> {f \in B(x): TRUE})

\* subsets
subsets == SUBSET {f \in [{1} -> {}]: TRUE} = SUBSET {f \in [{2 + x} -> {}]: TRUE} /\ SUBSET {f \in A: TRUE} = SUBSET {f \in B(x): TRUE}

\* in
in == {f \in [{1} -> {}]: TRUE} \in {{f \in [{2 + x} -> {}]: TRUE}} /\ {f \in A: TRUE} \in {{f \in B(x): TRUE}}

\* members
members == {{f \in A: TRUE}, {f \in B(x): TRUE}} = {{f \in A: TRUE}} /\ (\E s \in {{f \in A: TRUE}}: s = {f \in B(x): TRUE})

\* values
values == (1 :> {f \in A: TRUE}) \in [{1} -> {{f \in B(x): TRUE}}] /\ {f_1 \in [{1} -> {{f \in A: TRUE}}]: TRUE} = {f_1 \in [{1} -> {{f \in B(x): TRUE}}]: TRUE}

\* keys
keys == {f_1 \in [{{f \in A: TRUE}} -> {1}]: TRUE} = {f_1 \in [{{f \in B(x): TRUE}} -> {1}]: TRUE} /\ ({f \in A: TRUE} :> 1) \in [{{f \in B(x): TRUE}} -> {1}]

\* either
either == (IF x = 1 THEN {f \in A: TRUE} ELSE {f \in B(x): TRUE}) = (IF x = 1 THEN {f \in B(x): TRUE} ELSE {f \in A: TRUE})

\* empty map
empty_map == {f \in only(x): TRUE} = {f \in only(1 - x): TRUE} /\ {{f \in only(0): TRUE}} = {{f \in only(1): TRUE}}

\* subset of
subset_of == {{f \in A: TRUE}} \subseteq {{f \in B(x): TRUE}} /\ SUBSET {f \in A: TRUE} \subseteq SUBSET B(x)

\* without
without == {{f \in A: TRUE}} \ {{f \in B(x): TRUE}} = {} /\ {{f \in A: TRUE}} \cap {{f \in B(x): TRUE}} = {{f \in B(x): TRUE}}

\* big
big == [i \in 1..40 |-> 1] \in huge

\* big before
big_before == [i \in 1..40 |-> 1] \in huge /\ [i \in 1..39 |-> 1] \notin huge

\* many names
many_names == {f \in z22(x): TRUE} = {f \in B(1): TRUE} /\ {{f \in z22(0): TRUE}} = {{f \in z22(1): TRUE}} /\ n22(x) = x

\* none
none_2 == ((IF maybe # none THEN maybe ELSE {}) \in SUBSET {1, 2} /\ maybe # none) = (x = 1) /\ ((IF maybe # none THEN maybe ELSE {}) \notin SUBSET {1, 2} \/ maybe = none) = (x = 0)

\* wrong
wrong == {{f \in A: TRUE}} # {{f \in B(x): TRUE}} \/ x = 0
===========================================================

---- maps_inside.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT written
INVARIANT named
INVARIANT tuple
INVARIANT set
INVARIANT list
INVARIANT map
INVARIANT subsets
INVARIANT in
INVARIANT members
INVARIANT values
INVARIANT keys
INVARIANT either
INVARIANT empty_map
INVARIANT subset_of
INVARIANT without
INVARIANT big
INVARIANT big_before
INVARIANT many_names
INVARIANT none_2
INVARIANT wrong

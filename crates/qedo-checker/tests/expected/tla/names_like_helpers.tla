-------------------- MODULE names_like_helpers --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none, name_a, name_x, name_s, name_S

NameOrder == <<name_a, name_x, name_s, name_S>>
Max(set) ==
    CHOOSE x \in {CHOOSE m \in S: \A n \in S: m >= n: S \in {set}}: TRUE
Before(a, b) ==
    \E i, j \in DOMAIN NameOrder:
        i < j /\ NameOrder[i] = a /\ NameOrder[j] = b
\* The members of a set as a sequence.
Sorted(set, Less(_, _)) ==
    CHOOSE s \in {
        [i \in 1..Cardinality(S) |->
            CHOOSE x \in S: Cardinality({y \in S: Less(y, x)}) = i - 1]: S \in {set}}: TRUE
\* The last of the results: each comes from the one before and an element.
Fold(seq, start, Step(_, _)) ==
    CHOOSE x \in {
        LET f[i \in 0..Len(s)] ==
            IF i = 0 THEN start ELSE CHOOSE y \in {Step(t, s[i]): t \in {f[i - 1]}}: TRUE
        IN  f[Len(s)]: s \in {SubSeq(seq, 1, Len(seq))}}: TRUE

VARIABLES one, others, sum_of
vars == <<one, others, sum_of>>

TypeOK ==
    /\ one \in {name_a, name_x} \cup (0..1)
    /\ others \in SUBSET ({name_s, name_S} \cup (0..1))
    /\ sum_of \in 0..3

Init ==
    /\ one = 0
    /\ others = {}
    /\ sum_of = 0

First_2 ==
    /\ one' = Sorted({name_x, name_a}, LAMBDA a, b: Before(a, b))[1]
    /\ UNCHANGED <<others, sum_of>>

Add ==
    /\ \E o \in {name_s, name_S}:
         /\ others' = others \cup {o}
         /\ UNCHANGED <<one, sum_of>>

Fold_2 ==
    /\ sum_of' = Max({Cardinality(others), Fold(<<1, 2>>, 0, LAMBDA t, i: t + i)})
    /\ UNCHANGED <<one, others>>

Next ==
    \/ First_2
    \/ Add
    \/ Fold_2

Spec == Init /\ [][Next]_vars

\* not a
not_a == one # name_a

\* not both
not_both == others # {name_s, name_S}

\* small
small == sum_of # 3
==================================================================

---- names_like_helpers.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTANT name_a = name_a
CONSTANT name_x = name_x
CONSTANT name_s = name_s
CONSTANT name_S = name_S
INVARIANT TypeOK
INVARIANT not_a
INVARIANT not_both
INVARIANT small

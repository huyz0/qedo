-------------------- MODULE second_for --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [type |-> 0]

CONSTANT none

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
\* The maps in a set as one map. No key is in two of them.
Merged(maps) ==
    CHOOSE f \in {
        [k \in UNION {DOMAIN m: m \in S} |-> (CHOOSE m \in S: k \in DOMAIN m)[k]]:
            S \in {maps}}: TRUE
P == 1..2

VARIABLES x, pair, seen, s, net
vars == <<x, pair, seen, s, net>>

upto(a) == 0..a

TypeOK ==
    /\ x \in 0..3
    /\ pair \in (0..3) \X (0..3)
    /\ seen \in [P \X P -> 0..1]
    /\ s \in [P -> 0..1]
    /\ BagCardinality(net) <= 2 /\ \A m \in DOMAIN net: m \in [type: {"Hi"}, n: 0..1]

Init ==
    /\ x = 0
    /\ pair = <<0, 0>>
    /\ seen = Merged({[k \in {<<x_1, x_2>>: x_2 \in P} |-> LET x_3 == k[2] IN 0]: x_1 \in P})
    /\ s = [self \in P |-> 0]
    /\ net = EmptyBag

Go ==
    /\ x < 3
    /\ \E p \in UNION {{<<a, b>>: b \in {b \in upto(a): b > x}}: a \in {a \in {1, 2}: a # x}}:
         /\ x' = x + 1
         /\ pair' = p
         /\ UNCHANGED <<seen, s, net>>

See ==
    /\ seen' = Merged({[k \in {<<b, a>>: b \in {b \in P: TRUE}} |-> LET b_1 == k[1] IN s[a]]: a \in P})
    /\ UNCHANGED <<x, pair, s, net>>

Send ==
    /\ x = 3
    /\ BagCardinality(net) < 2
    /\ net' = net (+) SetToBag({[type |-> "Hi", n |-> 1]})
    /\ UNCHANGED <<x, pair, seen, s>>

Up(self) ==
    /\ s[self] = 0
    /\ s' = [s EXCEPT ![self] = 1]
    /\ UNCHANGED <<x, pair, seen, net>>

Next ==
    \/ Go
    \/ See
    \/ Send
    \/ \E self \in P: Up(self)

Spec == Init /\ [][Next]_vars

\* a name before it
a_name_before_it == x # 0 \/ UNION {{<<a, b>>: b \in {b \in upto(a): b > 0}}: a \in {a \in {1, 2}: a # x}} = {<<1, 1>>, <<2, 1>>, <<2, 2>>}

\* union
union == UNION {s_1: s_1 \in {{1, 2}, {x}}} = {1, 2, x}

\* list order
list_order == Fold(LET s_1 == <<2, 1>> IN [i \in DOMAIN s_1 |-> LET a == s_1[i] IN LET s_2 == <<x, 1>> IN [i_1 \in DOMAIN s_2 |-> LET b == s_2[i_1] IN (a * 10) + b]], <<>>, LAMBDA a, b: a \o b) = <<20 + x, 21, 10 + x, 11>>

\* the last value for a key
the_last_value_for_a_key == Fold(LET s_1 == <<1, 2>> IN [i \in DOMAIN s_1 |-> LET a == s_1[i] IN [b \in upto(a) |-> a]], <<>>, LAMBDA a, b: [k \in DOMAIN a \cup DOMAIN b |-> IF k \in DOMAIN b THEN b[k] ELSE a[k]]) = (2 :> 2) @@ (1 :> 2) @@ (0 :> 2)

\* keys from both
keys_from_both == Merged({[k \in {<<a, b>>: b \in {x}} |-> LET b_1 == k[2] IN a * b_1]: a \in {1, 2}})[<<2, x>>] = 2 * x

\* three
three == UNION {UNION {{(a + b) + c: c \in {c \in {1, 2}: c > a}}: b \in {1, 2}}: a \in {1, 2}} = {4, 5}

\* same name
same_name == UNION {{a + 1}: a \in {1, 2}} = {2, 3}

\* two names
two_names == Cardinality(UNION {{<<a, b, c>>: c \in {1, 2}}: <<a, b>> \in ({1, 2}) \X ({1, 2})}) = 8

\* a condition before it
a_condition_before_it == UNION {{s[a]: b \in P}: a \in {a \in P: s[a] > 1}} = {}

\* nothing
nothing == Fold(LET s_1 == Sorted({}, LAMBDA a, b: a < b) IN [i \in DOMAIN s_1 |-> LET k == s_1[i] IN [k_1 \in {k: v \in {1, 2}} |-> LET v_2 == CHOOSE v \in {1, 2}: k = k_1 /\ \A v_1 \in {1, 2}: k = k_1 => ~(v < v_1) IN v_2]], <<>>, LAMBDA a, b: [k \in DOMAIN a \cup DOMAIN b |-> IF k \in DOMAIN b THEN b[k] ELSE a[k]]) = <<>> /\ Fold(LET s_1 == <<1, 2>> IN [i \in DOMAIN s_1 |-> LET k == s_1[i] IN <<>>], <<>>, LAMBDA a, b: a \o b) = <<>>

\* messages
messages == UNION {{<<m, i>>: m \in BagToSet(net)}: i \in 0..1} = UNION {{<<m, i>>: i \in 0..1}: m \in BagToSet(net)}

\* seen
seen_2 == \A a, b \in P: seen[<<a, b>>] <= s[b]

\* three names in a key
three_names_in_a_key == Cardinality(DOMAIN Merged({Merged({[k \in {<<a, b, c>>: c \in P} |-> LET c_1 == k[3] IN s[a]]: b \in P}): a \in P})) = 8

\* a key made of a name
a_key_made_of_a_name == [k \in {<<a - a, 1>>: a \in {1, 2}} |-> LET a_2 == CHOOSE a \in {1, 2}: <<a - a, 1>> = k /\ \A a_1 \in {1, 2}: <<a_1 - a_1, 1>> = k => ~(a < a_1) IN a_2] = (<<0, 1>> :> 2)

\* wrong
wrong == UNION {{a, x}: a \in {1, 2}} = {1, 2}
==========================================================

---- second_for.cfg
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
INVARIANT TypeOK
INVARIANT a_name_before_it
INVARIANT union
INVARIANT list_order
INVARIANT the_last_value_for_a_key
INVARIANT keys_from_both
INVARIANT three
INVARIANT same_name
INVARIANT two_names
INVARIANT a_condition_before_it
INVARIANT nothing
INVARIANT messages
INVARIANT seen_2
INVARIANT three_names_in_a_key
INVARIANT a_key_made_of_a_name
INVARIANT wrong

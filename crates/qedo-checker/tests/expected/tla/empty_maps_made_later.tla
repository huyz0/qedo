-------------------- MODULE empty_maps_made_later --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [type |-> 0]

CONSTANT none

NameOrder == <<"ana", "ben">>
Elems(seq) == UNION {{s[i]: i \in DOMAIN s}: s \in {seq}}
Before(a, b) ==
    \E i, j \in DOMAIN NameOrder:
        i < j /\ NameOrder[i] = a /\ NameOrder[j] = b
\* The last of the results: each comes from the one before and an element.
Fold(seq, start, Step(_, _)) ==
    CHOOSE x \in {
        LET f[i \in 0..Len(s)] ==
            IF i = 0 THEN start ELSE CHOOSE y \in {Step(t, s[i]): t \in {f[i - 1]}}: TRUE
        IN  f[Len(s)]: s \in {SubSeq(seq, 1, Len(seq))}}: TRUE
RECURSIVE Closure(_)
Closure(set) ==
    CHOOSE C \in {
        IF p[2] \subseteq p[1] THEN p[1] ELSE Closure(p[1] \cup p[2]):
            p \in {
                <<R, {<<q[1][1], q[2][2]>>: q \in {q \in R \X R: q[1][2] = q[2][1]}}>>:
                    R \in {set}}}: TRUE
\* The map without some keys.
Without(map, keys) ==
    CHOOSE f \in {[k \in DOMAIN m \ keys |-> m[k]]: m \in {map}}: TRUE

VARIABLES t, p, l, s, g, b, begin
vars == <<t, p, l, s, g, b, begin>>

none_yet == ("ana" :> {}) @@ ("ben" :> {})
start(n) == <<{}, n>>
get(q) == IF q = none THEN <<>> ELSE q
head(q) == IF q = <<>> THEN <<>> ELSE q[1]

TypeOK ==
    /\ DOMAIN t = {"ana", "ben"} /\ (\A k \in DOMAIN t: DOMAIN t[k] \subseteq {"ana", "ben"} /\ (\A k_1 \in DOMAIN t[k]: t[k][k_1] \in 0..1))
    /\ Len(p) = 2 /\ (DOMAIN p[1] \subseteq {"ana", "ben"} /\ (\A k \in DOMAIN p[1]: p[1][k] \in 0..1)) /\ p[2] \in 0..1
    /\ Len(l) <= 2 /\ (\A i \in DOMAIN l: DOMAIN l[i] \subseteq {"ana", "ben"} /\ (\A k \in DOMAIN l[i]: l[i][k] \in 0..1))
    /\ (\A x \in s: Len(x) = 2 /\ (DOMAIN x[1] \subseteq {"ana", "ben"} /\ (\A k \in DOMAIN x[1]: x[1][k] \in 0..1)) /\ x[2] \in 0..1)
    /\ (g.type = "Go" /\ (DOMAIN g.f \subseteq {"ana", "ben"} /\ (\A k \in DOMAIN g.f: g.f[k] \in 0..1))) \/ g.type = "Stop"
    /\ b \in 0..1
    /\ begin \in {<<{}, 0>>, <<{}, 1>>}

Init ==
    /\ t = [x \in {"ana", "ben"} |-> <<>>]
    /\ p = (CHOOSE y \in {<<<<>>, x[2]>>: x \in {start(0)}}: TRUE)
    /\ l = (LET s_1 == <<0, 1>> IN [i \in DOMAIN s_1 |-> LET x == s_1[i] IN <<>>])
    /\ s = {}
    /\ g = [type |-> "Stop"]
    /\ b = 0
    /\ begin = <<{}, 1>>

Grow ==
    /\ \E k \in {"ana", "ben"}:
         /\ t' = [t EXCEPT ![k] = (k :> 1) @@ t[k]]
         /\ p' = [p EXCEPT ![1] = (k :> 1) @@ p[1]]
         /\ b' = 1 - b
         /\ UNCHANGED <<l, s, g, begin>>

Clear ==
    /\ t' = ([k \in DOMAIN none_yet |-> <<>>])
    /\ p' = (CHOOSE y \in {<<<<>>, x[2]>>: x \in {start(b)}}: TRUE)
    /\ l' = <<<<>>>> \o Tail(l)
    /\ s' = {(CHOOSE y_1 \in {<<<<>>, x_1[2]>>: x_1 \in {start(b)}}: TRUE)} \cup s
    /\ UNCHANGED <<g, b, begin>>

Send ==
    /\ s' = s \cup {<<("ana" :> 1), 0>>}
    /\ g' = [type |-> "Go", f |-> <<>>]
    /\ UNCHANGED <<t, p, l, b, begin>>

Pick ==
    /\ \E e \in {(CHOOSE y \in {<<<<>>, x[2]>>: x \in {start(b)}}: TRUE), <<("ana" :> 1), 0>>}:
         /\ e \notin s
         /\ p' = e
         /\ UNCHANGED <<t, l, s, g, b, begin>>

Fold_2 ==
    /\ t' = Fold(<<"ana", "ben">>, t, LAMBDA f, k: ([k_1 \in DOMAIN none_yet |-> <<>>]))
    /\ UNCHANGED <<p, l, s, g, b, begin>>

Start ==
    /\ \E e \in {(<<<<>>, begin[2]>>), <<t["ana"], b>>}:
         /\ p' = (<<<<>>, begin[2]>>)
         /\ UNCHANGED <<t, l, s, g, b, begin>>

Next ==
    \/ Grow
    \/ Clear
    \/ Send
    \/ Pick
    \/ Fold_2
    \/ Start

Spec == Init /\ [][Next]_vars

\* in a list
in_a_list == <<(CHOOSE y \in {<<<<>>, x[2]>>: x \in {start(b)}}: TRUE)>> # <<p>> \/ p = <<<<>>, b>>

\* in a set
\* Possible if TLC finds this violated.
in_a_set == TypeOK => ~({(CHOOSE y \in {<<<<>>, x[2]>>: x \in {start(b)}}: TRUE), p} = {(CHOOSE y \in {<<<<>>, x[2]>>: x \in {start(0)}}: TRUE)})

\* as a key
as_a_key == (CHOOSE y \in {(CHOOSE y_1 \in {[k \in {pair[1]: pair \in x_1} |-> (CHOOSE pair \in x_1: pair[1] = k)[2]]: x_1 \in {{<<<<>>, x[old]>>: old \in DOMAIN x}}}: TRUE): x \in {(({} :> b))}}: TRUE) = (t["ana"] :> b) \/ t["ana"] # <<>>

\* in a pair as a key
\* Possible if TLC finds this violated.
in_a_pair_as_a_key == TypeOK => ~((CHOOSE y \in {(CHOOSE y_1 \in {[k \in {pair[1]: pair \in x_1} |-> (CHOOSE pair \in x_1: pair[1] = k)[2]]: x_1 \in {{<<(<<<<>>, old[2]>>), x[old]>>: old \in DOMAIN x}}}: TRUE): x \in {((<<{}, Cardinality(DOMAIN p[1])>> :> 1))}}: TRUE) = (<<t["ben"], 0>> :> 1))

\* pairs
pairs == Closure({(<<x[1], <<>>>>): x \in {<<t["ana"], {}>>}}) # {} /\ <<t["ana"], <<>>>> \in Closure({(<<x[1], <<>>>>): x \in {<<t["ana"], {}>>}})

\* folded
folded == Fold(<<"ana", "ben">>, ([k \in DOMAIN none_yet |-> <<>>]), LAMBDA f_1, k: t) = t

\* by value
by_value == Cardinality(DOMAIN [k_2 \in {t[k]: k \in DOMAIN t} |-> LET k_3 == CHOOSE k \in DOMAIN t: t[k] = k_2 /\ \A k_1 \in DOMAIN t: t[k_1] = k_2 => ~Before(k, k_1) IN k_3]) <= 2

\* keys and values
\* Possible if TLC finds this violated.
keys_and_values == TypeOK => ~([k_2 \in {b * k: k \in DOMAIN ((0 :> 1))} |-> LET k_3 == CHOOSE k \in DOMAIN ((0 :> 1)): b * k = k_2 /\ \A k_1 \in DOMAIN ((0 :> 1)): b * k_1 = k_2 => ~(k < k_1) IN k_3] = (0 :> 0))

\* for a wider one
for_a_wider_one == get(IF b = 0 THEN p[1] ELSE none) # ("ana" :> 0)

\* for none
for_none == get(none) = <<>> /\ Cardinality(DOMAIN get(none)) = 0

\* for a list
for_a_list == head(l) = <<>> /\ head(<<>>) = <<>>

\* in alike
in_alike == p[1] \in Elems(<<<<>>>>) \/ "ana" \in DOMAIN p[1] \/ "ben" \in DOMAIN p[1]

\* in keys
in_keys == t["ana"] \in DOMAIN (CHOOSE y \in {(CHOOSE y_1 \in {[k \in {pair[1]: pair \in x_1} |-> (CHOOSE pair \in x_1: pair[1] = k)[2]]: x_1 \in {{<<<<>>, x[old]>>: old \in DOMAIN x}}}: TRUE): x \in {(({} :> 0))}}: TRUE) \/ "ana" \in DOMAIN t["ana"]

\* at a key
at_a_key == t["ana"] # <<>> \/ (CHOOSE y \in {(CHOOSE y_1 \in {[k \in {pair[1]: pair \in x_1} |-> (CHOOSE pair \in x_1: pair[1] = k)[2]]: x_1 \in {{<<<<>>, x[old]>>: old \in DOMAIN x}}}: TRUE): x \in {(({} :> 1))}}: TRUE)[t["ana"]] = 1

\* without a key
without_a_key == t["ana"] # <<>> \/ Without((CHOOSE y \in {(CHOOSE y_1 \in {[k \in {pair[1]: pair \in x_1} |-> (CHOOSE pair \in x_1: pair[1] = k)[2]]: x_1 \in {{<<<<>>, x[old]>>: old \in DOMAIN x}}}: TRUE): x \in {(({} :> 1))}}: TRUE), {t["ana"]}) = <<>>

\* deep keys
deep_keys == (CHOOSE y \in {(CHOOSE y_2 \in {[k \in {pair_1[1]: pair_1 \in x_2} |-> (CHOOSE pair_1 \in x_2: pair_1[1] = k)[2]]: x_2 \in {{<<(<<((CHOOSE y_1 \in {[k_1 \in {pair[1]: pair \in x_1} |-> (CHOOSE pair \in x_1: pair[1] = k_1)[2]]: x_1 \in {{<<(<<<<>>, old_1[2]>>), old[1][old_1]>>: old_1 \in DOMAIN old[1]}}}: TRUE)), old[2]>>), x[old]>>: old \in DOMAIN x}}}: TRUE): x \in {((<<(<<{}, b>> :> 0), b>> :> 0))}}: TRUE) # (<<(<<t["ana"], b>> :> 0), b>> :> 0) \/ t["ana"] = <<>>
=====================================================================

---- empty_maps_made_later.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT in_a_list
INVARIANT as_a_key
INVARIANT pairs
INVARIANT folded
INVARIANT by_value
INVARIANT for_a_wider_one
INVARIANT for_none
INVARIANT for_a_list
INVARIANT in_alike
INVARIANT in_keys
INVARIANT at_a_key
INVARIANT without_a_key
INVARIANT deep_keys

---- empty_maps_made_later_in_a_set.cfg: in a set
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT in_a_set

---- empty_maps_made_later_in_a_pair_as_a_key.cfg: in a pair as a key
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT in_a_pair_as_a_key

---- empty_maps_made_later_keys_and_values.cfg: keys and values
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT keys_and_values

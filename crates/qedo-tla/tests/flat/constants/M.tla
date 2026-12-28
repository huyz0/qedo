---- MODULE M ----
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC
CONSTANT N
ASSUME Named == N > 2
ASSUME PrintT(<<"sets", {x \in 0..N : x > 1}, {x + y : x, y \in 1..2}, SUBSET {1, 2}, UNION {{1}, {2}}>>)
ASSUME PrintT(<<"tuples", {a + b : <<a, b>> \in {<<1, 2>>, <<3, 4>>}}, {<<c, d>> \in {1} \X {2, 3} : d > 2}>>)
ASSUME PrintT(<<"records", [a |-> 1, b |-> "x"], [a : {1, 2}, b : {TRUE}], [a |-> [b |-> 3]].a.b>>)
ASSUME PrintT(<<"changes", [[a |-> 1, b |-> <<5, 6>>] EXCEPT !.a = @ + 1, !.b[2] = @ * N], [[x \in 1..2 |-> x] EXCEPT ![1] = LET q == @ IN q - 7]>>)
ASSUME PrintT(<<"choose", CHOOSE x \in 1..9 : x * x = 49, CHOOSE <<e, f>> \in {<<1, 5>>, <<2, 6>>} : e = 2>>)
ASSUME PrintT(<<"cases", CASE N = 1 -> "one" [] N = 3 -> "three", CASE FALSE -> 1 [] OTHER -> 2, IF N > 2 THEN 1 ELSE 2>>)
ASSUME PrintT(<<"signs", -N, 7 - -2, 2 ^ 5, 7 \div 2, -7 % 3, <<1>> \o <<2>>, 1 :> 2 @@ 3 :> 4, 1..3>>)
ASSUME PrintT(<<"functions", [{1} -> {2, 3}], DOMAIN <<4, 5>>, [x, y \in 1..2 |-> x * y][2, 2], [<<g, h>> \in {<<1, 2>>} |-> g - h]>>)
ASSUME PrintT(<<"words", BOOLEAN, TRUE /\ FALSE, TRUE => FALSE, ~TRUE, "a" \in STRING, 1 \notin {1}, {1} \subseteq {1, 2}, {1, 2} \ {1}>>)
ASSUME \A x \in 1..2, y \in {3} : \E z \in 1..5 : /\ z = x + y
                                                    /\ \/ z > 3
                                                       \/ FALSE
Fold(Op(_, _), start, set) ==
  LET RECURSIVE Go(_, _)
      Go(sum, left) == IF left = {} THEN sum ELSE LET x == CHOOSE x \in left : TRUE IN Go(Op(sum, x), left \ {x})
  IN  Go(start, set)
Fact[n \in 0..5] == IF n = 0 THEN 1 ELSE n * Fact[n - 1]
ASSUME PrintT(<<"folds", Fold(LAMBDA a, b : a + b, 0, 1..4), Fold(+, 1, 1..4), Fold(\cup, {}, {{1}, {2}}), Fact[5]>>)
ASSUME PrintT(<<"bags", BagToSet(SetToBag({1, 2})), Len(<<1, 2>>), Cardinality({1, 1}), Named>>)
====

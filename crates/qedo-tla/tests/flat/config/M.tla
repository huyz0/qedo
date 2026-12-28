---- MODULE M ----
EXTENDS A, B, TLC
CONSTANTS One, Set, Op(_), Replaced, Fun(_), Named
VARIABLE v
I == INSTANCE A WITH N <- 100
J(n) == INSTANCE B WITH Q <- n
BigK == N + 50
Few == 0..4
NewF(a, b) == a * b + K
FromI(n, x) == <<"new", n, x, N>>
ThreeN == N + 3
Double(x) == x * 2
Seven == 7
Hide == 80
Off == v = 99
Init == v = 0
Next ==
  /\ v' = 1 - v
  /\ PrintT(<<"constants", N, One, Set, Op(4), Replaced, Fun(5), Named>>)
  /\ PrintT(<<"main", K, F(2, 3), UsesHidden, UsesK(1), SmallNat, Seven>>)
  /\ PrintT(<<"instance", I!K, I!F(2, 3), I!UsesHidden, I!UsesK(1), I!SmallNat>>)
  /\ PrintT(<<"names", GetN(1), J(5)!GetN(2)>>)
Inv == v \in {0, 1}
See == <<v, One>>
Swaps == Permutations(Set)
Limit == v < 5
Steps == v' < 5
Post == TRUE
Al == [v |-> v, twice |-> 2 * v]
====

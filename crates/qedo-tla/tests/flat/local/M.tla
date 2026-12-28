---- MODULE M ----
\* Lines with `[M]` for definitions that come through `LOCAL` and named instances.
EXTENDS Naturals, TLC, B
D == 7
E == 8
G == 9
I == INSTANCE C WITH N <- 2
K == INSTANCE P WITH N <- 3
L == INSTANCE R
O == INSTANCE R
VARIABLE v
---- MODULE Inner ----
H == 1
Two == <<H, H>>
====
INSTANCE Inner
Init == v = 0
Next ==
  /\ v' = 1 - v
  /\ PrintT(<<"local", I!Y, F>>)
  /\ PrintT(<<"named", K!S, K!J!S, K!Pair>>)
  /\ PrintT(<<"inner", H, Two>>)
  /\ PrintT(<<"free", L!T, O!T, L!U>>)
====

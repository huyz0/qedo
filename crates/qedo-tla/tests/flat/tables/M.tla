---- MODULE M ----
EXTENDS Naturals, TLC
CONSTANTS Table(_, _), Op(_)
Defined(x) == x
I(k) == INSTANCE A WITH N <- k
Apply(F(_), x) == F(x)
Both(F(_, _), x, y) == F(x, y)
ASSUME PrintT(<<"tables", Table(1, 2), Table(2, 1), Defined({1}), Defined({1, 2})>>)
ASSUME PrintT(<<"arguments", Apply(Defined, {1}), Apply(Op, 3), Both(I!F, 5, 1), I(5)!F(2)>>)
====

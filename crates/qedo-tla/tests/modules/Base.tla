---- MODULE Base ----
\* Definitions of every kind, and uses of them.
EXTENDS Integers, Sequences
CONSTANTS Limit, Value, Op(_), Both(_, _)
VARIABLES big, small

vars == <<big, small>>
Twice(x) == x + x
Apply(F(_), x) == F(x) + Limit
Fold(F(_, _), x) == F(x, F(x, 1))
a ++ b == <<a, b>>
a \oplus b == a ++ b
a %% b == b
Hidden == 1
LOCAL Own(x) == Hidden + x
Uses == Own(2) + Twice(Hidden) - Hidden

RECURSIVE Even(_), Odd(_)
Even(n) == IF n = 0 THEN TRUE ELSE Odd(n - 1)
Odd(n) == IF n = 0 THEN FALSE ELSE Even(n - 1)
RECURSIVE Many(_, _)
Many(F(_), n) == IF n = 0 THEN 0 ELSE F(Many(F, n - 1))
RECURSIVE Shown(_)
LOCAL Shown(n) == n

Fact[n \in Nat] == IF n = 0 THEN 1 ELSE n * Fact[n - 1]
Flat[x \in Value, <<y, z>> \in Value \X Value] == x + y + z

Higher ==
  <<Apply(Twice, 2), Apply(LAMBDA x : x + Hidden, 2), Apply(Op, 1), Apply(-., 1),
    Fold(+, 1), Fold(++, 1), Fold(\oplus, 2), Fold(Both, 1), Fold(\cup, {}),
    Fold(LAMBDA x, y : x + y, 3), Apply(DOMAIN, <<>>)>>

ASSUME Positive == Limit > 0
ASSUME Limit \in Nat /\ Op(1) = 1
Known == Positive
THEOREM Fine == Uses = Uses
AlsoKnown == Fine
====

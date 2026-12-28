---- MODULE A ----
EXTENDS Naturals
CONSTANT N
K == 7
LOCAL Hidden == 8
F(x, y) == x + y + K
UsesHidden == Hidden + N
UsesK(x) == K + N + x
SmallNat == {x \in 0..9 : x \in Nat}
====

---- MODULE Instances ----
EXTENDS Integers
CONSTANTS C, Set
VARIABLES x, y
F(n) == n + 1

Same == INSTANCE Small
Given == INSTANCE Small WITH C <- C + 1, x <- <<x, y>>, F <- LAMBDA n : n + C
Signs == INSTANCE Small WITH F <- -., C <- C
Param(C2, F2(_)) == INSTANCE Small WITH C <- C2, F <- F2
Implied(p) == INSTANCE Smaller WITH c <- p
c == 5
ByName == INSTANCE Smaller

Uses ==
  <<Same!Next, Given!Next, Given!Plus(1), Param(1, F)!Plus(2), Param(1, LAMBDA n : n)!Init,
    Implied(Set)!Sum(2), ByName!Sum(1), Given!Local!Id(3), Param(1, F)!Local!Sum(x),
    ByName!Chosen(F), Implied(1)!Chosen(LAMBDA n : n + x)>>
Operators == ByName!Chosen(Same!Plus)

INSTANCE Tools
LOCAL INSTANCE FiniteSets
B == INSTANCE Bags
Named == INSTANCE Naturals
More == <<Max(1, 2), Len(<<>>), Cardinality(Set), B!EmptyBag, Named!+(1, 2), Named!Nat>>

InLet(q) ==
  LET I == INSTANCE Smaller WITH c <- q
      J(r) == INSTANCE Smaller WITH c <- q + r
  IN  I!Sum(1) + J(q)!Sum(2)
====

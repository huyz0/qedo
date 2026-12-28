---- MODULE M ----
\* `[M]` in the `.cfg` file is for the uses in a module, not for the text that another one shares.
EXTENDS Naturals, TLC
CONSTANT N
VARIABLE v
INSTANCE C
I == INSTANCE A
J == INSTANCE A WITH N <- 3
D == 100
E == 200
G == 7
a !! b == a + b
Minus(a, b) == 10 * a - b
Plus(a, b) == a
Init == v = 0
Next ==
  /\ v' = 1 - v
  /\ PrintT(<<"values", Max, Twice, Small(50), Deep>>)
  /\ PrintT(<<"of A", I!Max, I!Mine, J!Max, J!Mine, J!Deep, J!Twice>>)
  /\ PrintT(<<"shared", I!Few, Few>>)
  /\ PrintT(<<"signs", 3 !! 4, Plus(3, 4)>>)
====

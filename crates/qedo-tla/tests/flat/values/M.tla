---- MODULE M ----
EXTENDS Integers, Sequences, TLC
CONSTANTS One, Same, Op(_), Given, Whole, Holds
VARIABLE v
Two == 2
Add(a, b) == a + b
Is == Two < 3
D == 5
Kept == 6
Next3(n) == n + 3
\* What stands for the constants of A is of each kind.
Number == INSTANCE A WITH C <- 7, F <- Add
Text == INSTANCE A WITH C <- "text", F <- LAMBDA a, b : <<a, b, One>>
Constant == INSTANCE A WITH C <- One, F <- +
Applied == INSTANCE A WITH C <- Op(3), F <- \o
Name == INSTANCE A WITH C <- Two, F <- Add
Sum == INSTANCE A WITH C <- One + Two, F <- -
Union == INSTANCE A WITH C <- {One} \cup {Two}, F <- Add
Param(p) == INSTANCE A WITH C <- p, F <- LAMBDA a, b : a + b * p
Item(p, G(_)) == INSTANCE A WITH C <- G(p), F <- Add
Call(p) == INSTANCE A WITH C <- Add(p, 1), F <- Add
Through == INSTANCE A WITH C <- Param(40)!Get, F <- Add
Inside == INSTANCE A WITH C <- Number!Get, F <- Text!Use
Init == v = 0
Next ==
  /\ v' = 1 - v
  /\ PrintT(<<"values", Number!Get, Text!Get, Constant!Get, Applied!Get, Name!Get, Sum!Get>>)
  /\ PrintT(<<"used", Number!Use(1, 2), Text!Use(1, 2), Constant!Use(1, 2), Name!Use(1, 2), Sum!Use(1, 2)>>)
  /\ PrintT(<<"lists", Applied!Use(<<1>>, <<2>>)>>)
  /\ PrintT(<<"language", Union!Get>>)
  /\ PrintT(<<"with", Param(3)!Get, Param(3)!Use(1, 2), Item(4, Op)!Get, Call(5)!Get, Call(5)!Use(1, 2)>>)
  /\ PrintT(<<"through", Through!Get, Inside!Get, Inside!Use(1, 2)>>)
  /\ PrintT(<<"given", Same, Given, Whole>>)
====

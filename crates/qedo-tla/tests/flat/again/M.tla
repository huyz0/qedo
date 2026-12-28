---- MODULE M ----
EXTENDS A, B, C, TLC
VARIABLE v
\* `y` in the replacement `D` is a name of the instance around the one with `K`.
J == INSTANCE B WITH y <- 3, w <- <<v>>
P(k) == INSTANCE B WITH y <- k, w <- v + k
D == ENABLED (y' = 5)
E == ENABLED (w' = <<9>> /\ x' = 8 /\ UNCHANGED y)
S == INSTANCE C WITH a <- b, b <- a
\* This `LET` is open again when `Count` leads back to it, with the constants the other way round.
Turn(n) ==
  LET T == INSTANCE C WITH a <- b, b <- a
      now == <<a, b, T!Pair>>
  IN  IF n = 0 THEN <<now>> ELSE <<now, T!Down(n), T!Pair>>
Init == v = 1 /\ x = 1 /\ y = 1 /\ w = 1
Next ==
  /\ v' = 3 - v
  /\ UNCHANGED <<x, y, w>>
  /\ PrintT(<<"free", J!Both, P(4)!Both>>)
  /\ PrintT(<<"again", S!Down(3), Down(3)>>)
====

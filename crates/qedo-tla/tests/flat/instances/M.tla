---- MODULE M ----
EXTENDS Naturals, Sequences, TLC
VARIABLES v, w
Low == 7
Plus(n) == n + 1
Two == INSTANCE Cell WITH Next <- Plus, here <- v, there <- w
Same == INSTANCE Cell WITH Low <- 0, Next <- LAMBDA n : (n + 2) % 3, here <- v, there <- v
Fixed == INSTANCE Cell WITH Next <- Plus, here <- v + w, there <- 5
At(here, d) == INSTANCE Cell WITH Low <- d, Next <- LAMBDA n : n * here, there <- w
INSTANCE Cell WITH Low <- 1, Next <- Two!Down, here <- w, there <- v
Inside(n) ==
  LET k == n + 1
      I == INSTANCE Cell WITH Low <- k, Next <- LAMBDA n1 : n1 + n, here <- n, there <- k + v
      J(m) == INSTANCE Cell WITH Low <- m + n, Next <- I!Above, here <- k, there <- m
      unused == n
  IN  <<I!sum, I!after, J(3)!sum, J(k)!after, I!P!sees, J(1)!Q(2)!sees, J(1)!Best(I!Above), k>>
\* `n` and the `LET` stand in copies of themselves.
Twice(n) == IF n = 0 THEN <<>> ELSE Append(Inside(n), Inside(n - 1))
Apply(F(_), x) == F(x)
Init == v = 0 /\ w = 1
Next ==
  /\ v' = (v + 1) % 3 /\ w' = (w + 2) % 5
  /\ PrintT(<<"two", Two!sum, Two!after, Two!canDiffer, Two!sumLater, Two!Above(8), Two!f>>)
  /\ PrintT(<<"same", Same!sum, Same!after, Same!canDiffer, Same!sumLater, Same!Step, Same!Swap>>)
  /\ PrintT(<<"fixed", Fixed!sum, Fixed!after, Fixed!canDiffer, Fixed!sumLater, Fixed!Down(9)>>)
  /\ PrintT(<<"at", At(3, 2)!sum, At(5, 9)!after, At(2, 1)!canDiffer, At(1, 0)!Best(Two!Above)>>)
  /\ PrintT(<<"main", sum, after, canDiffer, sumLater, P!sees, P!canChange, Q(6)!sees>>)
  /\ PrintT(<<"parts", Two!P!sees, Two!P!canChange, Same!P!canChange, Same!Q(v)!canChange>>)
  /\ PrintT(<<"let", Inside(4), Twice(2)>>)
  /\ PrintT(<<"apply", Apply(LAMBDA x : At(x, 1)!sum, 4), Apply(Two!Above, w), Apply(Same!Down, 1)>>)
Spec == Init /\ [][Next]_<<v, w>>
====

---- MODULE A ----
EXTENDS Integers
CONSTANT c
VARIABLE z
Set(v, n) == v' = n
Up == \/ z < c + 1 /\ Set(z, z + 1)
      \/ LET q == z + c IN z = c + 1 /\ Set(z, q - 2)
====

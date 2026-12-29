---- MODULE A ----
EXTENDS Naturals
VARIABLE z
Up == z < 1 /\ z' = z + 1
Turn == Up \/ (z = 1 /\ z' = 0)
====

---- MODULE A ----
EXTENDS Naturals
VARIABLE z
Fine == WF_z(z' = z + 1)
Below(m) == z < m
Low == Below(2)
====

---- MODULE A ----
EXTENDS Naturals
CONSTANT Most
VARIABLE x
Up == x' = IF x = Most THEN 0 ELSE x + 1
Can == ENABLED (x' = Most)
Spec == x = 0 /\ [][Up]_x /\ WF_x(Up)
====

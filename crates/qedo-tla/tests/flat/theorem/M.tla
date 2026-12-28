---- MODULE M ----
EXTENDS Naturals
VARIABLES h, m
INSTANCE Clock WITH hour <- h
Outer == INSTANCE Clock WITH hour <- (h + 2 * m) % 3
Both == h' = (h + 1) % 3 /\ m' = m
All == Init /\ m = 0 /\ [][Both]_<<h, m>> /\ WF_<<h, m>>(Both)
Safe == h < 3
Refines == Outer!Spec /\ Spec
====

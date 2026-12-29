---- MODULE M ----
\* The variable of `A` is no variable here, so fairness has a new value of its own.
EXTENDS Naturals
VARIABLES v
C == INSTANCE A WITH x <- v \div 2, Most <- 3
Init == v = 0
Next == v' = (v + 1) % 8
Spec == Init /\ [][Next]_v /\ WF_v(Next)
Lower == C!Spec
Can == [](C!Can)
====

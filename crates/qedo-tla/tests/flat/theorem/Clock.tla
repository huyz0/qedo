---- MODULE Clock ----
EXTENDS Naturals
VARIABLE hour
Init == hour \in 0..2
Next == hour' = (hour + 1) % 3
Spec == Init /\ [][Next]_hour /\ WF_hour(Next)
Ticks == []<>(hour = 0)
THEOREM Live == Spec => Ticks
====

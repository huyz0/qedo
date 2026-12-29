---- MODULE M ----
\* All forms of a step that are taken apart, and some that stay whole.
EXTENDS Naturals, Sequences
VARIABLES queue, x

vars == <<queue, x>>
Init == queue = <<>> /\ x = 0

\* The set makes sense only after the condition.
Take == queue # <<>> /\ \E n \in 0..Head(queue) : /\ x' = n
                                                 /\ queue' = Tail(queue)
Put(n) == Len(queue) < 2 /\ queue' = Append(queue, n) /\ (UNCHANGED x \/ x' = n)
Drop == IF queue = <<>> THEN x' = 0 /\ UNCHANGED queue
                        ELSE \/ queue' = <<>> /\ x' = 1
                             \/ queue' = Tail(queue) /\ UNCHANGED x
Kinds == CASE x = 0 -> (x' = 1 \/ x' = 2) /\ UNCHANGED queue
           [] x < 2 -> x' = 0 /\ UNCHANGED queue
           [] OTHER -> UNCHANGED vars
\* These stay whole.
Whole == /\ IF x = 1 THEN x' = 2 ELSE x' = 1
         /\ x = 1 \/ x = 2
         /\ \A i \in {1} : queue' = queue
Maybe == [x > 1 /\ x' = 0]_x /\ <<queue' = <<x>>>>_queue
Let == LET next == x + 1 set(n) == x' = n IN x < 2 /\ (set(next) \/ set(0)) /\ UNCHANGED queue

Next == \/ Take
        \/ \E n \in 1..2 : Put(n)
        \/ Drop \/ Kinds \/ Whole
        \/ Maybe
        \/ Let
Spec == Init /\ [][Next]_vars /\ WF_vars(Take) /\ \A n \in 1..2 : SF_vars(Put(n))
Moves == []<>(queue # <<>>)
Limits == [](x < 3 /\ Len(queue) < 3)
====

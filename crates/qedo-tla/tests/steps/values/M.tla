---- MODULE M ----
\* Where a variable gets its new value, and what reads it.
EXTENDS Naturals, Sequences
CONSTANT N
VARIABLES x, y, f

vars == <<x, y, f>>
both == <<x, y>>
other == y
Last(n) == n + N
Init == x = 0 /\ y = 0 /\ f = <<0, 1>>

\* A value that only one place needs has no name.
Simple == x' = (x + 1) % 3 /\ y' = x /\ f' = [f EXCEPT ![1] = x]
Reads == x' = (x + 1) % 3 /\ y' = x' /\ f' = [f EXCEPT ![((x + y)' % 2) + 1] = @ + y' - x']
\* The first gives the value, the others are conditions.
Twice == x' = y /\ x' = 0 /\ UNCHANGED other /\ x' \in 0..1 /\ f' = f
Turned == 0 = x /\ x' = 2 /\ 2 = x' /\ UNCHANGED other /\ f' = <<x', x'>>
Set == x' \in {y, x + 1} /\ x' < 3 /\ y' \in {x', 0} /\ UNCHANGED f
Behind == UNCHANGED both /\ f' = [i \in 1..2 |-> (f[i] + 1) % 3] /\ f'[1] # f[2] /\ ~UNCHANGED f
Some == \E n \in {x} : x' = n /\ \E m \in {x', 1} : y' = m /\ UNCHANGED f
Named == other' = 1 /\ x' = other' /\ f' = <<x, x'>>
Boxes == x' = 1 /\ y' = 0 /\ f' = f /\ [FALSE]_f /\ <<x = 0>>_x /\ [x' = 0]_other
Marked == x' = 1 /\ ~<<y = 5>>_x /\ ([x' = 0]_x => x = 1) /\ y' = Last(x)' /\ f' = f
Implied == (x = 0 => x' = 1) /\ x = 0 /\ (x' = 1 => y = y) /\ UNCHANGED <<y, f>>
Stays == /\ x = 1 => [x' = 2 /\ y = 0]_x
         /\ x # 1 => x' = 0
         /\ UNCHANGED <<y, f>>

Next == \/ Simple \/ Reads \/ Twice \/ Turned \/ Set \/ Behind \/ Some \/ Named
        \/ x = 0 /\ UNCHANGED vars /\ UNCHANGED vars
        \/ Implied \/ Marked \/ Stays
Spec == Init /\ [][Next]_vars
Limits == [](x < 3 /\ y < 3)
====

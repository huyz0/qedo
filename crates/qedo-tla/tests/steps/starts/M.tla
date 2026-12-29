---- MODULE M ----
\* Values of the first state.
EXTENDS Naturals
VARIABLES x, y, z

Sum == x + y
Is(n) == x = n /\ y \in {n, n + 1, x}
Init == \/ x \in {1, 2} /\ y = x + 1 /\ y < 3 /\ z = Sum
        \/ (\E n \in {3, 4} : Is(n)) /\ x # 4 /\ z \in {x, y}
        \/ x = 5 /\ (IF x = 5 THEN y = 1 ELSE y = 2) /\ (y = 1 => z \in {7, 8}) /\ z = z
        \/ Is(6) /\ (CASE y = 6 -> z = 1 [] y = 7 -> z = 2) /\ (LET s == Sum IN s > 12)
Next == UNCHANGED <<x, y, z>>
====

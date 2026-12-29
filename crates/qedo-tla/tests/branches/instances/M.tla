---- MODULE M ----
\* Promises about steps of an instance, definitions that use themselves, and `'` after more than a name.
EXTENDS Integers
VARIABLES x, y

I == INSTANCE A WITH z <- x, c <- 1
Small == x' \in 0..2 /\ y' \in 0..1

RECURSIVE Down(_)
Down(n) == IF n = 0 THEN x' = 1 ELSE Down(n - 1) \/ x' = n
Lo(k) == LET RECURSIVE f(_)
             f(n) == IF n = 0 THEN x' = k ELSE f(n - 1) \/ x' = n
             g[n \in 0..2] == IF n = 0 THEN k ELSE g[n - 1] + 1
         IN (f(1) \/ x' = g[k]) /\ y' = k
Fix(v, w) == (v)' = w \/ (v)' = w + 1
Test == IF x' = 1 THEN y' = 0 \/ y' = 1 ELSE y' = y

Next == \/ x' = (x + 1) % 3 /\ y' = y
        \/ y' = (y + 1) % 2 /\ x' = x
        \/ y = 1 /\ Down(2) /\ y' = 0
        \/ \E k \in 0..1 : y = 0 /\ Lo(k)
        \/ Small /\ Fix(x + y, y)
        \/ x' \in 0..1 /\ Test
Spec == x = 0 /\ y = 0 /\ [][Next]_<<x, y>> /\ WF_x(I!Up) /\ SF_x(x > 1 /\ I!Up) /\ WF_<<x, y>>(Next)
Goal == []<>(x # 0)
====

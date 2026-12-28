---- MODULE Cell ----
EXTENDS Naturals
CONSTANTS Low, Next(_)
VARIABLES here, there
sum == here + there
after == Next(here)
Step == here' = after /\ there' = here
Swap == here' = there /\ there' = here
\* Here `here` and `there` can always change on their own.
canDiffer == ENABLED (here' = 1 /\ there' = 2)
sumLater == sum'
Above(x) == x > Low
Best(P(_)) == \E x \in {Low, here} : P(x)
RECURSIVE Down(_)
Down(n) == IF n <= Low THEN <<n>> ELSE Down(n - 1)
f[n \in 0..3] == IF n = 0 THEN Low ELSE f[n - 1] + 1
Fair == WF_<<here, there>>(Step) /\ SF_here(Swap)
----
---- MODULE Part ----
VARIABLE mine
sees == <<here, mine, Low>>
canChange == ENABLED (mine' = 1 /\ here' = 2)
====
P == INSTANCE Part WITH mine <- there
Q(k) == INSTANCE Part WITH mine <- k
====

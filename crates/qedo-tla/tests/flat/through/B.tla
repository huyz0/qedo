---- MODULE B ----
EXTENDS Naturals
CONSTANT N
Max == N
Twice == <<Max, 2 * N>>
Small(n) == n < Max
INSTANCE Free
====

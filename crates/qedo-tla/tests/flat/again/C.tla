---- MODULE C ----
EXTENDS Naturals
CONSTANTS a, b
Count(n) == n
Pair == <<a, b>>
Down(n) == Count(n - 1)
====

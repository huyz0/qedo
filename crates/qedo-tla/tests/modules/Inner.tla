---- MODULE Inner ----
\* Modules inside a module.
CONSTANT K
VARIABLE s
Before == K
---- MODULE One ----
CONSTANT k
VARIABLE t
Uses == <<k, t, K, s, Before>>
---- MODULE Deep ----
EXTENDS Smaller
Deepest == <<c, Uses, k>>
====
D == INSTANCE Deep WITH c <- k
====
---- MODULE Two ----
EXTENDS One
CONSTANT K
Again == <<Uses, k, K, D!Deepest>>
====
After == 1
I == INSTANCE One WITH k <- After, t <- s
J(p) == INSTANCE Two WITH k <- p, t <- s
Values == <<I!Uses, J(1)!Uses, J(2)!Again, I!D!Deepest>>
====

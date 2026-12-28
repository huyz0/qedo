---- MODULE Reach ----
\* The modules inside an extended module.
EXTENDS Inner, One
VARIABLE t2
O == INSTANCE One WITH k <- 1, t <- t2
Uses2 == <<O!Uses, Uses, k>>
====

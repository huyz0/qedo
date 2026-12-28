Text before the module, with ---- and MODULE.
---------------------------- MODULE units ----------------------------
EXTENDS Naturals, Sequences, TLC, LET
----
CONSTANT N, F(_, _), _+_, _^#, -. _, \lnot _
CONSTANTS M
VARIABLE x
VARIABLES y, z
RECURSIVE Sum(_), _ (+) _
Plain == 1
LOCAL Hidden == 2
Args(a, G(_, _), _ - _, ENABLED _, _^+) == G(a, a)
a \cup b == a
~ a == a
-. a == a
a ^+ == a
f[i \in N, <<j, k>> \in M, l, m \in N] == i
LOCAL g[i \in N] == i
INSTANCE Other WITH + <- -
h[<<j, k>> \in M] == j
INSTANCE Other
LOCAL INSTANCE Other WITH N <- 1
Copy == INSTANCE Other WITH N <- N + 1, + <- -, F <- LAMBDA p, q : p, \cup <- ~
LOCAL Many(a, H(_)) == INSTANCE Other WITH ~ <- H
Some == INSTANCE Other WITH + <- -
Next1 == 3
More == INSTANCE Other WITH + <- -
VARIABLE w
ASSUME N > 0
ASSUMPTION N > 1
AXIOM Named == N > 2
ASSUME AlsoNamed == N > 3
USE N DEF Plain
HIDE DEFS Plain, Next1
THEOREM N > 0
LEMMA Small == N > 0
(* A comment (* with another *) inside *)
LOCAL INSTANCE Other WITH - <- +
---- MODULE Inner ----
CONSTANT N
INSTANCE Other WITH + <- ~
LOCAL Deep == N
INSTANCE Other WITH + <- -
---- MODULE Innermost ----
Copied == INSTANCE Other WITH + <- ~ x == 1
====
====
After == Plain \* the last one
=====================================================================
Text after the module.

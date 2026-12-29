-------------------- MODULE ignore_all_but_start --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

\* Division that rounds towards zero.
Quot(n, d) ==
    LET q == (IF n < 0 THEN -n ELSE n) \div (IF d < 0 THEN -d ELSE d)
    IN  IF (n < 0) = (d < 0) THEN q ELSE -q

VARIABLES x
vars == <<x>>

TypeOK ==
    /\ x \in 0..3

Init ==
    /\ x = 0

Up ==
    /\ x' = 1

Next ==
    \/ Up

Spec == Init /\ [][Next]_vars

View == <<Quot(6, x), vars = vars>>
====================================================================

---- ignore_all_but_start.cfg
SPECIFICATION Spec
CONSTANT none = none
VIEW View
INVARIANT TypeOK

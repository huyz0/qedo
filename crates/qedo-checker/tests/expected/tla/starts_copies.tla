-------------------- MODULE starts_copies --------------------
\* Copies in turn
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

\* Division that rounds towards zero.
Quot(n, d) ==
    LET q == (IF n < 0 THEN -n ELSE n) \div (IF d < 0 THEN -d ELSE d)
    IN  IF (n < 0) = (d < 0) THEN q ELSE -q
A == 1..2

VARIABLES x, a, b
vars == <<x, a, b>>

TypeOK ==
    /\ x \in 0..1
    /\ a \in [A -> 0..3]
    /\ b \in [A -> 0..3]

Init ==
    /\ x \in 0..1
    /\ a \in {f \in [A -> UNION {{x_1 \in 0..3: x_1 + self < 2 + x}: self \in A}]: \A self \in A: f[self] \in {x_1 \in 0..3: x_1 + self < 2 + x}}
    /\ b = [self \in A |-> Quot(1, x)]

Go(self) ==
    /\ a' = [a EXCEPT ![self] = a[self]]
    /\ UNCHANGED <<x, b>>

Next ==
    \/ \E self \in A: Go(self)

Spec == Init /\ [][Next]_vars

\* r
r == x = 1
=============================================================

---- starts_copies.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT r

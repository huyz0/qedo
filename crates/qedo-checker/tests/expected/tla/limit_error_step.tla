-------------------- MODULE limit_error_step --------------------
\* Fill
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

\* Division that rounds towards zero.
Quot(n, d) ==
    LET q == (IF n < 0 THEN -n ELSE n) \div (IF d < 0 THEN -d ELSE d)
    IN  IF (n < 0) = (d < 0) THEN q ELSE -q

VARIABLES level
vars == <<level>>

TypeOK ==
    /\ level \in 0..6

Init ==
    /\ level = 0

Pour ==
    /\ \E by \in {0, 2, 3}:
         /\ level + by <= 6
         /\ level' = level + by

Next ==
    \/ Pour

Spec == Init /\ [][Next]_vars

Explored == Quot(6, level - 5) < 9

\* Nothing is followed after another step.
Within == UNCHANGED <<level>> \/ ((Quot(6, level' - level) < 6 /\ vars = vars))

\* it is never full
it_is_never_full == level < 6
================================================================

---- limit_error_step.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTRAINT Explored
ACTION_CONSTRAINT Within
CHECK_DEADLOCK FALSE
INVARIANT TypeOK
INVARIANT it_is_never_full

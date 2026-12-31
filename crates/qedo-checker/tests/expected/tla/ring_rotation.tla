-------------------- MODULE ring_rotation --------------------
\* Four lights on a ring
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

Light == 1..4

VARIABLES lit
vars == <<lit>>

TypeOK ==
    /\ lit \in [Light -> BOOLEAN]

Init ==
    /\ lit = [self \in Light |-> FALSE]

TurnOn(self) ==
    /\ ~lit[self]
    /\ lit' = [lit EXCEPT ![self] = TRUE]

TurnOff(self) ==
    /\ lit[self] /\ lit[(self % 4) + 1]
    /\ lit' = [lit EXCEPT ![self] = FALSE]

Next ==
    \/ \E self \in Light: TurnOn(self)
    \/ \E self \in Light: TurnOff(self)

Spec == Init /\ [][Next]_vars

\* all on
\* Possible if TLC finds this violated.
all_on == TypeOK => ~(\A l \in Light: lit[l])

\* one stays dark
one_stays_dark == \E l \in Light: ~lit[l]
=============================================================

---- ring_rotation.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT one_stays_dark

---- ring_rotation_all_on.cfg: all on
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT all_on

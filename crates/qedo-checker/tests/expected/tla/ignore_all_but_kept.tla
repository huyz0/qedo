-------------------- MODULE ignore_all_but_kept --------------------
\* Kept
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

P == 1..2

VARIABLES x, y, log, up
vars == <<x, y, log, up>>

TypeOK ==
    /\ x \in 0..3
    /\ y \in 0..3
    /\ Len(log) <= 40 /\ log \in Seq(0..3)
    /\ up \in [P -> BOOLEAN]

Init ==
    /\ x = 0
    /\ y = 0
    /\ log = <<>>
    /\ up = [self \in P |-> FALSE]

Up ==
    /\ x < 3
    /\ x' = x + 1
    /\ log' = (IF Len(log) < 40 THEN Append(log, x + 1) ELSE log)
    /\ UNCHANGED <<y, up>>

Down ==
    /\ x > 0
    /\ x' = x - 1
    /\ y' = x - 1
    /\ UNCHANGED <<log, up>>

Flip(self) ==
    /\ up' = [up EXCEPT ![self] = ~up[self]]
    /\ UNCHANGED <<x, y, log>>

Next ==
    \/ Up
    \/ Down
    \/ \E self \in P: Flip(self)

Spec == Init /\ [][Next]_vars

View == <<<<y, x, [x_1 \in P |-> up[x_1]]>>, vars = vars>>

\* y is behind
y_is_behind == y <= 3

\* all up
\* Possible if TLC finds this violated.
all_up == TypeOK => ~(\A p \in P: up[p])
===================================================================

---- ignore_all_but_kept.cfg
SPECIFICATION Spec
CONSTANT none = none
VIEW View
INVARIANT TypeOK
INVARIANT y_is_behind

---- ignore_all_but_kept_all_up.cfg: all up
SPECIFICATION Spec
CONSTANT none = none
VIEW View
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT all_up

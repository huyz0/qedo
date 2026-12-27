-------------------- MODULE starts_nowhere --------------------
\* No beginning
\* Written by `qedo export --tla`.
\* With N = 1.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES x, z
vars == <<x, z>>

TypeOK ==
    /\ x \in 0..1
    /\ z \in 0..3

Init ==
    /\ x \in 0..1
    /\ z \in {x_1 \in 0..3: x_1 > x + 5}

Next ==
    FALSE

Spec == Init /\ [][Next]_vars
==============================================================

---- starts_nowhere.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
-------------------- MODULE starts_nowhere --------------------
\* No beginning
\* Written by `qedo export --tla`.
\* With N = 2.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES x, z
vars == <<x, z>>

TypeOK ==
    /\ x \in 0..1
    /\ z \in 0..3

Init ==
    /\ x \in 0..1
    /\ z \in {x_1 \in 0..3: x_1 > x + 5}

Next ==
    FALSE

Spec == Init /\ [][Next]_vars
==============================================================

---- starts_nowhere.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK

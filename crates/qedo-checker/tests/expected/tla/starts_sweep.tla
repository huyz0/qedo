-------------------- MODULE starts_sweep --------------------
\* Sizes
\* Written by `qedo export --tla`.
\* With N = 1.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

Kid == {1}

VARIABLES leader, rest, first, other
vars == <<leader, rest, first, other>>

TypeOK ==
    /\ leader \in 1..1
    /\ rest \in SUBSET (1..1)
    /\ first \in [Kid -> BOOLEAN]
    /\ other \in [Kid -> 0..1]

Init ==
    /\ leader \in 1..1
    /\ rest = {x \in 1..1: x # leader}
    /\ first = [self \in Kid |-> self = leader]
    /\ other = [self \in Kid |-> IF first[self] THEN 0 ELSE Cardinality(rest)]

Go(self) ==
    /\ first' = [first EXCEPT ![self] = first[self]]
    /\ UNCHANGED <<leader, rest, other>>

Next ==
    \/ \E self \in Kid: Go(self)

Spec == Init /\ [][Next]_vars

\* one
one == Cardinality({k \in Kid: first[k]}) = 1

\* others
others == \A k \in Kid: first[k] \/ other[k] = 1 - 1
============================================================

---- starts_sweep.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT one
INVARIANT others
-------------------- MODULE starts_sweep --------------------
\* Sizes
\* Written by `qedo export --tla`.
\* With N = 2.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

Kid == 1..2

VARIABLES leader, rest, first, other
vars == <<leader, rest, first, other>>

TypeOK ==
    /\ leader \in 1..2
    /\ rest \in SUBSET (1..2)
    /\ first \in [Kid -> BOOLEAN]
    /\ other \in [Kid -> 0..2]

Init ==
    /\ leader \in 1..2
    /\ rest = {x \in 1..2: x # leader}
    /\ first = [self \in Kid |-> self = leader]
    /\ other = [self \in Kid |-> IF first[self] THEN 0 ELSE Cardinality(rest)]

Go(self) ==
    /\ first' = [first EXCEPT ![self] = first[self]]
    /\ UNCHANGED <<leader, rest, other>>

Next ==
    \/ \E self \in Kid: Go(self)

Spec == Init /\ [][Next]_vars

\* one
one == Cardinality({k \in Kid: first[k]}) = 1

\* others
others == \A k \in Kid: first[k] \/ other[k] = 2 - 1
============================================================

---- starts_sweep.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT one
INVARIANT others
-------------------- MODULE starts_sweep --------------------
\* Sizes
\* Written by `qedo export --tla`.
\* With N = 3.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

Kid == 1..3

VARIABLES leader, rest, first, other
vars == <<leader, rest, first, other>>

TypeOK ==
    /\ leader \in 1..3
    /\ rest \in SUBSET (1..3)
    /\ first \in [Kid -> BOOLEAN]
    /\ other \in [Kid -> 0..3]

Init ==
    /\ leader \in 1..3
    /\ rest = {x \in 1..3: x # leader}
    /\ first = [self \in Kid |-> self = leader]
    /\ other = [self \in Kid |-> IF first[self] THEN 0 ELSE Cardinality(rest)]

Go(self) ==
    /\ first' = [first EXCEPT ![self] = first[self]]
    /\ UNCHANGED <<leader, rest, other>>

Next ==
    \/ \E self \in Kid: Go(self)

Spec == Init /\ [][Next]_vars

\* one
one == Cardinality({k \in Kid: first[k]}) = 1

\* others
others == \A k \in Kid: first[k] \/ other[k] = 3 - 1
============================================================

---- starts_sweep.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT one
INVARIANT others

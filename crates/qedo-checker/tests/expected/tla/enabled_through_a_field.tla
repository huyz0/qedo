-------------------- MODULE enabled_through_a_field --------------------
\* Forks
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

Fork == 1..2
Spoon == 1..2
Phil == 1..2

VARIABLES Fork_held, Spoon_held, left, right
vars == <<Fork_held, Spoon_held, left, right>>

Can_Fork_Take(self, n) ==
    /\ \E n_1 \in {1, 2}:
         /\ n_1 = n
         /\ (~Fork_held[self] \/ n_1 = 2) = TRUE
Can_Fork_Take_2(self) ==
    /\ \E n \in {1, 2}:
         /\ (~Fork_held[self] \/ n = 2) = TRUE

TypeOK ==
    /\ Fork_held \in [Fork -> BOOLEAN]
    /\ Spoon_held \in [Spoon -> BOOLEAN]
    /\ left \in [Phil -> Fork]
    /\ right \in [Phil -> Fork \cup {none}]

Init ==
    /\ Fork_held = [self \in Fork |-> FALSE]
    /\ Spoon_held = [self \in Spoon |-> FALSE]
    /\ left = [self \in Phil |-> 1]
    /\ right = [self \in Phil |-> 2]

Fork_Take(self) ==
    /\ \E n \in {1, 2}:
         /\ (~Fork_held[self] \/ n = 2) = TRUE
         /\ Fork_held' = [Fork_held EXCEPT ![self] = TRUE]
         /\ UNCHANGED <<Spoon_held, left, right>>

Drop(self) ==
    /\ Fork_held[self]
    /\ Fork_held' = [Fork_held EXCEPT ![self] = FALSE]
    /\ UNCHANGED <<Spoon_held, left, right>>

Spoon_Take(self) ==
    /\ \E n \in {1, 2}:
         /\ Spoon_held' = [Spoon_held EXCEPT ![self] = TRUE]
         /\ UNCHANGED <<Fork_held, left, right>>

Swap(self) ==
    /\ left' = [left EXCEPT ![self] = 2]
    /\ right' = [right EXCEPT ![self] = none]
    /\ UNCHANGED <<Fork_held, Spoon_held>>

Next ==
    \/ \E self \in Fork: Fork_Take(self)
    \/ \E self \in Fork: Drop(self)
    \/ \E self \in Spoon: Spoon_Take(self)
    \/ \E self \in Phil: Swap(self)

Spec == Init /\ [][Next]_vars

\* all
all == \A p \in Phil: (\E c \in Fork: Can_Fork_Take(c, 1) /\ c = left[p]) # Fork_held[left[p]]

\* for each
for_each ==
    /\ (\E c \in Fork: Can_Fork_Take(c, 1) /\ c = left[1]) # Fork_held[left[1]]
    /\ (\E c \in Fork: Can_Fork_Take(c, 1) /\ c = left[2]) # Fork_held[left[2]]

\* maybe
maybe == \A p \in Phil: right[p] = none \/ (\E c \in Fork: Can_Fork_Take(c, 1) /\ c = right[p]) # Fork_held[right[p]]

\* by name
by_name == \E c \in Fork: Can_Fork_Take_2(c) /\ c = left[1]
=======================================================================

---- enabled_through_a_field.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT all
INVARIANT for_each
INVARIANT maybe
INVARIANT by_name

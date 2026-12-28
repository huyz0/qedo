-------------------- MODULE enabled_through_a_field --------------------
\* Forks
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

Fork == 1..2
Spoon == 1..2
Tag == {1, 2}
Phil == 1..2

VARIABLES Fork_held, Spoon_held, left, right, both, pair
vars == <<Fork_held, Spoon_held, left, right, both, pair>>

Can_Fork_Take(self, n) ==
    /\ \E n_1 \in {1, 2}:
         /\ n_1 = n
         /\ (~Fork_held[self] \/ n_1 = 2) = TRUE
Can_Fork_Take_2(self) ==
    /\ \E n \in {1, 2}:
         /\ (~Fork_held[self] \/ n = 2) = TRUE
Can_Spoon_Take(self, m) ==
    /\ \E m_1 \in {0, 1}:
         /\ m_1 = m
         /\ \E n \in {1, 2}:
              /\ m_1 = 1

TypeOK ==
    /\ Fork_held \in [Fork -> BOOLEAN]
    /\ Spoon_held \in [Spoon -> BOOLEAN]
    /\ left \in [Phil -> Fork]
    /\ right \in [Phil -> Fork \cup {none}]
    /\ both \in [Phil -> SUBSET Fork]
    /\ pair \in [Phil -> [left: Fork, right: Fork \cup {none}]]

Init ==
    /\ Fork_held = [self \in Fork |-> FALSE]
    /\ Spoon_held = [self \in Spoon |-> FALSE]
    /\ left = [self \in Phil |-> 1]
    /\ right = [self \in Phil |-> 2]
    /\ both = [self \in Phil |-> {1, 2}]
    /\ pair = [self \in Phil |-> [left |-> 1, right |-> none]]

Fork_Take(self) ==
    /\ \E n \in {1, 2}:
         /\ (~Fork_held[self] \/ n = 2) = TRUE
         /\ Fork_held' = [Fork_held EXCEPT ![self] = TRUE]
         /\ UNCHANGED <<Spoon_held, left, right, both, pair>>

Drop(self) ==
    /\ Fork_held[self]
    /\ Fork_held' = [Fork_held EXCEPT ![self] = FALSE]
    /\ UNCHANGED <<Spoon_held, left, right, both, pair>>

Spoon_Take(self) ==
    /\ \E m \in {0, 1}:
         /\ \E n \in {1, 2}:
              /\ m = 1
              /\ Spoon_held' = [Spoon_held EXCEPT ![self] = TRUE]
              /\ UNCHANGED <<Fork_held, left, right, both, pair>>

Swap(self) ==
    /\ left' = [left EXCEPT ![self] = 2]
    /\ right' = [right EXCEPT ![self] = none]
    /\ UNCHANGED <<Fork_held, Spoon_held, both, pair>>

Next ==
    \/ \E self \in Fork: Fork_Take(self)
    \/ \E self \in Fork: Drop(self)
    \/ \E self \in Spoon: Spoon_Take(self)
    \/ \E self \in Phil: Swap(self)

Spec == Init /\ [][Next]_vars

\* all
all == \A p \in Phil: (\E v \in {left[p]}: \E c \in Fork: Can_Fork_Take(c, 1) /\ c = v) # Fork_held[left[p]]

\* for each
for_each ==
    /\ (\E v \in {left[1]}: \E c \in Fork: Can_Fork_Take(c, 1) /\ c = v) # Fork_held[left[1]]
    /\ (\E v \in {left[2]}: \E c \in Fork: Can_Fork_Take(c, 1) /\ c = v) # Fork_held[left[2]]

\* maybe
maybe == \A p \in Phil: right[p] = none \/ (\E v \in {right[p]}: \E c \in Fork: Can_Fork_Take(c, 1) /\ c = v) # Fork_held[right[p]]

\* by name
by_name == \E v \in {left[1]}: \E c \in Fork: Can_Fork_Take_2(c) /\ c = v

\* a set
a_set == \A p \in Phil: \A f \in both[p]: Can_Fork_Take(f, 1) # Fork_held[f]

\* a record
a_record == \A p \in Phil: (\E v \in {pair[p].left}: \E c \in Fork: Can_Fork_Take(c, 1) /\ c = v) # Fork_held[pair[p].left]

\* an id
an_id == \A t \in Tag: (\E v \in {t}: \E c \in Fork: Can_Fork_Take(c, 1) /\ c = v) # Fork_held[t]

\* a written set
a_written_set == \A f \in {1, 2}: Can_Fork_Take(f, 1) # Fork_held[f]

\* another actor
another_actor == \A s \in {1, 2}: Can_Spoon_Take(s, 1) /\ ~Can_Spoon_Take(s, 0)

\* other values
other_values == \A s \in {1, 2}: ~FALSE
=======================================================================

---- enabled_through_a_field.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT all
INVARIANT for_each
INVARIANT maybe
INVARIANT by_name
INVARIANT a_set
INVARIANT a_record
INVARIANT an_id
INVARIANT a_written_set
INVARIANT another_actor
INVARIANT other_values

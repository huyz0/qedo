-------------------- MODULE maps_named --------------------
\* MapsNamed
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [kind |-> 0, actor |-> 0, channel |-> 0]

CONSTANT none

P == 1..2

VARIABLES s, was_s
vars == <<s, was_s>>

Plans == [1..2 -> 0..2]
again == Plans
of_first == [{1} -> {s[1]}]

TypeOK ==
    /\ s \in [P -> 0..1]

Init ==
    /\ s = [self \in P |-> 0]
    /\ was_s = s

\* What the rules need to know about the last step: its events, and
\* whether it was marked as progress.
Record(events, progress) ==
    /\ was_s' = s

Flip(self) ==
    /\ s' = [s EXCEPT ![self] = 1 - s[self]]
    /\ Record(<<[kind |-> "step", actor |-> "P", id |-> self, name |-> "Flip"]>>, FALSE)

Next ==
    \/ \E self \in P: Flip(self)

Spec == Init /\ [][Next]_vars

\* once
once == Cardinality(Plans) = 9 /\ {f \in again: TRUE} = {f \in Plans: TRUE} /\ (\A p \in Plans: p \in again) /\ Cardinality(Plans) = 9

\* of the state
of_the_state == (1 :> s[1]) \in of_first /\ Cardinality(of_first) = 1 /\ {f \in of_first: TRUE} = {(1 :> s[1])}

\* before
before == s[1] # was_s[1] => {f \in of_first: TRUE} # {f \in [{1} -> {was_s[1]}]: TRUE}
==========================================================

---- maps_named.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT once
INVARIANT of_the_state
INVARIANT before

-------------------- MODULE starts --------------------
\* One value after the other
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [kind |-> 0, actor |-> 0, channel |-> 0]

CONSTANT none

Kid == 1..2

VARIABLES leader, votes, left, i, both, first, turn, begin, twice, most
vars == <<leader, votes, left, i, both, first, turn, begin, twice, most>>

most_2 == leader + 1
one(b) == IF b THEN 1 ELSE 0

TypeOK ==
    /\ leader \in 1..3
    /\ votes \in [1..3 -> BOOLEAN]
    /\ left \in 0..4
    /\ i \in SUBSET (1..3)
    /\ both \in 0..9
    /\ first \in [Kid -> BOOLEAN]
    /\ turn \in [Kid -> 0..5]
    /\ begin \in 0..4
    /\ twice \in 0..8
    /\ most \in 0..9

Init ==
    /\ leader \in 1..3
    /\ votes = [x \in 1..3 |-> x = leader]
    /\ left \in {x \in 0..4: x > most_2}
    /\ i = {x \in 1..3: votes[x]}
    /\ both = left + leader
    /\ first = [self \in Kid |-> self = leader]
    /\ turn \in {f \in [Kid -> UNION {{one(first[self]), left}: self \in Kid}]: \A self \in Kid: f[self] \in {one(first[self]), left}}
    /\ begin = left
    /\ twice = begin * 2
    /\ most = most_2 + 0
    /\ both # 5

Next_2 ==
    /\ left > 0
    /\ LET event == [kind |-> "step", actor |-> none, id |-> none, name |-> "Next"]
           test == event.kind = "step" /\ event.name = "Next" /\ event.actor = none
       IN  /\ (test => Assert(twice = 2 * begin /\ begin >= left - 1 /\ most = leader + 1, "assertion on line 27 failed"))
           /\ left' = left - 1
           /\ UNCHANGED <<leader, votes, i, both, first, turn, begin, twice, most>>

Next ==
    \/ Next_2

\* The run may stop here, so this is no deadlock.
Ended == left = 0
Terminating == Ended /\ UNCHANGED vars

Spec == Init /\ [][Next \/ Terminating]_vars

\* one vote
one_vote == i = {leader} /\ votes[leader]

\* the sum
the_sum == both = left + leader

\* sums
\* Possible if TLC finds this violated.
sums == TypeOK => ~(both = 6)

\* a turn
a_turn == (\A k \in Kid: turn[k] \in {IF first[k] THEN 1 ELSE 0, left}) = TRUE

\* above
above == left > leader + 1
======================================================

---- starts.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT one_vote
PROPERTY the_sum
PROPERTY a_turn
PROPERTY above

---- starts_sums.cfg: sums
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT sums

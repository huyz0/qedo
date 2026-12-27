-------------------- MODULE int_left_by_nobody --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

A == 1..2

VARIABLES x, got, one, lossy, each
vars == <<x, got, one, lossy, each>>

TypeOK ==
    /\ x \in 0..3
    /\ got \in [A -> Int]
    /\ Len(one) <= 1 /\ one \in Seq(Int)
    /\ Len(lossy) <= 1 /\ lossy \in Seq(Int)
    /\ \A c \in A: Len(each[c]) <= 1 /\ each[c] \in Seq(Int)

Init ==
    /\ x = 0
    /\ got = [self \in A |-> 0]
    /\ one = <<>>
    /\ lossy = <<>>
    /\ each = [self \in A |-> <<>>]

Wait ==
    /\ Len(one) < 1
    /\ IF (3 + x) \in 0..3
       THEN /\ x' = 1
            /\ one' = Append(one, 3 + x)
            /\ UNCHANGED <<got, lossy, each>>
       ELSE UNCHANGED vars

Lose ==
    /\ x < 3
    /\ IF Len(lossy) < 1 => (3 + x) \in 0..3
       THEN /\ x' = x + 1
            /\ lossy' = (IF Len(lossy) < 1 THEN Append(lossy, 3 + x) ELSE lossy)
            /\ UNCHANGED <<got, one, each>>
       ELSE UNCHANGED vars

All ==
    /\ x = 0
    /\ x' = 1
    /\ each' = [q \in A |-> IF Len(each[q]) < 1 THEN Append(each[q], 3) ELSE each[q]]
    /\ UNCHANGED <<got, one, lossy>>

Again ==
    /\ x = 1
    /\ IF (\E q \in A: Len(each[q]) < 1) => 4 \in 0..3
       THEN /\ x' = 2
            /\ each' = [q \in A |-> IF Len(each[q]) < 1 THEN Append(each[q], 4) ELSE each[q]]
            /\ UNCHANGED <<got, one, lossy>>
       ELSE UNCHANGED vars

On_n(self) ==
    /\ each[self] # <<>>
    /\ LET msg == Head(each[self])
       IN  /\ IF msg \in 0..3
              THEN /\ got' = [got EXCEPT ![self] = msg]
                   /\ each' = [each EXCEPT ![self] = Tail(each[self])]
                   /\ UNCHANGED <<x, one, lossy>>
              ELSE UNCHANGED vars

Next ==
    \/ Wait
    \/ Lose
    \/ All
    \/ Again
    \/ \E self \in A: On_n(self)

Spec == Init /\ [][Next]_vars

\* lost
\* Possible if TLC finds this violated.
lost == TypeOK => ~(x = 3)

\* no more
no_more == \A q \in A: got[q] <= 3
==================================================================

---- int_left_by_nobody.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT no_more

---- int_left_by_nobody_lost.cfg: lost
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT lost

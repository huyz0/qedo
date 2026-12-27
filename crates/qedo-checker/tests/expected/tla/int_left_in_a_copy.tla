-------------------- MODULE int_left_in_a_copy --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

Min(set) ==
    CHOOSE x \in {CHOOSE m \in S: \A n \in S: m <= n: S \in {set}}: TRUE
W == {1}

VARIABLES n, s, alive
vars == <<n, s, alive>>

TypeOK ==
    /\ n \in [W -> Int]
    /\ s \in [W -> 0..1]
    /\ alive \in [W -> BOOLEAN]

Init ==
    /\ n = [self \in W |-> 0]
    /\ s = [self \in W |-> 0]
    /\ alive = [self \in W |-> FALSE]

S ==
    /\ (\E c \in W: ~alive[c]) = TRUE
    /\ LET new == Min({c \in W: ~alive[c]})
       IN  /\ Assert(5 \in 0..1, "s would leave its type")
           /\ IF 9 \in 0..3
              THEN /\ n' = [n EXCEPT ![new] = 9]
                   /\ s' = [s EXCEPT ![new] = 5]
                   /\ alive' = [alive EXCEPT ![new] = TRUE]
              ELSE UNCHANGED vars

Next ==
    \/ S

Spec == Init /\ [][Next]_vars
==================================================================

---- int_left_in_a_copy.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK

-------------------- MODULE start_of_several_types --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none, red, blue

P == 1..2

VARIABLES x, pc
vars == <<x, pc>>

TypeOK ==
    /\ x \in {red, blue} \cup P

Init ==
    /\ x = red
    /\ pc = [self \in P |-> "start"]

A ==
    /\ x' = 1
    /\ UNCHANGED pc

P_start(self) ==
    /\ pc[self] = "start"
    /\ x' = red
    /\ pc' = [pc EXCEPT ![self] = "b"]

P_b(self) ==
    /\ pc[self] = "b"
    /\ x' = blue
    /\ pc' = [pc EXCEPT ![self] = "Done"]

P_process(self) ==
    \/ P_start(self)
    \/ P_b(self)

Next ==
    \/ A
    \/ \E self \in P: P_process(self)

Spec == Init /\ [][Next]_vars

\* start
start == x \in {red, blue} \/ ~(pc[x] = "start")

\* done
done == x \in {red, blue} \/ ~(pc[x] = "Done")
======================================================================

---- start_of_several_types.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTANT red = red
CONSTANT blue = blue
CHECK_DEADLOCK FALSE
INVARIANT TypeOK
INVARIANT start
INVARIANT done

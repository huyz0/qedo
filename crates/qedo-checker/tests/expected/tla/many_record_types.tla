-------------------- MODULE many_record_types --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none, red, blue

VARIABLES x
vars == <<x>>

TypeOK ==
    /\ x \in {red, blue} \cup [f0: 0..1] \cup [f1: 0..1] \cup [f2: 0..1] \cup [f3: 0..1] \cup [f4: 0..1] \cup [f5: 0..1] \cup [f6: 0..1] \cup [f7: 0..1] \cup [f8: 0..1] \cup [f9: 0..1] \cup [f10: 0..1] \cup [f11: 0..1] \cup [f12: 0..1] \cup [f13: 0..1] \cup [f14: 0..1] \cup [f15: 0..1] \cup [f16: 0..1] \cup [f17: 0..1] \cup [f18: 0..1] \cup [f19: 0..1] \cup [f20: 0..1] \cup [f21: 0..1] \cup [f22: 0..1] \cup [f23: 0..1]

Init ==
    /\ x = [f1 |-> 0]

A ==
    /\ \E c \in {0, 1}:
         /\ x' = [f0 |-> c]

B ==
    /\ x' = red

Next ==
    \/ A
    \/ B

Spec == Init /\ [][Next]_vars

\* zero
zero == x # [f0 |-> 1]
=================================================================

---- many_record_types.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTANT red = red
CONSTANT blue = blue
INVARIANT TypeOK
INVARIANT zero

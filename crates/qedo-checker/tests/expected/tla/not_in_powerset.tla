-------------------- MODULE not_in_powerset --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none, ana, ben

VARIABLES held, full
vars == <<held, full>>

TypeOK ==
    /\ held \in ({ana, ben} \cup (SUBSET (0..1))) \cup {none}
    /\ full \in SUBSET (0..1)

Init ==
    /\ held = none
    /\ full = {0}

Give ==
    /\ held' = full
    /\ UNCHANGED full

Call ==
    /\ held' = ana
    /\ UNCHANGED full

Lose ==
    /\ held' = none
    /\ UNCHANGED full

Next ==
    \/ Give
    \/ Call
    \/ Lose

Spec == Init /\ [][Next]_vars

\* in
\* Possible if TLC finds this violated.
in == TypeOK => ~((IF held # none /\ held \notin {ana, ben} THEN held ELSE {}) \in SUBSET {0} /\ held # none /\ held \notin {ana, ben})

\* name
name == (IF held # none /\ held \notin {ana, ben} THEN held ELSE {}) \notin SUBSET {0} \/ ~(held # none /\ held \notin {ana, ben}) \/ held = {0}

\* each
\* Possible if TLC finds this violated.
each == TypeOK => ~(((IF held # none /\ held \notin {ana, ben} THEN held ELSE {}) \notin SUBSET {0} \/ ~(held # none /\ held \notin {ana, ben})) /\ held # none)
===============================================================

---- not_in_powerset.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
INVARIANT TypeOK
INVARIANT name

---- not_in_powerset_in.cfg: in
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT in

---- not_in_powerset_each.cfg: each
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT each

-------------------- MODULE field_of_either --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [type |-> 0]

CONSTANT none, ana, ben

VARIABLES now, other, got
vars == <<now, other, got>>

TypeOK ==
    /\ now \in [at: {ana, ben}] \cup ([type: {"Ack"}, at: 0..1] \cup [type: {"Bye"}, why: 0..1])
    /\ other \in [at: {ana, ben}] \cup [type: {"Saw"}, who: {ana, ben}]
    /\ got \in {ana, ben} \cup (0..1)

Init ==
    /\ now = [at |-> ana]
    /\ other = [at |-> ana]
    /\ got = 0

Take ==
    /\ \E n \in 0..1:
         /\ now' = [type |-> "Ack", at |-> n]
         /\ got' = [type |-> "Ack", at |-> n].at
         /\ UNCHANGED other

Back ==
    /\ now' = [at |-> ben]
    /\ got' = (IF [at |-> ben].at = ana THEN 0 ELSE IF TRUE THEN [at |-> ben].at ELSE got)
    /\ UNCHANGED other

Flip ==
    /\ now' = (IF now.at = ben THEN [type |-> "Ack", at |-> 1] ELSE IF TRUE THEN [at |-> ben] ELSE now)
    /\ UNCHANGED <<other, got>>

See ==
    /\ other' = [type |-> "Saw", who |-> ben]
    /\ UNCHANGED <<now, got>>

Next ==
    \/ Take
    \/ Back
    \/ Flip
    \/ See

Spec == Init /\ [][Next]_vars

\* number
\* Possible if TLC finds this violated.
number == TypeOK => ~(now.at = 1)

\* name
\* Possible if TLC finds this violated.
name == TypeOK => ~(now.at = ben)

\* seen
seen == other \in {[at |-> ana], [at |-> ben]} \/ other.who = ben
===============================================================

---- field_of_either.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
INVARIANT TypeOK
INVARIANT seen

---- field_of_either_number.cfg: number
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT number

---- field_of_either_name.cfg: name
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT name

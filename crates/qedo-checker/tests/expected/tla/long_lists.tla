-------------------- MODULE long_lists --------------------
\* Long lists
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

VARIABLES l, r, x
vars == <<l, r, x>>

TypeOK ==
    /\ l \in Seq(0..1)
    /\ r.l \in Seq(0..1) /\ r.n \in 0..1
    /\ x \in 0..2

Init ==
    /\ l = (LET s == [i \in 1..999 |-> i] IN [i \in DOMAIN s |-> LET x_1 == s[i] IN 0])
    /\ r = [l |-> <<>>, n |-> 0]
    /\ x = 0

Up ==
    /\ IF Len(Append(l, 1)) <= 1000 /\ Append(l, 1) \in Seq(0..1)
       THEN /\ l' = Append(l, 1)
            /\ UNCHANGED <<r, x>>
       ELSE UNCHANGED vars

Twice ==
    /\ x = 0
    /\ IF Len((l \o l)) <= 1000 /\ (l \o l) \in Seq(0..1)
       THEN /\ l' = l \o l
            /\ x' = 1
            /\ UNCHANGED r
       ELSE UNCHANGED vars

Record_2 ==
    /\ x = 0
    /\ IF Len((LET s == [i \in 1..1001 |-> i] IN [i \in DOMAIN s |-> LET i_1 == s[i] IN 1])) <= 1000 /\ (LET s == [i \in 1..1001 |-> i] IN [i \in DOMAIN s |-> LET i_1 == s[i] IN 1]) \in Seq(0..1)
       THEN /\ r' = [r EXCEPT !.l = LET s == [i \in 1..1001 |-> i] IN [i \in DOMAIN s |-> LET i_1 == s[i] IN 1]]
            /\ x' = 2
            /\ UNCHANGED l
       ELSE UNCHANGED vars

Next ==
    \/ Up
    \/ Twice
    \/ Record_2

\* A step that would change nothing counts as taken.
Fairness ==
    /\ WF_vars(Up /\ ~ENABLED (Up /\ UNCHANGED vars))
    /\ WF_vars(Twice /\ ~ENABLED (Twice /\ UNCHANGED vars))
    /\ WF_vars(Record_2 /\ ~ENABLED (Record_2 /\ UNCHANGED vars))

Spec == Init /\ [][Next]_vars /\ Fairness

\* no step to 1,001
no_step_to_1_001 == ~(Len(l) > 1000)

\* 1,000
\* Possible if TLC finds this violated.
x_1_000 == TypeOK => ~(Len(l) = 1000)

\* neither of the others
neither_of_the_others == ~(x # 0)

\* a rule goes on
a_rule_goes_on == Len(Append(l \o l, 1)) = (2 * Len(l)) + 1

\* it ends some day
it_ends_some_day == <>(x = 1)
==========================================================

---- long_lists.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT no_step_to_1_001
INVARIANT neither_of_the_others
INVARIANT a_rule_goes_on
PROPERTY it_ends_some_day

---- long_lists_x_1_000.cfg: 1,000
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT x_1_000

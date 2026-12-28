-------------------- MODULE enabled_in_steps_fair --------------------
\* Polite
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

Kid == 1..2

VARIABLES here, served, fed
vars == <<here, served, fed>>

Can_Kid_Eat(self) ==
    /\ ~fed[self]
Can_Tidy ==
    /\ (~(\E c \in Kid: Can_Kid_Eat(c))) = TRUE
Can_Rush ==
    /\ Can_Kid_Eat(1) /\ Can_Kid_Eat(2)

TypeOK ==
    /\ here \in 0..2
    /\ served \in BOOLEAN
    /\ fed \in [Kid -> BOOLEAN]

Init ==
    /\ here = 0
    /\ served = FALSE
    /\ fed = [self \in Kid |-> FALSE]

Tidy ==
    /\ (~(\E c \in Kid: Can_Kid_Eat(c))) = TRUE
    /\ served' = TRUE
    /\ UNCHANGED <<here, fed>>

Rush ==
    /\ Can_Kid_Eat(1) /\ Can_Kid_Eat(2)
    /\ here' = 2 - here
    /\ UNCHANGED <<served, fed>>

Wait ==
    /\ (Can_Tidy \/ here = 2) = TRUE
    /\ here' = 2 - here
    /\ UNCHANGED <<served, fed>>

Eat(self) ==
    /\ ~fed[self]
    /\ fed' = [fed EXCEPT ![self] = TRUE]
    /\ UNCHANGED <<here, served>>

Next ==
    \/ Tidy
    \/ Rush
    \/ Wait
    \/ \E self \in Kid: Eat(self)

\* A run may stop where none of these is possible.
FairStep ==
    \/ Tidy
    \/ Wait
    \/ (\E self \in Kid: Eat(self))

\* A step that would change nothing counts as taken.
Fairness ==
    /\ WF_vars(Tidy /\ ~ENABLED (Tidy /\ UNCHANGED vars))
    /\ WF_vars(Wait /\ ~ENABLED (Wait /\ UNCHANGED vars))
    /\ \A self \in Kid: (SF_vars(Eat(self)) \/ []<>(ENABLED (Eat(self) /\ UNCHANGED vars)))

Spec == Init /\ [][Next]_vars /\ Fairness

\* tidy in the end
tidy_in_the_end == <>([]served)

\* no rush for ever
no_rush_for_ever == <>([](here = 0))

\* tidy only once
tidy_only_once == [](~served \/ []((~Can_Rush) = TRUE /\ vars = vars))
=====================================================================

---- enabled_in_steps_fair.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
PROPERTY tidy_in_the_end
PROPERTY no_rush_for_ever
PROPERTY tidy_only_once

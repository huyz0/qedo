-------------------- MODULE starts_monitor --------------------
\* The same names
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [kind |-> 0, actor |-> 0, channel |-> 0]

CONSTANT none

VARIABLES top, low, top__monitor_, low__monitor_, both__monitor_
vars == <<top, low, top__monitor_, low__monitor_, both__monitor_>>

TypeOK ==
    /\ top \in 0..3
    /\ low \in 0..3
    /\ top__monitor_ \in 0..3
    /\ low__monitor_ \in 0..3
    /\ both__monitor_ \in 0..9

Init ==
    /\ top = 1
    /\ low = 2
    /\ top__monitor_ = top
    /\ low__monitor_ = 3
    /\ both__monitor_ = top__monitor_ + low__monitor_

Go ==
    /\ LET event == [kind |-> "step", actor |-> none, id |-> none, name |-> "Go"]
           test == event.kind = "step" /\ event.name = "Go" /\ event.actor = none
       IN  /\ (test => Assert(both__monitor_ = 4 /\ low__monitor_ = 3 /\ top__monitor_ = 1, "assertion on line 12 failed"))
           /\ low' = 0
           /\ UNCHANGED <<top, top__monitor_, low__monitor_, both__monitor_>>

Next ==
    \/ Go

Spec == Init /\ [][Next]_vars
==============================================================

---- starts_monitor.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK

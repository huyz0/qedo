-------------------- MODULE maps --------------------
\* Maps
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [kind |-> 0, actor |-> 0, channel |-> 0]

CONSTANT none

P == 1..2

VARIABLES some_of, x, plan, paint, s, was_x, was_plan
vars == <<some_of, x, plan, paint, s, was_x, was_plan>>

Plans == [{1, 2} -> 0..2]
huge == [1..50 -> 0..9]
upto(n) == [1..n -> {0, 1}]

TypeOK ==
    /\ some_of \in (SUBSET (0..1)) \cup {none}
    /\ x \in 0..2
    /\ plan \in [{1, 2} -> 0..2]
    /\ paint \in [P -> {"red", "blue"}]
    /\ s \in [P -> 0..1]

Init ==
    /\ some_of = {}
    /\ x = 0
    /\ plan = (2 :> 0) @@ (1 :> 0)
    /\ paint = [x_1 \in P |-> "red"]
    /\ s = [self \in P |-> 0]
    /\ was_x = x
    /\ was_plan = plan

\* What the rules need to know about the last step: its events, and
\* whether it was marked as progress.
Record(events, progress) ==
    /\ was_x' = x
    /\ was_plan' = plan

Go ==
    /\ x < 2
    /\ \E p \in [{1, 2} -> {x, 2}]:
         /\ x' = x + 1
         /\ plan' = p
         /\ UNCHANGED <<some_of, paint, s>>
         /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Go"]>>, FALSE)

Paint ==
    /\ \E c \in {c \in [P -> {"red", "blue"}]: \E p \in P: c[p] = "red"}:
         /\ paint' = c
         /\ UNCHANGED <<some_of, x, plan, s>>
         /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Paint"]>>, FALSE)

Flip(self) ==
    /\ s' = [s EXCEPT ![self] = 1 - s[self]]
    /\ UNCHANGED <<some_of, x, plan, paint>>
    /\ Record(<<[kind |-> "step", actor |-> "P", id |-> self, name |-> "Flip"]>>, FALSE)

Next ==
    \/ Go
    \/ Paint
    \/ \E self \in P: Flip(self)

Spec == Init /\ [][Next]_vars

\* the type
the_type == plan \in [{1, 2} -> 0..2] /\ paint \in [P -> {"red", "blue"}]

\* through a name
through_a_name == plan \in Plans /\ plan \notin huge

\* without the set
without_the_set == [i \in 1..50 |-> 0] \in huge /\ 1..40 \in SUBSET (1..50)

\* with an argument
with_an_argument == [i \in 1..x |-> 1] \in upto(x)

\* before the step, without the set
before_the_step_without_the_set == plan \notin huge /\ [i \in 1..50 |-> 0] \in huge

\* before the step
before_the_step == plan \in [{1, 2} -> {was_x, 2}] \/ plan = was_plan

\* written out
written_out == {f \in [{1, 2} -> {5, 6}]: TRUE} = {(2 :> 5) @@ (1 :> 5), (2 :> 6) @@ (1 :> 5), (2 :> 5) @@ (1 :> 6), (2 :> 6) @@ (1 :> 6)}

\* no key
no_key == {f \in [{} -> {1, 2}]: TRUE} = {[i \in 1..0 |-> 0]} /\ {f \in [{} -> {}]: TRUE} = {f \in [{} -> {1, 2}]: TRUE}

\* no value
no_value == {f \in [{1, 2} -> {}]: TRUE} = {} /\ {f \in [{1, 2} -> {}]: TRUE} = {f \in [{9} -> {}]: TRUE}

\* each key
each_key == (1 :> 0) \notin Plans /\ (3 :> 0) @@ (2 :> 0) @@ (1 :> 0) \notin Plans

\* maps in maps
maps_in_maps == [p \in P |-> plan] \in [P -> Plans]

\* sets in maps
sets_in_maps == [p \in P |-> {plan[1]}] \in [P -> SUBSET (0..2)]

\* a copy
a_copy == \A p \in P: (2 :> p) @@ (1 :> p) \in [{1, 2} -> P]

\* constants
constants == (2 :> 1) @@ (1 :> 0) \in [{1, 2} -> {0, 1}]

\* or none
or_none == {} \in SUBSET (IF some_of # none THEN some_of ELSE Assert(FALSE, "there is no set here")) /\ [i \in {i \in some_of: TRUE} |-> 0] \in [(IF some_of # none THEN some_of ELSE Assert(FALSE, "there is no set here")) -> (IF some_of # none THEN some_of ELSE Assert(FALSE, "there is no set here")) \cup {0, 1}]

\* wrong
wrong == plan \in [{1, 2} -> 0..1]

\* Left out: "no map": this mixes different kinds of values, which TLA+ tools cannot compare.
====================================================

---- maps.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT the_type
INVARIANT through_a_name
INVARIANT without_the_set
INVARIANT with_an_argument
INVARIANT before_the_step_without_the_set
INVARIANT before_the_step
INVARIANT written_out
INVARIANT no_key
INVARIANT no_value
INVARIANT each_key
INVARIANT maps_in_maps
INVARIANT sets_in_maps
INVARIANT a_copy
INVARIANT constants
INVARIANT or_none
INVARIANT wrong

---- left out: no map: this mixes different kinds of values, which TLA+ tools cannot compare

-------------------- MODULE enabled_values_states --------------------
\* Possible with values
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [kind |-> 0, actor |-> 0, channel |-> 0]

CONSTANT none

\* Division that rounds towards zero.
Quot(n, d) ==
    LET q == (IF n < 0 THEN -n ELSE n) \div (IF d < 0 THEN -d ELSE d)
    IN  IF (n < 0) = (d < 0) THEN q ELSE -q
Elems(seq) == UNION {{s[i]: i \in DOMAIN s}: s \in {seq}}
P == 1..2
K == {"ana", "ben"}

VARIABLES x, l, pairs, v, got, last, was_x, was_l
vars == <<x, l, pairs, v, got, last, was_x, was_l>>

Can_P_Up(self, n, given) ==
    /\ \E n_1 \in {1, 2}:
         /\ n_1 = n
         /\ \E given_1 \in {FALSE, TRUE}:
              /\ given_1 = given
              /\ (given_1 \/ n_1 = 1) = TRUE
              /\ v[self] + n_1 <= 2
              /\ (v[self] + n_1) \in 0..2
Can_P_Up_2(self, given) ==
    /\ \E n \in {1, 2}:
         /\ \E given_1 \in {FALSE, TRUE}:
              /\ given_1 = given
              /\ (given_1 \/ n = 1) = TRUE
              /\ v[self] + n <= 2
              /\ (v[self] + n) \in 0..2
Can_Take(n, x_1) ==
    /\ \E n_1 \in {"ana", "ben"}:
         /\ n_1 = n
         /\ \E x_1_1 \in 0..2:
              /\ x_1_1 = x_1
              /\ x_1_1 # x
can(n) == Can_Take(n, x) \/ Can_Take(n, 0)
can_2(n) == Can_Take(n, x) \/ Can_Take(n, 0)
can_3(n) == Can_Take(n, x) \/ Can_Take(n, 0)
Can_Pop(n) ==
    /\ \E n_1 \in {0, 1, 2, none}:
         /\ n_1 = n
         /\ (n_1 = none \/ l = <<n_1>>) = TRUE
Was_Can_Pop(n) ==
    /\ \E n_1 \in {0, 1, 2, none}:
         /\ n_1 = n
         /\ (n_1 = none \/ was_l = <<n_1>>) = TRUE
Can_Mark(b) ==
    /\ \E b_1 \in {FALSE, TRUE}:
         /\ b_1 = b
         /\ b_1
         /\ (LET now == pairs \cup {<<x, 1>>} IN now = now)

TypeOK ==
    /\ x \in 0..2
    /\ Len(l) <= 2 /\ l \in Seq(0..2)
    /\ pairs \in SUBSET ((0..2) \X (0..2))
    /\ v \in [P -> 0..2]
    /\ got \in [K -> 0..1]

Init ==
    /\ x = 0
    /\ l = <<1>>
    /\ pairs = {<<1, 1>>}
    /\ v = [self \in P |-> 0]
    /\ got = [self \in K |-> 0]
    /\ last = [events |-> <<>>, ended |-> FALSE]
    /\ was_x = x
    /\ was_l = l

\* What the rules need to know about the last step: its events, and
\* whether it was marked as progress.
Record(events, progress) ==
    /\ last' = [events |-> events, ended |-> FALSE]
    /\ was_x' = x
    /\ was_l' = l

Take ==
    /\ \E n \in {"ana", "ben"}:
         /\ \E x_1 \in 0..2:
              /\ x_1 # x
              /\ x' = x_1
              /\ got' = [got EXCEPT ![n] = 1 - got[n]]
              /\ UNCHANGED <<l, pairs, v>>
              /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Take"]>>, FALSE)

Pop ==
    /\ \E n \in {0, 1, 2, none}:
         /\ (n = none \/ l = <<n>>) = TRUE
         /\ l' = (IF l # <<>> THEN <<>> ELSE <<x>>)
         /\ UNCHANGED <<x, pairs, v, got>>
         /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Pop"]>>, FALSE)

Mark ==
    /\ \E b \in {FALSE, TRUE}:
         /\ b
         /\ pairs' = pairs \cup {<<x, 1>>}
         /\ UNCHANGED <<x, l, v, got>>
         /\ Record(<<[kind |-> "step", actor |-> none, id |-> none, name |-> "Mark"]>>, FALSE)

Up(self) ==
    /\ \E n \in {1, 2}:
         /\ \E given \in {FALSE, TRUE}:
              /\ (given \/ n = 1) = TRUE
              /\ v[self] + n <= 2
              /\ v' = [v EXCEPT ![self] = v[self] + n]
              /\ UNCHANGED <<x, l, pairs, got>>
              /\ Record(<<[kind |-> "step", actor |-> "P", id |-> self, name |-> "Up"]>>, FALSE)

Next ==
    \/ Take
    \/ Pop
    \/ Mark
    \/ \E self \in P: Up(self)

\* When a run ends, there is no last step any more.
Finish ==
    /\ ~last.ended
    /\ ~ENABLED Next
    /\ last' = [events |-> <<>>, ended |-> TRUE]
    /\ was_x' = x
    /\ was_l' = l
    /\ UNCHANGED <<x, l, pairs, v, got>>

\* A step that would change nothing counts as taken.
Fairness ==
    /\ WF_vars(Take /\ ~ENABLED (Take /\ UNCHANGED vars))
    /\ WF_vars(Pop /\ ~ENABLED (Pop /\ UNCHANGED vars))
    /\ WF_vars(Mark /\ ~ENABLED (Mark /\ UNCHANGED vars))
    /\ \A self \in P: WF_vars(Up(self) /\ ~ENABLED (Up(self) /\ UNCHANGED vars))
    /\ WF_vars(Finish)

Spec == Init /\ [][Next \/ Finish]_vars /\ Fairness

\* a
a == \A p \in P: Can_P_Up(p, 2, TRUE) = (v[p] = 0)

\* b
b_2 == (\E c \in P: Can_P_Up_2(c, FALSE)) = (v[1] < 2 \/ v[2] < 2)

\* c
c_2 == can("ana") = (x # 0) /\ can_2("ben") = can_3("ben")

\* d
d == l = <<>> \/ (\E v_1 \in {Head(l)}: Can_Pop(v_1))

\* f
f == Can_Pop(none)

\* g
g == last.ended \/ ((\E e \in Elems(last.events): e.kind = "step" /\ e.name = "Pop" /\ e.actor = none) => (Was_Can_Pop(none) /\ ~(\E v_1 \in {IF was_l # <<>> THEN was_l[1] ELSE none}: Was_Can_Pop(v_1))))

\* h
h == <>(Can_Take("ana", 1) = TRUE /\ vars = vars)

\* i
i == ~(\E v_1 \in {x + 7}: Can_Take("ana", v_1))

\* j
j == x = 0 \/ (\E v_1 \in {Quot(2, x)}: Can_Take("ana", v_1))

\* k
k == (\E v_1 \in {(<<x, 1>> \in pairs)}: Can_Mark(v_1)) = (<<x, 1>> \in pairs)

\* l
l_2 == (\E v_1 \in {(x \in {1, 2})}: Can_Mark(v_1)) = (x > 0)
=====================================================================

---- enabled_values_states.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT a
INVARIANT b_2
INVARIANT c_2
INVARIANT d
INVARIANT f
INVARIANT g
INVARIANT i
INVARIANT j
INVARIANT k
INVARIANT l_2
PROPERTY h

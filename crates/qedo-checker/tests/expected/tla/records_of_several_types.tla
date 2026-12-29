-------------------- MODULE records_of_several_types --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [type |-> 0]

CONSTANT none, ana, ben

VARIABLES now, held, seen, ch
vars == <<now, held, seen, ch>>

TypeOK ==
    /\ now \in [at: 0..1] \/ now \in [at: 0..1, value: 1..2] \/ (DOMAIN now = {"at", "items"} /\ (now.at \in 0..1 /\ (Len(now.items) <= 1 /\ now.items \in Seq(0..1))))
    /\ held = none \/ (held \in {ana, ben} \/ ("type" \in DOMAIN held /\ ((held.type = "Ack" /\ held.at \in 0..1) \/ (held.type = "Note" /\ (Len(held.items) <= 1 /\ held.items \in Seq({ana, ben}))) \/ held.type = "Bye")) \/ (DOMAIN held = {"at", "items"} /\ (held.at \in 0..1 /\ (Len(held.items) <= 1 /\ held.items \in Seq(0..1)))))
    /\ seen \in SUBSET ([at: 0..1] \cup [at: 0..1, value: 1..2])
    /\ Len(ch) <= 1 /\ (\A i \in DOMAIN ch: ch[i] \in [at: 0..1] \/ ch[i] \in [at: 0..1, value: 1..2] \/ (DOMAIN ch[i] = {"at", "items"} /\ (ch[i].at \in 0..1 /\ (Len(ch[i].items) <= 1 /\ ch[i].items \in Seq(0..1)))) \/ ("type" \in DOMAIN ch[i] /\ ((ch[i].type = "Ack" /\ ch[i].at \in 0..1) \/ (ch[i].type = "Note" /\ (Len(ch[i].items) <= 1 /\ ch[i].items \in Seq({ana, ben}))) \/ ch[i].type = "Bye")))

Init ==
    /\ now = [at |-> 0]
    /\ held = none
    /\ seen = {}
    /\ ch = <<>>

Put ==
    /\ \E r \in {[at |-> 0], [at |-> 0, value |-> 1], [at |-> 0, value |-> 2], [at |-> 1], [at |-> 1, value |-> 1], [at |-> 1, value |-> 2]}:
         /\ r # now /\ Cardinality(seen) < 1
         /\ now' = r
         /\ seen' = seen \cup {r}
         /\ UNCHANGED <<held, ch>>

Fill ==
    /\ now' = [at |-> now.at, items |-> <<now.at>>]
    /\ UNCHANGED <<held, seen, ch>>

Hold ==
    /\ held' = (IF held = none THEN [at |-> 1, items |-> <<>>] ELSE ana)
    /\ UNCHANGED <<now, seen, ch>>

Send ==
    /\ \E m \in {[type |-> "Ack", at |-> 1], [type |-> "Note", items |-> <<ben>>], [type |-> "Bye"]}:
         /\ Len(ch) < 1
         /\ ch' = Append(ch, m)
         /\ UNCHANGED <<now, held, seen>>

Pass ==
    /\ Len(ch) < 1
    /\ ch' = Append(ch, now)
    /\ UNCHANGED <<now, held, seen>>

On_r ==
    /\ ch # <<>>
    /\ LET msg == Head(ch)
           test == "type" \in DOMAIN msg /\ msg.type = "Ack"
           test_1 == "type" \in DOMAIN msg /\ msg.type = "Note"
           test_2 == "type" \in DOMAIN msg /\ msg.type = "Bye"
       IN  /\ now' = (IF test THEN [at |-> msg.at] ELSE IF test_1 THEN now ELSE IF test_2 THEN now ELSE IF TRUE THEN [at |-> msg.at, value |-> 2] ELSE now)
           /\ held' = (IF test THEN held ELSE IF test_1 THEN msg ELSE IF test_2 THEN none ELSE held)
           /\ ch' = Tail(ch)
           /\ UNCHANGED seen

Next ==
    \/ Put
    \/ Fill
    \/ Hold
    \/ Send
    \/ Pass
    \/ On_r

Spec == Init /\ [][Next]_vars

\* reads
reads == now \in {[at |-> 0], [at |-> 1]} \/ now \in {[at |-> 0, value |-> 1], [at |-> 0, value |-> 2], [at |-> 1, value |-> 1], [at |-> 1, value |-> 2]} \/ now.items # <<now.at>> \/ now.at < 2

\* seen
seen_2 == \A r \in seen: r.at \in 0..1

\* wrong
wrong == now # [at |-> 1, value |-> 2]

\* kinds
\* Possible if TLC finds this violated.
kinds == TypeOK => ~(held \in {[type |-> "Bye"], [type |-> "Ack", at |-> 0], [type |-> "Ack", at |-> 1], [type |-> "Note", items |-> <<>>], [type |-> "Note", items |-> <<ana>>], [type |-> "Note", items |-> <<ben>>]} \/ held = ana)
========================================================================

---- records_of_several_types.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
INVARIANT TypeOK
INVARIANT reads
INVARIANT seen_2
INVARIANT wrong

---- records_of_several_types_kinds.cfg: kinds
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT kinds

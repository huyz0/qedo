-------------------- MODULE names_and_others --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [type |-> 0]

CONSTANT none, ana, ben, name_a_x, Nat_, list_, name_n

NameOrder == <<ana, ben, name_a_x, Nat_, list_, name_n>>
Before(a, b) ==
    \E i, j \in DOMAIN NameOrder:
        i < j /\ NameOrder[i] = a /\ NameOrder[j] = b
\* The members of a set as a sequence.
Sorted(set, Less(_, _)) ==
    CHOOSE s \in {
        [i \in 1..Cardinality(S) |->
            CHOOSE x \in S: Cardinality({y \in S: Less(y, x)}) = i - 1]: S \in {set}}: TRUE
Clerk == {ana, ben}

VARIABLES seat, n_of, asked, row, held, table, box, mix, Clerk_last, ch
vars == <<seat, n_of, asked, row, held, table, box, mix, Clerk_last, ch>>

is_number(s) == s \notin {ana, ben, name_a_x, Nat_, list_, name_n}
next(s) == IF s \in {ana, ben, name_a_x, Nat_, list_, name_n} \/ s = none \/ s = 1 THEN 0 ELSE s + 1

TypeOK ==
    /\ seat \in ({ana, ben, name_a_x, Nat_, list_, name_n} \cup (0..1) \cup (5..6)) \cup {none}
    /\ n_of \in [{ana, ben, name_a_x, Nat_, list_, name_n} -> {ana, ben, name_a_x, Nat_, list_, name_n} \cup (0..1) \cup (5..6)]
    /\ asked \in SUBSET ({ana, ben, name_a_x, Nat_, list_, name_n} \cup (0..1))
    /\ Len(row) <= 2 /\ row \in Seq({ana, ben, name_a_x, Nat_, list_, name_n} \cup BOOLEAN)
    /\ held \in {ana, ben, name_a_x, Nat_, list_, name_n} \cup (SUBSET (0..1))
    /\ table \in ({ana, ben, name_a_x, Nat_, list_, name_n} \cup [0..1 -> 0..1]) \cup {none}
    /\ box \in [to: {ana, ben, name_a_x, Nat_, list_, name_n} \cup (0..1)]
    /\ mix \in {1, 3, ana}
    /\ Clerk_last \in [Clerk -> ({ana, ben, name_a_x, Nat_, list_, name_n} \cup ([type: {"Give"}, n: 0..1, to: {ana, ben, name_a_x, Nat_, list_, name_n}] \cup [type: {"Stop"}])) \cup {none}]
    /\ Len(ch) <= 1 /\ ch \in Seq({ana, ben, name_a_x, Nat_, list_, name_n} \cup ([type: {"Give"}, n: 0..1, to: {ana, ben, name_a_x, Nat_, list_, name_n}] \cup [type: {"Stop"}]))

Init ==
    /\ seat = none
    /\ n_of = [x \in {ana, ben, name_a_x, Nat_, list_, name_n} |-> IF x = name_n THEN 0 ELSE x]
    /\ asked = {}
    /\ row = <<>>
    /\ held = {}
    /\ table = ana
    /\ box = [to |-> Nat_]
    /\ mix = 1
    /\ Clerk_last = [self \in Clerk |-> none]
    /\ ch = <<>>

Count ==
    /\ seat # none /\ is_number(seat) /\ seat < 6
    /\ seat' = (IF seat = 5 THEN 6 ELSE next(seat))
    /\ UNCHANGED <<n_of, asked, row, held, table, box, mix, Clerk_last, ch>>

Ask ==
    /\ \E who \in {0, 1, ana, ben, name_a_x, Nat_, list_, name_n}:
         /\ Cardinality(asked) = 0 /\ who \in {ana, 1}
         /\ asked' = {who, 0}
         /\ box' = [box EXCEPT !.to = who]
         /\ UNCHANGED <<seat, n_of, row, held, table, mix, Clerk_last, ch>>

Send ==
    /\ asked = {}
    /\ \E m \in {[type |-> "Stop"], name_a_x, [type |-> "Give", n |-> 0, to |-> ben]}:
         /\ Len(ch) < 1
         /\ ch' = Append(ch, m)
         /\ UNCHANGED <<seat, n_of, asked, row, held, table, box, mix, Clerk_last>>

Row ==
    /\ row = <<>>
    /\ row' = <<TRUE, Sorted({ben, name_a_x}, LAMBDA a, b: Before(a, b))[1]>>
    /\ UNCHANGED <<seat, n_of, asked, held, table, box, mix, Clerk_last, ch>>

Hold ==
    /\ row # <<>>
    /\ held' = (IF held = {} THEN {0} ELSE IF held = {0} THEN list_ ELSE {})
    /\ UNCHANGED <<seat, n_of, asked, row, table, box, mix, Clerk_last, ch>>

Table ==
    /\ LET test == table # none /\ table \notin {ana, ben, name_a_x, Nat_, list_, name_n}
       IN  /\ (~(table = ana) => (test => (~(table[0] = 0) => Assert(table # none /\ table \notin {ana, ben, name_a_x, Nat_, list_, name_n}, "table has no such place"))))
           /\ table' = (IF table = ana THEN (1 :> 0) @@ (0 :> 1) ELSE IF test THEN IF table[0] = 0 THEN none ELSE [table EXCEPT ![0] = table[0] - 1] ELSE table)
           /\ UNCHANGED <<seat, n_of, asked, row, held, box, mix, Clerk_last, ch>>

Change ==
    /\ table = none
    /\ n_of' = [n_of EXCEPT ![name_a_x] = IF (IF mix = 1 THEN ana ELSE 3) # 3 THEN IF mix = 1 THEN ana ELSE 3 ELSE 5]
    /\ mix' = (IF mix = 1 THEN ana ELSE 3)
    /\ UNCHANGED <<seat, asked, row, held, table, box, Clerk_last, ch>>

Take(self) ==
    /\ seat \in {ana, ben}
    /\ seat' = (IF seat = self THEN 5 ELSE none)
    /\ Clerk_last' = [Clerk_last EXCEPT ![self] = seat]
    /\ UNCHANGED <<n_of, asked, row, held, table, box, mix, ch>>

Sit(self) ==
    /\ seat = none
    /\ seat' = self
    /\ UNCHANGED <<n_of, asked, row, held, table, box, mix, Clerk_last, ch>>

On_m ==
    /\ ch # <<>>
    /\ LET msg == Head(ch)
           test == msg \notin {ana, ben, name_a_x, Nat_, list_, name_n} /\ msg.type = "Give" /\ msg.to = ben
           test_1 == msg \notin {ana, ben, name_a_x, Nat_, list_, name_n} /\ msg.type = "Stop"
       IN  /\ seat' = (IF test THEN msg.n ELSE IF msg = name_a_x THEN 6 ELSE IF test_1 THEN Nat_ ELSE seat)
           /\ asked' = (IF test THEN asked ELSE IF msg = name_a_x THEN asked ELSE IF test_1 THEN asked ELSE IF TRUE THEN asked \cup {1} ELSE asked)
           /\ ch' = Tail(ch)
           /\ UNCHANGED <<n_of, row, held, table, box, mix, Clerk_last>>

Next ==
    \/ Count
    \/ Ask
    \/ Send
    \/ Row
    \/ Hold
    \/ Table
    \/ Change
    \/ \E self \in Clerk: Take(self)
    \/ \E self \in Clerk: Sit(self)
    \/ On_m

Spec == Init /\ [][Next]_vars

\* a seat
a_seat == seat \in {0, 1, 5, 6, ana, ben, name_a_x, Nat_, list_, name_n} \/ seat = none

\* asked
asked_2 == 1 \in asked => (ana \notin asked \/ 0 \in asked)

\* text
text == row # <<TRUE, ben>>

\* wrong
wrong == held # list_

\* box
box_2 == box.to \in {ana, ben, name_a_x, Nat_, list_, name_n} \/ box.to < 1

\* gone
\* Possible if TLC finds this violated.
gone == TypeOK => ~(table = none)

\* mix
mix_2 == {mix} \subseteq {1, 3, ana}
================================================================

---- names_and_others.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
CONSTANT name_a_x = name_a_x
CONSTANT Nat_ = Nat_
CONSTANT list_ = list_
CONSTANT name_n = name_n
INVARIANT TypeOK
INVARIANT a_seat
INVARIANT asked_2
INVARIANT text
INVARIANT wrong
INVARIANT box_2
INVARIANT mix_2

---- names_and_others_gone.cfg: gone
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
CONSTANT name_a_x = name_a_x
CONSTANT Nat_ = Nat_
CONSTANT list_ = list_
CONSTANT name_n = name_n
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT gone

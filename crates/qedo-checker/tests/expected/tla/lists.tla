-------------------- MODULE lists --------------------
\* Lists
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [type |-> 0]

CONSTANT none

Elems(seq) == UNION {{s[i]: i \in DOMAIN s}: s \in {seq}}
\* The members of a set as a sequence.
Sorted(set, Less(_, _)) ==
    CHOOSE s \in {
        [i \in 1..Cardinality(S) |->
            CHOOSE x \in S: Cardinality({y \in S: Less(y, x)}) = i - 1]: S \in {set}}: TRUE
P == 1..2

VARIABLES l, log, maybe, gaps, q, deep, pair, sent, odd, got, net, plain
vars == <<l, log, maybe, gaps, q, deep, pair, sent, odd, got, net, plain>>

TypeOK ==
    /\ l \in Seq(Int)
    /\ log.steps \in Seq(0..9) /\ log.name \in {"red", "blue"}
    /\ maybe = none \/ maybe \in Seq({"red", "blue"})
    /\ gaps \in Seq({"red", "blue"} \cup {none})
    /\ DOMAIN q = {1, 2} /\ (\A k \in DOMAIN q: q[k] \in Seq({"red", "blue"}))
    /\ (\A i \in DOMAIN deep: Len(deep[i]) <= 1 /\ deep[i] \in Seq({"red", "blue"}))
    /\ Len(pair) = 2 /\ pair[1] \in Seq({"red", "blue"}) /\ pair[2] \in 0..1
    /\ sent \in BOOLEAN
    /\ (\A x \in odd: x \in Seq({"red", "blue"}))
    /\ \A c \in P: got[c] \in Seq({"red", "blue"})
    /\ Len(net) <= 2 /\ (\A i \in DOMAIN net: (net[i].type = "Batch" /\ net[i].items \in Seq({"red", "blue"})) \/ net[i].type = "Ping")
    /\ Len(plain) <= 1 /\ (\A i \in DOMAIN plain: plain[i] \in Seq({"red", "blue"}))

Init ==
    /\ l = <<>>
    /\ log = [steps |-> <<>>, name |-> "red"]
    /\ maybe = none
    /\ gaps = <<none>>
    /\ q = [x \in {1, 2} |-> <<>>]
    /\ deep = <<>>
    /\ pair = <<<<>>, 0>>
    /\ sent = FALSE
    /\ odd = {}
    /\ got = [self \in P |-> <<>>]
    /\ net = <<>>
    /\ plain = <<>>

Go ==
    /\ \E c \in {"red", "blue"}:
         /\ Len(l) < 2
         /\ IF Len(Append(l, 7)) <= 1000 /\ Append(l, 7) \in Seq(-8..8)
            THEN /\ Assert((log.steps \o <<Len(Append(l, 7))>>) \in Seq(0..9), "log would leave its type")
                 /\ IF Len((log.steps \o <<Len(Append(l, 7))>>)) <= 1000 /\ (log.steps \o <<Len(Append(l, 7))>>) \in Seq(0..9)
                    THEN /\ IF Len(Append(q[1], c)) <= 1000 /\ Append(q[1], c) \in Seq({"red", "blue"})
                            THEN /\ IF Len((deep \o <<<<c>>, <<>>>>)) <= 1000 /\ (\A i \in DOMAIN (deep \o <<<<c>>, <<>>>>): Len((deep \o <<<<c>>, <<>>>>)[i]) <= 1 /\ (deep \o <<<<c>>, <<>>>>)[i] \in Seq({"red", "blue"}))
                                    THEN /\ IF \A x \in (odd \cup {<<c>>}): Len(x) <= 1000 /\ x \in Seq({"red", "blue"})
                                            THEN /\ l' = Append(l, 7)
                                                 /\ log' = [log EXCEPT !.steps = log.steps \o <<Len(Append(l, 7))>>]
                                                 /\ maybe' = <<c>>
                                                 /\ gaps' = <<none, c>>
                                                 /\ q' = [q EXCEPT ![1] = Append(q[1], c)]
                                                 /\ deep' = deep \o <<<<c>>, <<>>>>
                                                 /\ pair' = [pair EXCEPT ![1] = <<c, c, c>>]
                                                 /\ odd' = odd \cup {<<c>>}
                                                 /\ UNCHANGED <<sent, got, net, plain>>
                                            ELSE UNCHANGED vars
                                    ELSE UNCHANGED vars
                            ELSE UNCHANGED vars
                    ELSE UNCHANGED vars
            ELSE UNCHANGED vars

Send ==
    /\ Len(l) = 2 /\ ~sent
    /\ Len(net) < 2
    /\ Len(plain) < 1
    /\ sent' = TRUE
    /\ net' = Append(net, [type |-> "Batch", items |-> <<"red", "blue", "red">>])
    /\ plain' = Append(plain, <<"blue", "blue">>)
    /\ UNCHANGED <<l, log, maybe, gaps, q, deep, pair, odd, got>>

Add(self) ==
    /\ Len(got[self]) < 2
    /\ IF Len(Append(got[self], "red")) <= 1000 /\ Append(got[self], "red") \in Seq({"red", "blue"})
       THEN /\ got' = [got EXCEPT ![self] = Append(got[self], "red")]
            /\ UNCHANGED <<l, log, maybe, gaps, q, deep, pair, sent, odd, net, plain>>
       ELSE UNCHANGED vars

Next ==
    \/ Go
    \/ Send
    \/ \E self \in P: Add(self)

Spec == Init /\ [][Next]_vars

\* types
types == \A x \in Elems(l): x = 7

\* log
log_2 == Len(log.steps) = Len(l) /\ log.steps = (LET s == Sorted(0..(Len(l) - 1), LAMBDA a, b: a < b) IN [i \in DOMAIN s |-> LET i_1 == s[i] IN i_1 + 1])

\* message
message == \A m \in Elems(net): m = [type |-> "Batch", items |-> <<"red", "blue", "red">>]

\* a list as a message
a_list_as_a_message == \A m \in Elems(plain): m = <<"blue", "blue">>

\* maybe
maybe_2 == maybe = none \/ Len(maybe) = 1

\* deep
deep_2 == Len(deep) = 2 * Len(l)

\* own
own == \A p \in P: Len(got[p]) <= 2

\* map
\* Possible if TLC finds this violated.
map == TypeOK => ~(q[1] = <<"red", "blue">> /\ q[2] = <<>>)

\* pair
\* Possible if TLC finds this violated.
pair_2 == TypeOK => ~(pair = <<<<"blue", "blue", "blue">>, 0>>)

\* sets
\* Possible if TLC finds this violated.
sets == TypeOK => ~(odd = {<<"red">>, <<"blue">>})
=====================================================

---- lists.cfg
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
INVARIANT TypeOK
INVARIANT types
INVARIANT log_2
INVARIANT message
INVARIANT a_list_as_a_message
INVARIANT maybe_2
INVARIANT deep_2
INVARIANT own

---- lists_map.cfg: map
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT map

---- lists_pair_2.cfg: pair
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT pair_2

---- lists_sets.cfg: sets
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT sets

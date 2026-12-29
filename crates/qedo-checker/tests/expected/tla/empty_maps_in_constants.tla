-------------------- MODULE empty_maps_in_constants --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [type |-> 0]

CONSTANT none, ana, ben

\* The members of a set as a sequence.
Sorted(set, Less(_, _)) ==
    CHOOSE s \in {
        [i \in 1..Cardinality(S) |->
            CHOOSE x \in S: Cardinality({y \in S: Less(y, x)}) = i - 1]: S \in {set}}: TRUE

VARIABLES q, n, rec, msg, maybe, name
vars == <<q, n, rec, msg, maybe, name>>

many(top) == LET s == Sorted(0..top, LAMBDA a, b: a < b) IN [i \in DOMAIN s |-> LET i_1 == s[i] IN {}]

TypeOK ==
    /\ DOMAIN q \subseteq {ana, ben} /\ (\A k \in DOMAIN q: q[k] \in 0..1)
    /\ n \in 0..1
    /\ rec \in {[a |-> {}, n |-> 0], [a |-> {}, n |-> 1]}
    /\ msg \in {[type |-> "Go", f |-> {}, n |-> 0], [type |-> "Go", f |-> {}, n |-> 1], [type |-> "Back", f |-> {}]}
    /\ maybe \in {none, <<{}, 0>>, <<{}, 1>>}
    /\ name \in {ana, ben, <<{}, 0>>, <<{}, 1>>}

Init ==
    /\ q = <<>>
    /\ n = 0
    /\ rec \in {[a |-> {}, n |-> 0], [a |-> {}, n |-> 1]}
    /\ msg \in {[type |-> "Go", f |-> {}, n |-> 0], [type |-> "Go", f |-> {}, n |-> 1], [type |-> "Back", f |-> {}]}
    /\ maybe = none
    /\ name = ana

Set ==
    /\ \E k \in {ana, ben}:
         /\ q' = (k :> n) @@ q
         /\ n' = 1 - n
         /\ UNCHANGED <<rec, msg, maybe, name>>

Clear ==
    /\ q' = <<>>
    /\ UNCHANGED <<n, rec, msg, maybe, name>>

Pick ==
    /\ \E r \in {[a |-> {}, n |-> 0], [a |-> {}, n |-> 1]}:
         /\ \E m \in {[type |-> "Go", f |-> {}, n |-> 0], [type |-> "Go", f |-> {}, n |-> 1], [type |-> "Back", f |-> {}]}:
              /\ rec' = r
              /\ msg' = m
              /\ maybe' = (IF maybe = none THEN <<{}, n>> ELSE none)
              /\ name' = (IF name = ana THEN <<{}, n>> ELSE ana)
              /\ UNCHANGED <<q, n>>

Next ==
    \/ Set
    \/ Clear
    \/ Pick

Spec == Init /\ [][Next]_vars

\* pair
pair == <<<<>>, 1>> # <<q, n>> \/ (n = 1 /\ q = <<>>)

\* list
\* Possible if TLC finds this violated.
list == TypeOK => ~(<<<<>>, (ana :> 1)>> = <<IF q # <<>> THEN <<>> ELSE q, q>>)

\* list of others
list_of_others == <<<<>>, (ana :> 1)>> # <<q, q>>

\* record
record == ([a |-> <<>>, n |-> 1] = [a |-> q, n |-> n]) = (q = <<>> /\ n = 1)

\* map
\* Possible if TLC finds this violated.
map == TypeOK => ~((ana :> <<>>) @@ (ben :> (ben :> 1)) = (ben :> q) @@ (ana :> <<>>))

\* set
\* Possible if TLC finds this violated.
set == TypeOK => ~({q, <<>>} = {<<>>, (ana :> 1)})

\* message
message == ([type |-> "Go", f |-> <<>>, n |-> 1] = [type |-> "Go", f |-> q, n |-> n]) = (q = <<>> /\ n = 1)

\* a record
a_record == (([a |-> <<>>, n |-> rec.n]) = [a |-> q, n |-> n]) = (q = <<>> /\ n = rec.n)

\* a message
a_message == (IF msg.type = "Go" THEN [type |-> "Go", f |-> <<>>, n |-> msg.n] ELSE msg) = [type |-> "Go", f |-> q, n |-> 0] => q = <<>>

\* a message back
\* Possible if TLC finds this violated.
a_message_back == TypeOK => ~((IF msg.type = "Back" THEN [type |-> "Back", f |-> <<>>] ELSE msg) = [type |-> "Back", f |-> q] /\ q = <<>>)

\* maybe
maybe_2 == maybe = none \/ maybe[2] = n \/ (IF maybe = none THEN none ELSE (<<<<>>, maybe[2]>>)) # <<q, n>>

\* is some
\* Possible if TLC finds this violated.
is_some == TypeOK => ~((IF maybe = none THEN none ELSE (<<<<>>, maybe[2]>>)) = <<q, n>>)

\* name
\* Possible if TLC finds this violated.
name_2 == TypeOK => ~((IF name \in {ana, ben} THEN name ELSE (<<<<>>, name[2]>>)) = <<q, n>>)

\* no name
no_name == name # ana \/ (IF name \in {ana, ben} THEN name ELSE (<<<<>>, name[2]>>)) # <<q, n>>

\* many
\* Possible if TLC finds this violated.
many_2 == TypeOK => ~((CHOOSE y \in {[i \in DOMAIN x |-> <<>>]: x \in {many(1)}}: TRUE) = <<q, q>>)

\* not many
not_many == q = <<>> \/ (CHOOSE y \in {[i \in DOMAIN x |-> <<>>]: x \in {many(1)}}: TRUE) # <<q, q>>

\* each
\* Possible if TLC finds this violated.
each == TypeOK => ~([k \in {ana, ben} |-> <<>>] = (ben :> q) @@ (ana :> q))

\* each in a set
\* Possible if TLC finds this violated.
each_in_a_set == TypeOK => ~({[k \in {ana, ben} |-> <<>>], (ben :> q) @@ (ana :> q)} = {[k \in {ana, ben} |-> q]})

\* deep
deep == <<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<LET s == Sorted(0..n, LAMBDA a, b: a < b) IN [i \in DOMAIN s |-> LET i_1 == s[i] IN <<>>]>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>> # <<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<LET s == Sorted(0..n, LAMBDA a, b: a < b) IN [i \in DOMAIN s |-> LET i_1 == s[i] IN q]>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>>> \/ q = <<>>
=======================================================================

---- empty_maps_in_constants.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
INVARIANT TypeOK
INVARIANT pair
INVARIANT list_of_others
INVARIANT record
INVARIANT message
INVARIANT a_record
INVARIANT a_message
INVARIANT maybe_2
INVARIANT no_name
INVARIANT not_many
INVARIANT deep

---- empty_maps_in_constants_list.cfg: list
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT list

---- empty_maps_in_constants_map.cfg: map
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT map

---- empty_maps_in_constants_set.cfg: set
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT set

---- empty_maps_in_constants_a_message_back.cfg: a message back
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT a_message_back

---- empty_maps_in_constants_is_some.cfg: is some
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT is_some

---- empty_maps_in_constants_name_2.cfg: name
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT name_2

---- empty_maps_in_constants_many_2.cfg: many
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT many_2

---- empty_maps_in_constants_each.cfg: each
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT each

---- empty_maps_in_constants_each_in_a_set.cfg: each in a set
SPECIFICATION Spec
CONSTANT none = none
CONSTANT ana = ana
CONSTANT ben = ben
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT each_in_a_set

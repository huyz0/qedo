-------------------- MODULE names_alike --------------------
\* Names alike
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

\* TLC compares fields in the order in which it finds their names.
FieldOrder == [type |-> 0]

CONSTANT none

VARIABLES votes, last_2, here, notes
vars == <<votes, last_2, here, notes>>

TypeOK ==
    /\ votes \in [{"ana", "ben", "cleo", "dan", "eve"} -> {"soup", "cake"} \cup {none}]
    /\ last_2 \in [type: {"Voted"}, who: {"ana", "ben", "cleo", "dan", "eve"}, dish: {"soup", "cake"}] \cup [type: {"nothing"}]
    /\ here \in {"chef", "guest", "waiter"}
    /\ Len(notes) <= 1 /\ notes \in Seq([type: {"Voted"}, who: {"ana", "ben", "cleo", "dan", "eve"}, dish: {"soup", "cake"}] \cup [type: {"nothing"}])

Init ==
    /\ votes = [x \in {"ana", "ben", "cleo", "dan", "eve"} |-> none]
    /\ last_2 = [type |-> "nothing"]
    /\ here \in {"chef", "guest", "waiter"}
    /\ notes = <<>>

Greet ==
    /\ here # "chef"
    /\ here' = "chef"
    /\ UNCHANGED <<votes, last_2, notes>>

Vote ==
    /\ \E v \in {"ana", "ben", "cleo", "dan", "eve"}:
         /\ \E d \in {"soup", "cake"}:
              /\ votes[v] = none
              /\ Len(notes) < 1
              /\ notes' = Append(notes, [type |-> "Voted", who |-> v, dish |-> d])
              /\ UNCHANGED <<votes, last_2, here>>

On_Voted ==
    /\ notes # <<>>
    /\ LET msg == Head(notes)
       IN  /\ msg.type = "Voted"
           /\ votes' = [votes EXCEPT ![msg.who] = msg.dish]
           /\ last_2' = [type |-> "Voted", who |-> msg.who, dish |-> msg.dish]
           /\ notes' = Tail(notes)
           /\ UNCHANGED here

Next ==
    \/ Greet
    \/ Vote
    \/ On_Voted

\* The run may stop here, so this is no deadlock.
Ended == \A x \in {"ana", "ben", "cleo", "dan", "eve"}: votes[x] # none
Terminating == Ended /\ UNCHANGED vars

Spec == Init /\ [][Next \/ Terminating]_vars

\* one winner
one_winner == Cardinality({d \in {"soup", "cake"}: \E m \in {{"ana", "ben", "cleo"}, {"ana", "ben", "dan"}, {"ana", "ben", "eve"}, {"ana", "cleo", "dan"}, {"ana", "cleo", "eve"}, {"ana", "dan", "eve"}, {"ben", "cleo", "dan"}, {"ben", "cleo", "eve"}, {"ben", "dan", "eve"}, {"cleo", "dan", "eve"}}: \A v \in m: votes[v] = d}) <= 1

\* the last one counts
the_last_one_counts == last_2 = [type |-> "nothing"] \/ (\E v \in {"ana", "ben", "cleo", "dan", "eve"}: \E d \in {"soup", "cake"}: last_2 = [type |-> "Voted", who |-> v, dish |-> d] /\ votes[v] = d)

\* a tie
\* Possible if TLC finds this violated.
a_tie == TypeOK => ~(\A d \in {"soup", "cake"}: Cardinality({v \in {"ana", "ben", "cleo", "dan", "eve"}: votes[v] = d}) = 2)

\* never empty again
never_empty_again == last_2 = [type |-> "nothing"] => (\A v \in {"ana", "ben", "cleo", "dan", "eve"}: votes[v] = none)

\* nobody votes twice
nobody_votes_twice == Cardinality({v \in {"ana", "ben", "cleo", "dan", "eve"}: votes[v] # none}) < 3
===========================================================

---- names_alike.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK
INVARIANT one_winner
INVARIANT the_last_one_counts
INVARIANT never_empty_again
INVARIANT nobody_votes_twice

---- names_alike_a_tie.cfg: a tie
SPECIFICATION Spec
CONSTANT none = none
CHECK_DEADLOCK FALSE
CONSTRAINT TypeOK
INVARIANT a_tie

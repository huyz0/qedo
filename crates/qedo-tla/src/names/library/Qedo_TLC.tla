----------------------------- MODULE Qedo_TLC -----------------------------
\* What the module `TLC` defines in terms of others. Written for Qedo.
LOCAL INSTANCE Integers
LOCAL INSTANCE FiniteSets
LOCAL INSTANCE Sequences

\* Each row of all members of `S` gives one of them.
Permutations(S) ==
  LET RECURSIVE Rows(_)
      Rows(T) == IF T = {} THEN {<<>>} ELSE UNION {{<<x>> \o r : r \in Rows(T \ {x})} : x \in T}
      RECURSIVE Row(_)
      Row(T) == IF T = {} THEN <<>> ELSE LET x == CHOOSE x \in T : TRUE IN <<x>> \o Row(T \ {x})
      first == Row(S)
      Place(x) == CHOOSE i \in 1..Len(first) : first[i] = x
  IN  {[x \in S |-> r[Place(x)]] : r \in Rows(S)}

\* As in TLC, each item goes in front of those that it is smaller than, one after the other. So this
\* also gives what TLC gives for an order that leaves some items open.
SortSeq(s, Op(_, _)) ==
  LET Put(t, x) ==
        IF t = <<>> \/ Op(x, t[1]) THEN <<x>> \o t
        ELSE LET k == CHOOSE k \in 1..Len(t) :
                        ~Op(x, t[k]) /\ \A j \in k+1..Len(t) : Op(x, t[j])
             IN  SubSeq(t, 1, k) \o <<x>> \o SubSeq(t, k + 1, Len(t))
      RECURSIVE Sorted(_)
      Sorted(n) == IF n = 0 THEN <<>> ELSE Put(Sorted(n - 1), s[n])
  IN  Sorted(Len(s))
=============================================================================

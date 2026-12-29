---- MODULE M ----
\* Definitions that use themselves, also as steps, and values from TLC itself.
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT a
VARIABLES q, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12

Map(F(_), S) == {F(e) : e \in S}
Tree == [id |-> "root", kids |-> {[id |-> "mid", kids |-> {[id |-> "leaf", kids |-> {}]}]}]
RECURSIVE Drain(_, _)
Drain(l, acc) == IF l = <<>> THEN x2' = acc ELSE Drain(Tail(l), acc + Head(l))
RECURSIVE Loop(_, _)
Loop(S, acc) ==
    IF S = {} THEN x3' = acc
    ELSE LET e == CHOOSE e \in S : TRUE IN Loop(S \ {e}, acc \cup {e, a})
RECURSIVE Each(_, _)
Each(A(_), S) == IF S = {} THEN TRUE ELSE \E e \in S : A(e) /\ Each(A, S \ {e})
RECURSIVE Do(_, _)
Do(i, A) == IF i = 0 THEN A ELSE Do(i - 1, A)
RECURSIVE Put(_, _, _)
Put(v, n, e) == IF n = 0 THEN v = e ELSE Put(v, n - 1, <<n>>)
Least(S) == CHOOSE e \in S : \A f \in S : e <= f
RECURSIVE Down(_, _)
Down(n, S) == IF S = {} THEN x7' = n ELSE \/ Down(Least(S), S \ {Least(S)}) \/ Down(0, {})

Init ==
    /\ q = <<1, 2>>
    /\ x1 = 0
    /\ x2 = 0
    /\ x3 = 0
    /\ x4 = 0
    /\ x5 = 0
    /\ x6 = 0
    /\ x7 = 0
    /\ x8 = 0
    /\ x9 = 0
    /\ x10 = [val |-> 0, prev |-> [val |-> 0, prev |-> <<>>]]
    /\ x11 = 2
    /\ x12 = 0
Next ==
    /\ q' = <<>>
    /\ x1' = LET RECURSIVE Ids(_)
                 Ids(t) == {t.id} \cup UNION Map(LAMBDA y : {y.id} \cup Ids(y), t.kids)
             IN Ids(Tree)
    /\ Drain(q, 0)
    /\ Loop({1, 2}, {})
    /\ Each(LAMBDA e : x4' = 4, {1, 2})
    /\ Do(x11, x5' = 5)
    /\ Put(x6', 2, "none")
    /\ Down(9, {4, 5})
    /\ x8' = TLCGet("level") % 5
    /\ x9' = LET n == CHOOSE n \in {2, 3} : TRUE IN n..4
    /\ x10' = [val |-> 1, prev |-> [x10 EXCEPT !.prev = <<>>]]
    /\ x11' \in {2, 3}
    /\ x12' = [<<1, 2, 3>> EXCEPT ![1] = "s", ![2] = {}]
====

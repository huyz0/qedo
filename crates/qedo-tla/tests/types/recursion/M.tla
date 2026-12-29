---- MODULE M ----
\* Definitions that use themselves, also as steps, and values from TLC itself.
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT a
VARIABLES q, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23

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
RECURSIVE Same(_)
Same(n) ==
    \/ n = 0 /\ x20' = n
    \/ \E i \in {0} : n > 0 /\ Same(i)
    \/ \E j \in {0} : n > 0 /\ Same(j)
Is(v, e) == v = e
Id(A) == A
Via(A(_)) == Do(1, A(23))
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
    /\ x13 = 0
    /\ x14 = 0
    /\ x15 = 0
    /\ x16 = 0
    /\ x17 = 0
    /\ x18 = 0
    /\ x19 = 0
    /\ x20 = 0
    /\ x21 = 0
    /\ x22 = 0
    /\ x23 = 0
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
    /\ Do(1, IF 1 = 1 THEN x13' = "if" ELSE TRUE)
    /\ Do(1, CASE 1 = 1 -> x14' = "case" [] OTHER -> TRUE)
    /\ Do(1, LET s == "let" IN x15' = s)
    /\ Do(1, /\ TRUE
             /\ x16' = "list")
    /\ Do(1, \E s \in {"some"} : x17' = s)
    /\ Do(1, <<x18' = 1 - x18>>_x18)
    /\ Do(1, Is(x19', "is"))
    /\ Do(1, Id(x22' = 22))
    /\ Via(LAMBDA k : x23' = k)
    /\ Same(1)
    /\ \E p, r, s \in {5} :
        LET RECURSIVE A(_), B(_), C(_)
            A(n) == IF n = 0 THEN {p} ELSE B(n - 1)
            B(n) == IF n = 0 THEN {{r}} ELSE C(n - 1)
            C(n) == IF n = 0 THEN {{{s}}} ELSE A(n - 1)
        IN x21' = <<A(0), A(1), A(2), B(0), B(1), B(2), C(0), C(1), C(2)>>
====

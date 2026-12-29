---- MODULE M ----
\* The ways to give a value to a variable in a step.
EXTENDS Integers, Sequences
CONSTANT a
VARIABLES x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24,
    y1, y2, y3, y4, y5, y6, y7, y8, y9

Eq(v, e) == v = e
Do(A) == A /\ TRUE
Do2(A(_)) == A(6)
Both(A, B) == A /\ B
Pass(A(_)) == \E k \in {a} : Do2(A) \/ A(k)
Through(v) == Eq(v, 3) \/ LET w == v IN w = "w"
RECURSIVE Rec(_, _)
Rec(n, v) == IF n = 0 THEN v = "end" ELSE \/ v = n \/ Rec(n - 1, v)
Set(v, e) == v' = e
alias == y2
Outer(v) == LET In(A) == A IN In(v = "y3")
---- MODULE A ----
VARIABLE m
Take == m' = m + 1 \/ m' = "taken"
====
Give == x23' = 23
I == INSTANCE A WITH m <- y8

Init ==
    /\ x1 = 0
    /\ x2 = 0
    /\ x3 = 0
    /\ x4 = 0
    /\ x5 = 0
    /\ x6 = 0
    /\ x7 = 0
    /\ x8 = 0
    /\ x9 = 0
    /\ x10 = 0
    /\ x11 = 0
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
    /\ x24 = 0
    /\ y1 = 0
    /\ y2 = 0
    /\ y3 = 0
    /\ y4 = 0
    /\ y5 = 0
    /\ y6 = 0
    /\ y7 = 0
    /\ y8 = 0
    /\ y9 = <<>>
Next ==
    /\ y6 = 0
    /\ \A i \in {1} : x1' = i
    /\ TRUE => x2' = 5
    /\ (1 = 1 => x3' = 5) /\ (1 = 2 => x3' = 6)
    /\ x4' \in {a}
    /\ x5' = {}
    /\ Eq(x6', 5)
    /\ Do(x7' = 6)
    /\ Do2(LAMBDA k : x8' = k)
    /\ \E i, j \in {1, 2} : i < j /\ x9' = <<i, j>>
    /\ \E <<i, j>> \in {<<1, "a">>} : x10' = [n |-> i, s |-> j]
    /\ LET t == x11' = 4 IN t
    /\ LET t(k) == x12' = k IN t(7)
    /\ IF 1 = 1 THEN x13' = 1 ELSE x13' = "no"
    /\ CASE 1 = 1 -> x14' = 1 [] OTHER -> x14' = "no"
    /\ (x15' = 1 \/ x15' = a) /\ x15' \in {1, 2, a}
    /\ (\A i \in {} : x16' = {}) /\ x16' = 5
    /\ Both(x17' = 1, x17' \in {1, 2})
    /\ Pass(LAMBDA k : Eq(x18', k))
    /\ Through(x19')
    /\ \E S \in SUBSET {1} : x20' = S
    /\ x21' = IF 1 = 1 THEN <<>> ELSE <<1>>
    /\ Rec(2, x22')
    /\ Do(Give)
    /\ LET g == x24' = 24 IN Do(g)
    /\ Set(y1, 5)
    /\ alias' = {5}
    /\ Outer(y3')
    /\ \A i \in {1, 2} : IF i = 1 THEN y4' = 7 ELSE y5' = "eight"
    /\ [y6' = 1]_y6
    /\ <<y7' = a>>_y7
    /\ I!Take
    /\ y9' = Append(y9, y1)
====

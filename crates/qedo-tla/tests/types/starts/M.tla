---- MODULE M ----
\* The ways to give a value to a variable in the first state.
EXTENDS Integers, Sequences
CONSTANT a
VARIABLES x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22

Eq(v, e) == v = e
Do(A) == A /\ TRUE
Do2(A(_)) == A(6)
Both(A, B) == A /\ B
Pass(A(_)) == \E k \in {a} : Do2(A) \/ A(k)
Through(v) == Eq(v, 3) \/ LET w == v IN w = "w"
RECURSIVE Rec(_, _)
Rec(n, v) == IF n = 0 THEN v = "end" ELSE \/ v = n \/ Rec(n - 1, v)

Init ==
    /\ \A i \in {1} : x1 = i
    /\ TRUE => x2 = 5
    /\ (1 = 1 => x3 = 5) /\ (1 = 2 => x3 = 6)
    /\ x4 \in {a}
    /\ x5 \in {{}}
    /\ Eq(x6, 5)
    /\ Do(x7 = 6)
    /\ Do2(LAMBDA k : x8 = k)
    /\ \E i, j \in {1, 2} : i < j /\ x9 = <<i, j>>
    /\ \E <<i, j>> \in {<<1, "a">>} : x10 = [n |-> i, s |-> j]
    /\ LET t == x11 = 4 IN t
    /\ LET t(k) == x12 = k IN t(7)
    /\ IF 1 = 1 THEN x13 = 1 ELSE x13 = "no"
    /\ CASE 1 = 1 -> x14 = 1 [] OTHER -> x14 = "no"
    /\ (x15 = 1 \/ x15 = a) /\ x15 \in {1, 2, a}
    /\ (\A i \in {} : x16 = {}) /\ x16 = 5
    /\ Both(x17 = 1, x17 \in {1, 2})
    /\ Pass(LAMBDA k : Eq(x18, k))
    /\ Through(x19)
    /\ \E S \in SUBSET {1} : x20 = S
    /\ x21 = IF 1 = 1 THEN <<>> ELSE <<1>>
    /\ Rec(2, x22)
Next == UNCHANGED <<x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22>>
====

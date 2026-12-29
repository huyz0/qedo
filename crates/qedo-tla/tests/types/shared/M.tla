---- MODULE M ----
\* Values of `LET` in a recursion, sets with many members, and sets without end as arguments.
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS N
RECURSIVE OrT(_), Stop(_), Size(_, _), Pow(_), MaxS(_), Two(_), Loopy(_), AndR(_), Cs(_), Sw(_, _), Hi(_), Lo(_), Mp(_), Ex(_), Du(_), Or2(_), Im(_), Ch(_)
Pow(n) == IF n = 0 THEN 1 ELSE LET h == Pow(n-1) IN IF h > 0 THEN h+1 ELSE h
MaxS(s) == IF Len(s) = 1 THEN Head(s) ELSE LET m == MaxS(Tail(s)) IN IF m > Head(s) THEN m ELSE Head(s)
Two(s) == IF s = <<>> THEN <<>> ELSE LET rest == Two(Tail(s)) m == Len(rest) IN IF m > 3 THEN <<m>> \o rest ELSE rest \o <<Head(s)>>
Loopy(S) == IF S = {} THEN {0} ELSE LET e == CHOOSE q \in S : \A w \in S : q <= w  sub == Loopy(S \ {e}) IN {z \in S : \A y \in sub : y <= z} \cup {z \in S : z = e}
AndR(n) == n > 0 => LET b == AndR(n - 1) IN n < 100 /\ b /\ (n = 7 \/ b)
Cs(n) == LET c == Cs(n - 1) IN CASE n = 0 -> 1 [] n = 1 -> c + c [] OTHER -> c - 1 + c
fi == [i \in 1..2 |-> i]
fl == Append(<<1>>, 2)
Ap(F(_,_), a, b) == F(a, b)
Ap1(F(_), a) == F(a)
In1(a, S) == a \in S
Sw(n, m) == IF n = 0 THEN m ELSE LET a == Sw(n - 1, m) b == Sw(m, n - 1) IN IF m > 9 THEN a + b + a ELSE LET q == {n + w : w \in {a}} IN IF q = {} THEN 0 ELSE a + 1
Hi(n) == IF n = 0 THEN {0} ELSE LET h == Hi(n - 1) S == 1..n IN {z + 1 : z \in h} \cup {z : z \in S} \cup h
Lo(S) == S = {} \/ LET h == Lo(S \ {Cardinality(S)}) IN \A z \in S : h /\ z > 0
Ex(S) == S # {} /\ LET h == Ex(S \ {Cardinality(S)}) IN \E z \in S : h \/ z = 1
Mp(S) == IF Cardinality(S) = 1 THEN 1 ELSE LET h == Mp(S \ {Cardinality(S)}) IN [z \in S |-> h + z][1]
Du(n) == IF n = 0 THEN 1 ELSE LET a == Du(n - 1) b == a + 1 c == b * b IN IF c > 100 THEN a ELSE b + c - a
Or2(n) == LET h == Or2(n - 1) IN n = 0 \/ (h /\ h) \/ n = 99
Im(n) == LET h == Im(n - 1) IN n # 0 => (h => h)
Ch(n) == IF n = 0 THEN 0 ELSE LET h == Ch(n - 1) IN CHOOSE z \in 0..50 : z = h + 1
Lazy(n) == LET h == Pow(n) IN IF n < 0 THEN 0 ELSE h + h
Nat3 == {n \in Nat : n < 3}
Out(T(_), v) == T(v) \/ T(v + 1)
OrT(n) == LET h == OrT(n - 1)[1] IN <<n = 0 \/ ~h, n = 0 \/ h>>
Stop(n) == LET h == Stop(n - 1) IN \E z \in 0..1 : z >= n \/ (h /\ (z = 1 \/ h) /\ z = 1)
Size(n, T) == IF n = 0 THEN Cardinality(T) ELSE
    LET p == Size(n - 1, T)
        Of(S) == LET h == Size(n - 1, S)  k == h + p IN (h * k + k) % 97
    IN Of({w \in T : w # n}) + p
Fg(n) == LET g[i \in 0..3] == IF i = 0 THEN n ELSE g[i - 1] + n  h == g[3] IN h + h * h

VARIABLES x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14,
    x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28,
    x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42,
    x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56,
    x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70,
    x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84

\* The operator has another `v` in each round.
\* What is computed twice at the end of each round has a name.
RECURSIVE Args(_), Below(_), Above(_), Twice(_), Arms(_)
Args(n) == IF n = 0 THEN 1 ELSE LET h == Args(n - 1)  F(a) == a * a + h IN (F(Args(n - 1)) + h) % 7
Below(n) == IF n = 0 THEN {0} ELSE {n} \cup Below(n - 1)
Above(n) == IF n = 0 THEN {5} ELSE LET h == Above(n - 1) IN {i \in Below(n) : i > 1 /\ h # {i} /\ i \notin h}
Twice(n) == IF n = 0 THEN 1 ELSE LET F(a) == Twice(n - 1) + a IN F(1) * F(1) + F(2)
\* Only one of the arms computes the value.
Arms(n) == IF n = 0 THEN 1 ELSE LET h == Arms(n - 1) IN IF n > 2 THEN h * 3 ELSE h + 1
RECURSIVE First(_, _)
First(v, n) ==
    LET Then(F(_)) == F("c") \o First("b", n - 1)
    IN IF n = 0 THEN <<>> ELSE Then(LAMBDA y : <<v, y>>)
Init ==
    /\ x1 = ([[a |-> <<1>>, b |-> {1}] EXCEPT !.a = <<2>>, !.b = {2}])
    /\ x2 = ([[a |-> {}, b |-> <<>>, c |-> 0] EXCEPT !.a = @ \cup {1}, !.c = 1, !.b = Append(@, 1)])
    /\ x3 = ([<<{1}, <<1>>>> EXCEPT ![1] = {2}, ![2] = <<3>>])
    /\ x4 = (Pow(30))
    /\ x5 = (MaxS([i \in 1..30 |-> i % 7]))
    /\ x6 = (Two([i \in 1..30 |-> i]))
    /\ x7 = (Loopy(1..25))
    /\ x8 = (AndR(30))
    /\ x9 = (Cs(20))
    /\ x10 = (LET g[n \in 0..60] == IF n = 0 THEN 1 ELSE LET h == g[n-1] IN IF h > 0 THEN h + 1 ELSE h IN g[50])
    /\ x11 = ([val |-> 1, kids |-> <<[val |-> 2, kids |-> <<>>]>>])
    /\ x12 = ([l |-> {[l |-> {}]}])
    /\ x13 = (<<[a |-> {}], [a |-> {[b |-> {}]}], [b |-> {[a |-> {}]}]>>)
    /\ x14 = (LET f == [i \in 1..30 |-> i] IN {[f EXCEPT ![k+0] = @ + 1, ![k+1] = @ + 1, ![k+2] = @ + 1][1] : k \in 1..2})
    /\ x15 = ({1} \in (SUBSET (1..17) \ {{}}))
    /\ x16 = ({1} \in {S \in SUBSET (1..60) : S # {}})
    /\ x17 = ({{1,2}} \in SUBSET SUBSET (1..60))
    /\ x18 = (Append([i \in 1..19 |-> 1], 1) \in [1..20 -> 1..3])
    /\ x19 = ([a |-> 1, b |-> 2] \in [{"a", "b"} -> 1..100000])
    /\ x20 = (\A f \in {[i \in 1..15 |-> 1]} : f \in {g \in [1..15 -> 1..4] : g[1] = 1})
    /\ x21 = (fi \in Nat \X Nat)
    /\ x22 = (fl \in Nat \X Nat)
    /\ x23 = (<<1, 2, 3>> \in Nat \X Nat)
    /\ x24 = (fl \in Nat \X Nat \X Nat)
    /\ x25 = ([x \in {"a", "b"} |-> 1] \in [a : Nat, b : Nat])
    /\ x26 = ([x \in {"a", "c"} |-> 1] \in [a : Nat, b : Nat])
    /\ x27 = (Ap(\in, 1, Nat))
    /\ x28 = (Ap(\subseteq, {1}, Nat))
    /\ x29 = (Ap(In1, 1, Nat))
    /\ x30 = (Ap1(LAMBDA S : 1 \in S, Nat))
    /\ x31 = (Ap1(LAMBDA S : \A z \in {1, -1} : z \in S, Nat))
    /\ x32 = (Sw(3, 4))
    /\ x33 = (Sw(2, 11))
    /\ x34 = (Hi(25))
    /\ x35 = (Lo(1..25))
    /\ x36 = (Ex(1..25))
    /\ x37 = (Mp(1..25))
    /\ x38 = (Du(9))
    /\ x39 = (Or2(30))
    /\ x40 = (Im(30))
    /\ x41 = (Ch(25))
    /\ x42 = (Lazy(-1))
    /\ x43 = (Lazy(5))
    /\ x44 = ({Lazy(z) : z \in {1, 2}})
    /\ x45 = (LET P == Pow(3) Q == P + 1 IN <<Q, P, Q>>)
    /\ x46 = (LET P == Pow(3) IN [z \in 1..2 |-> IF z = 1 THEN P ELSE P + P])
    /\ x47 = (LET P(z) == Pow(z) IN P(1) + P(1))
    /\ x48 = ({1, 2} \in (SUBSET (1..30) \cap SUBSET {1, 2, 3}))
    /\ x49 = ({1, 40} \in (SUBSET (1..30) \cup SUBSET {1, 40}))
    /\ x50 = ({{1}, {2}} \subseteq (SUBSET (1..30) \ {{}}))
    /\ x51 = ({} \in (SUBSET (1..30) \ {{}}))
    /\ x52 = (<<{1}, 2>> \in (SUBSET (1..30)) \X (1..5))
    /\ x53 = (\E f \in {fi, [i \in 1..2 |-> 5]} : f \in [1..2 -> 1..100000])
    /\ x54 = ([z \in 1..3 |-> z] \in [1..3 -> Nat])
    /\ x55 = (fl \in [1..2 -> Nat])
    /\ x56 = (fl \in [1..3 -> Nat])
    /\ x57 = (fl \in [1..2 -> 1..100000])
    /\ x58 = (<<1, 2>> \in [1..2 -> 1..100000])
    /\ x59 = (fl \in Seq(1..5))
    /\ x60 = (fi \in Seq(1..5))
    /\ x61 = (fi \in Nat \X {1})
    /\ x62 = ([a |-> {1}, b |-> 2] \in [a : SUBSET (1..40), b : 1..5])
    /\ x63 = ([x \in {"a", "b"} |-> 1] \in [a : Nat, b : {5}])
    /\ x64 = ([a |-> 1] \in [a : Nat, b : Nat])
    /\ x65 = (Ap(\notin, 1, Nat))
    /\ x66 = (Ap(LAMBDA y, T : y \in T /\ y + 1 \in T, -1, Nat))
    /\ x67 = (Ap(\in, 1, 1..3))
    /\ x68 = (Ap(\cup, {1}, {2}))
    /\ x69 = (Out(LAMBDA z : z \in Nat, -1))
    /\ x70 = (Out(LAMBDA z : In1(z, Nat3), 2))
    /\ x71 = ([[a |-> 1, b |-> [c |-> 2, d |-> 3]] EXCEPT !.b.c = 5, !.a = @ + 1, !.b.d = @ + 2])
    /\ x72 = (LET k == Pow(1) IN [[i \in 1..3 |-> i] EXCEPT ![k] = 7, ![k + 1] = @ + 1, ![2] = @ * 5])
    /\ x73 = (LET k == Pow(1) IN [[i \in 1..3 |-> <<i, i>>] EXCEPT ![k][1] = 7, ![2][k] = @ + 1, ![k][1] = @ + 1])
    /\ x74 = (OrT(25))
    /\ x75 = (<<Stop(0), Stop(1), Stop(2)>>)
    /\ x76 = (Size(12, 1..15))
    /\ x77 = (Fg(2))
    /\ x78 = (LET f[i \in 1..3, j \in 1..2] == IF i = 1 THEN 10 * j ELSE f[i - 1, j] + i IN <<f[<<3, 2>>], f[2, 1]>>)
    /\ x79 = (LET f[p \in (1..3) \X (1..2)] == IF p[1] = 1 THEN 10 * p[2] ELSE f[p[1] - 1, p[2]] + p[1] IN <<f[<<3, 2>>], f[<<2, 1>>]>>)
    /\ x80 = (LET r == First("a", 2) IN <<r[3] = "b", r[1] = "b">>)
    /\ x81 = (Args(4))
    /\ x82 = (Above(3))
    /\ x83 = (Twice(3))
    /\ x84 = (Arms(4))
Next == UNCHANGED <<x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14,
    x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28,
    x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42,
    x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56,
    x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70,
    x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84>>
====

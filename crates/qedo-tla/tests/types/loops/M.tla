---- MODULE M ----
\* Recursions whose `LET` values are used in loops with names like those that the import gives,
\* and members and records that are only sometimes of one kind.
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS N
RECURSIVE R(_)
R(n) == IF n = 0 THEN 1 ELSE R(n - 1) + 1
RECURSIVE S1(_)
S1(n) == IF n = 0 THEN {5} ELSE LET big == {x \in S1(n-1) : x > 0} x == CHOOSE y \in big : \A z \in big : y <= z IN {x, x + 1}
RECURSIVE S2(_)
S2(n) == IF n = 0 THEN 0 ELSE LET p == S2(n-1) IN p + p + n
RECURSIVE T1(_)
T1(S) == IF S = {} THEN <<>> ELSE LET e == CHOOSE <<a, b>> \in S : \A <<c, d>> \in S : a <= c r == T1(S \ {e}) IN r \o r \o <<e>>
RECURSIVE T2(_)
T2(s) == IF s = <<>> THEN <<<<9>>>> ELSE LET r == T2(Tail(s)) h == Head(s) IN [r EXCEPT ![1] = h] \o r \o <<SubSeq(h, 2, 2)>>
RECURSIVE T3(_)
T3(i) == IF i = 0 THEN <<0, 0, 0>> ELSE LET r == T3(i - 1) q == SubSeq(r, 1, 2) \o <<r[1] + i>> IN q \o q
RECURSIVE T4(_)
T4(k) == IF k = 0 THEN [j \in 1..3 |-> j] ELSE LET r == T4(k - 1) IN [r EXCEPT ![k] = @ + r[k]]
RECURSIVE T5(_)
T5(x) == IF x = 0 THEN {<<1, 2>>} \cup {<<3>>} ELSE LET r == T5(x - 1) IN r \cup {<<Cardinality(r)>>} \cup {<<x, x>>}
RECURSIVE U1(_, _)
U1(n, s) == IF n = 0 THEN 1 ELSE LET i == U1(n - 1, s) t == [s EXCEPT ![i] = 9] IN IF i > 5 THEN 1 ELSE IF t[1] = 9 /\ t[2] # 9 THEN i + 1 ELSE IF t = s THEN 7 ELSE i + 2
RECURSIVE U2(_)
U2(n) == IF n = 0 THEN <<1, 2, 3>> ELSE LET f == U2(n - 1) i == Len(f) - 2 IN [f EXCEPT ![i] = f[i] + i, ![i + 1] = @ + i]
RECURSIVE Place(_, _)
Place(x, s) == IF s = <<>> THEN 1 ELSE IF Head(s) >= x THEN 1 ELSE 1 + Place(x, Tail(s))
Put(x, s) == LET i == Place(x, s) new == [s EXCEPT ![i] = x] IN IF i > Len(s) THEN Append(s, x) ELSE IF new = s THEN s ELSE new
Swap(s) == LET i == Place(3, s) t == [s EXCEPT ![i] = s[1]] IN <<i, t, t>>
Swap2(s) == LET i == Place(3, s) t == SubSeq(s, 1, i) IN IF Len(t) > i THEN s ELSE t \o t
RECURSIVE Close(_)
Close(S) == LET big == {x \in S : x > 1} x == CHOOSE x \in S : TRUE IN IF S = {} THEN 0 ELSE x + Close(S \ {x})
RECURSIVE Best(_)
Best(S) == IF S = {} THEN 0 ELSE LET e == CHOOSE q \in S : TRUE rest == Best(S \ {e}) m == IF e > rest THEN e ELSE rest IN m
RECURSIVE Sum(_)
Sum(S) == IF S = {} THEN 0 ELSE LET k == CHOOSE q \in S : \A r \in S : q <= r IN k + Sum(S \ {k})
RECURSIVE Sel(_, _)
Sel(s, n) == IF n = 0 THEN s ELSE LET t == Sel(s, n - 1) i == t[1] IN [t EXCEPT ![i] = n]
RECURSIVE Q1(_)
Q1(n) == IF n = 0 THEN <<2, 1, 3>> ELSE LET t == Q1(n - 1) i == Place(3, t) u == [t EXCEPT ![i] = t[1]] IN IF u = t THEN u ELSE [u EXCEPT ![1] = i]
RECURSIVE Q2(_)
Q2(n) == IF n = 0 THEN {<<1, 1>>} ELSE LET t == Q2(n - 1) k == Cardinality(t) f == [[j \in 1..9 |-> 0] EXCEPT ![k] = 1] IN IF f[k] = 1 /\ f[k + 1] = 0 THEN t \cup {<<k, n>>} ELSE t
Mk(n) == [w |-> [t \in 1..n |-> 0], n |-> n]
Ap(F(_), a) == F(a)
D2 == {<<1, 2>>, <<3, 4>>} \ {<<0, 0>>}
L2(S) == {<<z, 2>> : z \in S}
F1(x) == D2 \cup {<<x>>}
F2(x) == <<D2 \cup {<<x>>}, x>>
F3(x, S) == LET h == <<R(x), L2(S) \cup {<<x>>}>> IN <<h, h>>
F4(x, m) == [i \in {1, 2} |-> [m EXCEPT ![x] = i]]
F5(k, m) == [m EXCEPT ![k] = @ + k]
F6(i, l) == [l EXCEPT ![i] = @ + i, ![i + 1] = i]
F7(t, l) == {t} \cup {l}
F8(k, f, g) == [x \in {k} |-> (f @@ g)[k]]
F9(m, k) == LET q == <<R(k), m \cup {<<k>>}>> IN <<q, q>>
RECURSIVE H1(_)
H1(n) == IF n = 0 THEN 1 ELSE LET a == H1(n-1) b == a + a d == b IN d + b
RECURSIVE H2(_)
H2(n) == IF n = 0 THEN 1 ELSE LET a == H2(n-1) b == a + 1 d == b + a IN IF d > 100 THEN a ELSE d + b
RECURSIVE H3(_)
H3(n) == IF n = 0 THEN 1 ELSE LET a == H3(n-1) add(y) == (y + a) % 100 IN add(1) + add(2)
RECURSIVE H4(_)
H4(n) == CASE n = 0 -> 1 [] n > 0 -> LET a == H4(n-1) IN (a + a) % 100
RECURSIVE H5(_)
H5(S) == IF S = {} THEN 0 ELSE LET x == CHOOSE x \in S : TRUE r == H5(S \ {x}) s == r + x IN IF s > 10 THEN s ELSE s + r
RECURSIVE H6(_)
H6(S) == LET x == CHOOSE x \in S : TRUE r == H6(S \ {x}) IN IF S = {} THEN 0 ELSE IF r % 2 = 0 THEN r + 1 ELSE r + 2
RECURSIVE A1(_)
A1(n) == IF n = 0 THEN {1} ELSE LET h == A1(n-1) IN {z \in 1..5 : z > 1 /\ z - 1 \in h}
RECURSIVE A2(_)
A2(n) == IF n = 0 THEN {1} ELSE LET h == A2(n-1) IN {z \in 1..5 : z \in h \/ z - 1 \in h}
RECURSIVE A3(_)
A3(n) == IF n = 0 THEN {1} ELSE LET h == A3(n-1) IN h \cup {z \in 1..5 : \E y \in 1..5 : y = z - 1 /\ y \in h}
RECURSIVE A4(_)
A4(n) == IF n = 0 THEN {1} ELSE LET h == A4(n-1) IN h \cup {IF z > 4 THEN z ELSE z + Cardinality(h) : z \in 1..5}
RECURSIVE A5(_)
A5(n) == IF n = 0 THEN [i \in 1..3 |-> i] ELSE LET h == A5(n-1) IN [i \in 1..3 |-> IF i = 1 THEN 1 ELSE h[i-1] + 1]
RECURSIVE A6(_)
A6(n) == IF n = 0 THEN 1 ELSE LET h == A6(n-1) IN IF n = 1 THEN 5 ELSE IF n = 2 THEN h ELSE IF h > 50 THEN h - 40 ELSE h + 1
RECURSIVE A7(_)
A7(n) == IF n = 0 THEN 1 ELSE LET h == A7(n-1) k == IF h > 50 THEN 1 ELSE h IN IF k > 5 THEN k - 1 ELSE k + 1
RECURSIVE A8(_)
A8(n) == IF n = 0 THEN {1} ELSE LET h == A8(n-1) IN IF \E z \in 1..5 : z > 6 /\ z \in h THEN h ELSE h \cup {n % 4}
RECURSIVE A9(_)
A9(n) == IF n = 0 THEN {1} ELSE LET h == A9(n-1) new == {z + 1 : z \in h} \ h IN IF new = {} THEN h ELSE h \cup {z \in new : z < 7}
RECURSIVE B1(_)
B1(n) == IF n = 0 THEN 1 ELSE LET a == B1(n-1) b == a + 1 d == b * a IN IF d > 90 THEN 1 ELSE d + b
RECURSIVE B2(_)
B2(n) == IF n = 0 THEN 1 ELSE LET a == B2(n-1) IN IF (n > 100 \/ a > 1) = (a > 2) THEN 1 ELSE 2
RECURSIVE B3(_)
B3(n) == IF n = 0 THEN <<1>> ELSE LET p == B3(n-1) l == Len(p) IN IF l > 5 THEN <<l>> ELSE p \o <<p[l] + l>>
RECURSIVE B4(_)
B4(n) == IF n = 0 THEN 0 ELSE LET p == B4(n-1) q == (p * 2) % 13 r == q + p IN CASE r > 10 -> q [] r < 5 -> r + 1 [] OTHER -> p + 1
RECURSIVE B5(_)
B5(n) == IF n = 0 THEN 0 ELSE LET p == B5(n-1) IN CASE n = 1 -> 1 [] n % 2 = 0 /\ p > 3 -> p [] OTHER -> p + 1
RECURSIVE B6(_)
B6(n) == IF n = 0 THEN [a |-> 0, b |-> 0] ELSE LET p == B6(n-1) IN [a |-> p.b, b |-> IF n = 3 THEN 9 ELSE p.a + 1]
RECURSIVE B7(_, _)
B7(n, S) == IF n = 0 THEN S ELSE LET p == B7(n-1, S) f == [z \in 1..3 |-> z \in p] IN {z \in 1..3 : f[z] \/ (z > 1 /\ f[z-1])}
RECURSIVE B8(_)
B8(n) == IF n = 0 THEN 0 ELSE LET p == B8(n-1) IN IF n > 100 /\ p = 1 THEN 1 ELSE p + 1
RECURSIVE C1(_)
C1(n) == IF n = 0 THEN 0 ELSE LET p == C1(n-1) IN IF n > 100 \/ p # 1 THEN p + 1 ELSE p
RECURSIVE C2(_)
C2(n) == IF n = 0 THEN 0 ELSE LET p == C2(n-1) q == [i \in 1..2 |-> p + i] IN q[1] + (q[2] - p - 2) - q[1] + n
fm == [i \in 1..29 |-> 1]
fe == [i \in 1..30 |-> 1]
ff == [x \in {"a", "b"} |-> 1]
TypeOK(f) == f \in [1..30 -> 1..3]
RECURSIVE W1(_)
W1(n) == LET f == [i \in 1..n |-> n] IN IF n = 0 THEN f \in [1..30 -> 1..3] ELSE f \in [1..30 -> 1..3] \/ W1(n - 1)

VARIABLES w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14,
    w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28,
    w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40, w41, w42,
    w43, w44, w45, w46, w47, w48, w49, w50, w51, w52, w53, w54, w55, w56,
    w57, w58, w59, w60, w61, w62, w63, w64, w65, w66, w67, w68, w69, w70,
    w71, w72, w73, w74, w75, w76, w77, w78, w79, w80, w81, w82, w83, w84,
    w85, w86, w87, w88, w89, w90, w91, w92, w93, w94, w95, w96, w97, w98,
    w99, w100, w101, w102, w103, w104, w105, w106, w107, w108, w109, w110, w111, w112,
    w113, w114, w115, w116, w117, w118, w119, w120, w121, w122, w123, w124, w125, w126,
    w127, w128, w129, w130, w131, w132, w133, w134, w135, w136, w137, w138, w139, w140,
    w141, w142, w143, w144, w145, w146, w147, w148, w149, w150, w151, w152, w153, w154,
    w155, w156, w157, w158, w159, w160, w161, w162, w163, w164, w165, w166, w167, w168,
    w169, w170, w171, w172, w173, w174, w175, w176, w177, w178, w179, w180, w181, w182,
    w183, w184, w185, w186, w187, w188, w189, w190, w191, w192, w193, w194, w195, w196,
    w197, w198, w199, w200, w201, w202, w203, w204, w205, w206, w207, w208, w209, w210,
    w211, w212, w213, w214, w215, w216, w217, w218, w219, w220, w221, w222, w223, w224,
    w225, w226, w227, w228, w229, w230, w231, w232, w233, w234, w235, w236, w237, w238,
    w239, w240, w241, w242, w243, w244, w245, w246, w247, w248, w249, w250, w251, w252

Init ==
    /\ w1 = (LET g == <<R(2), [m \in 1..1 |-> 1]>> m == <<g, g>> IN <<m, m>>)
    /\ w2 = (LET g == {x \in 1..R(2) : x > 1} x == Cardinality(g) + Cardinality(g) IN x + x)
    /\ w3 = (LET big == {x \in 1..R(2) : x > 1} x == CHOOSE y \in big : \A z \in big : y <= z IN x + x)
    /\ w4 = (LET big == {x \in 1..R(2) : x > 1} x == CHOOSE y \in big : TRUE IN x + x)
    /\ w5 = (LET big == {x \in 1..R(2) : x > 1} x == Cardinality(big) IN x + x)
    /\ w6 = (LET big == {x \in 1..R(2) : x > 1} y == Cardinality(big) + Cardinality(big) IN y + y)
    /\ w7 = (S1(3))
    /\ w8 = (S2(5))
    /\ w9 = (T1({<<1, 2>>, <<3, 4>>}))
    /\ w10 = (T2(<<<<1, 2>>, <<3, 4>>>>))
    /\ w11 = (T3(3))
    /\ w12 = (T4(3))
    /\ w13 = (T5(3))
    /\ w14 = (LET i == R(1) g == [Append(<<1, 2>>, 3) EXCEPT ![i] = 5] IN <<i, i, g, g>>)
    /\ w15 = (LET i == R(1) + 0 g == [Append(<<1, 2>>, 3) EXCEPT ![i] = 5] IN <<i + i, <<g, g>>>>)
    /\ w16 = (LET i == R(1) g == SubSeq(Append(<<1, 2>>, 3), i, i + 1) IN <<i, i, g, g>>)
    /\ w17 = (LET i == R(1) g == SubSeq(<<4, 5, 6>>, 1, 3) \o <<i>> IN <<i, i, g, g>>)
    /\ w18 = (LET k == R(1) g == [[j \in 0..3 |-> 0] EXCEPT ![k] = 5] IN <<k, k, g, g>>)
    /\ w19 = (LET x == R(1) g == {<<1, 2>>, <<x, 3>>} \cup {<<x>>} IN <<x, x, g, g>>)
    /\ w20 = (LET x == R(1) S == {3, 4} \ {5} g == {<<y, x>> : y \in S} \cup {<<x>>} IN <<x, x, g, g>>)
    /\ w21 = (LET x == R(1) g == [y \in {3, 4} |-> {x, y} \subseteq Nat] IN <<x, x, g, g>>)
    /\ w22 = (LET v == R(1) g == <<v, v + 1>> \in Seq(1..v) IN <<v, v, g, g>>)
    /\ w23 = (LET f == R(1) g == [[j \in 0..3 |-> 0] EXCEPT ![1] = f] IN <<f, f, g, g>>)
    /\ w24 = (LET m == R(1) g == [i \in 1..3 |-> i + m] \o <<m>> IN <<m, m, g, g>>)
    /\ w25 = (LET t == R(1) g == <<t>> \in {<<1, 2>>, <<2>>} IN <<t, t, g, g>>)
    /\ w26 = (LET s == R(1) g == UNION {1..s, {s}} IN <<s, s, g, g>>)
    /\ w27 = (LET a == R(1) g == (1..a) \X (1..a) IN <<a, a, g, g>>)
    /\ w28 = (U1(3, <<1, 2, 3>>))
    /\ w29 = (U1(3, Append(<<1, 2>>, 3)))
    /\ w30 = (U2(3))
    /\ w31 = (Put(2, <<1, 4, 5>>))
    /\ w32 = (Put(2, Append(<<1, 4>>, 5)))
    /\ w33 = (Swap(<<1, 4, 5>>))
    /\ w34 = (Swap(Append(<<1, 4>>, 5)))
    /\ w35 = (Swap2(<<1, 4, 5>>))
    /\ w36 = (Best({3, 1, 4}))
    /\ w37 = (Sel(<<1, 2, 3>>, 2))
    /\ w38 = (Q1(3))
    /\ w39 = (Q2(3))
    /\ w40 = (<<Mk(2), Mk(3)>>)
    /\ w41 = ({Mk(2), Mk(2)})
    /\ w42 = (Mk(2).n + Mk(3).n)
    /\ w43 = (F1(3))
    /\ w44 = (F2(3))
    /\ w45 = (Ap(LAMBDA x : <<D2 \cup {<<x>>}, x>>, 3))
    /\ w46 = (Ap(LAMBDA x : LET h == <<R(x), D2 \cup {<<x>>}>> IN <<h, h>>, 3))
    /\ w47 = (Ap(LAMBDA x : LET h == <<R(x), L2({x, 9}) \cup {<<x>>}>> IN <<h, h>>, 3))
    /\ w48 = (Ap(LAMBDA x : LET h == <<R(x), L2({1, 9}) \cup {<<x>>}>> IN <<h, h>>, 3))
    /\ w49 = ({LET h == <<R(x), D2 \cup {<<x>>}>> IN <<h, h>> : x \in 1..2})
    /\ w50 = ({LET x == y + 1 h == <<R(x), D2 \cup {<<x>>}>> IN <<h, h>> : y \in 1..2})
    /\ w51 = (F3(3, {1}))
    /\ w52 = ({F3(x_2, {1}) : x_2 \in {1, 2}})
    /\ w53 = (F9(D2, 3))
    /\ w54 = (Ap(LAMBDA t : F9(D2, t), 3))
    /\ w55 = (F4(1, <<5, 6>>))
    /\ w56 = (F4(1, Append(<<5>>, 6)))
    /\ w57 = (F4("a", [a |-> 1, b |-> 2]))
    /\ w58 = (F5(1, [j \in 1..3 |-> j]))
    /\ w59 = (F5(2, Append(<<5>>, 6)))
    /\ w60 = (F6(1, Append(<<5>>, 6)))
    /\ w61 = (F7(<<1, 2>>, <<3>>))
    /\ w62 = (F7(Append(<<1>>, 2), <<3, 4>>))
    /\ w63 = (F8(1, 1 :> 2, 2 :> 3))
    /\ w64 = (F8("a", [a |-> 2], [b |-> 3]))
    /\ w65 = (F8(1, [x \in 1..1 |-> x], [x \in 1..2 |-> x + 5]))
    /\ w66 = (H1(5))
    /\ w67 = (H2(25))
    /\ w68 = (H3(25))
    /\ w69 = (H4(25))
    /\ w70 = (H5(1..25))
    /\ w71 = (H6(1..25))
    /\ w72 = (Ap(LAMBDA k : LET h == <<R(k), [j \in {"a", "b"} |-> <<1, 2>>], [[j \in {"a", "b"} |-> <<1, 2>>] EXCEPT !["a"] = <<k>>]>> IN <<h, h>>, 3))
    /\ w73 = (Ap(LAMBDA i : LET h == <<R(i), [Append(<<1>>, 2) EXCEPT ![i] = 7]>> IN <<h, h>>, 1))
    /\ w74 = (Ap(LAMBDA i : LET h == <<R(i), [Append(<<1>>, 2) EXCEPT ![2] = 7], i>> IN <<h, h>>, 1))
    /\ w75 = (Ap(LAMBDA k : LET h == <<R(k), [[j \in 1..2 |-> j] EXCEPT ![2] = 7], k>> IN <<h, h>>, 1))
    /\ w76 = (Ap(LAMBDA k : LET h == <<R(k), [j \in 1..2 |-> j] @@ [j \in 1..3 |-> j + 3], k>> IN <<h, h>>, 1))
    /\ w77 = (Ap(LAMBDA i : LET h == <<R(i), SubSeq(<<1, 2, 3>>, 2, 3), i>> IN <<h, h>>, 1))
    /\ w78 = (Ap(LAMBDA s : LET h == <<R(s), UNION {{1}, {2}}, s>> IN <<h, h>>, 1))
    /\ w79 = (Ap(LAMBDA x : LET h == <<R(x), UNION SUBSET {1, 2}, x>> IN <<h, h>>, 1))
    /\ w80 = (Ap(LAMBDA a : LET h == <<R(a), {1, 2} \X {3}, a>> IN <<h, h>>, 1))
    /\ w81 = (Ap(LAMBDA x : LET h == <<R(x), SelectSeq(<<1, 2>>, LAMBDA y : y > 1), x>> IN <<h, h>>, 1))
    /\ w82 = (Ap(LAMBDA x : LET h == <<R(x), \E v \in {f \in [1..2 -> 1..2] : f[1] = 1} : v \in Seq(Nat), x>> IN <<h, h>>, 1))
    /\ w83 = (Ap(LAMBDA v : LET h == <<R(v), {[a |-> 1]} \subseteq [a : Nat], v>> IN <<h, h>>, 1))
    /\ w84 = (Ap(LAMBDA x : LET h == <<R(x), {1, 2} \subseteq Nat, x>> IN <<h, h>>, 1))
    /\ w85 = (Ap(LAMBDA x : LET h == <<R(x), {1, 2} \cap Nat, x>> IN <<h, h>>, 1))
    /\ w86 = (A1(4))
    /\ w87 = (A1(28))
    /\ w88 = (A2(4))
    /\ w89 = (A2(28))
    /\ w90 = (A3(4))
    /\ w91 = (A3(28))
    /\ w92 = (A4(4))
    /\ w93 = (A4(28))
    /\ w94 = (A5(4))
    /\ w95 = (A5(28))
    /\ w96 = (A6(4))
    /\ w97 = (A6(28))
    /\ w98 = (A7(4))
    /\ w99 = (A7(28))
    /\ w100 = (A8(4))
    /\ w101 = (A8(28))
    /\ w102 = (A9(4))
    /\ w103 = (A9(28))
    /\ w104 = (B1(4))
    /\ w105 = (B1(28))
    /\ w106 = (B2(4))
    /\ w107 = (B2(28))
    /\ w108 = (B3(4))
    /\ w109 = (B3(28))
    /\ w110 = (B4(4))
    /\ w111 = (B4(28))
    /\ w112 = (B5(4))
    /\ w113 = (B5(28))
    /\ w114 = (B6(4))
    /\ w115 = (B6(28))
    /\ w116 = (B8(4))
    /\ w117 = (B8(28))
    /\ w118 = (C1(4))
    /\ w119 = (C1(28))
    /\ w120 = (C2(4))
    /\ w121 = (C2(28))
    /\ w122 = (B7(28, {1}))
    /\ w123 = ([[r \in 1..2 |-> 5] EXCEPT ![2] = 6, ![1] = 7])
    /\ w124 = (Append(<<5, 5>>, 8))
    /\ w125 = ([x \in {"p", "q"} |-> "w" \in {"q", x}])
    /\ w126 = ([x \in {"p", "q"} |-> "w" \in {x}])
    /\ w127 = ([x \in {"p", "q"} |-> "w" \notin {"r", x}])
    /\ w128 = ([x \in {"p", "q"} |-> {"w"} \subseteq {"r", x}])
    /\ w129 = ([x \in {"p", "q"} |-> x \in {"w", IF x = "p" THEN "r" ELSE "s"}])
    /\ w130 = ([x \in {"p", "q"} |-> <<x, 1>> \in {<<"w", 1>>, <<"q", 1>>}])
    /\ w131 = ([x \in {"p", "q"} |-> <<"w", 1>> \in {<<"w", 2>>, <<x, 1>>}])
    /\ w132 = ([x \in {"p", "q"} |-> [a |-> "w"] \in {[a |-> "w"], [a |-> x]}])
    /\ w133 = ([x \in {"p", "q"} |-> [a |-> "w"] \in {[a |-> x], [a |-> x]}])
    /\ w134 = ([x \in {"p", "q"} |-> [a |-> "w"] = [a |-> x]])
    /\ w135 = ([x \in {"p", "q"} |-> <<"w">> = <<x>>])
    /\ w136 = ([x \in {"p", "q"} |-> {"w"} = {x}])
    /\ w137 = ([x \in {"p", "q"} |-> {{"w"}} = {{x}}])
    /\ w138 = ([x \in {"p", "q"} |-> [i \in 1..2 |-> "w"] = [i \in 1..2 |-> x]])
    /\ w139 = ([x \in {"p", "q"} |-> [i \in 1..2 |-> "w"] = <<x, x>>])
    /\ w140 = ([x \in {"p", "q"} |-> <<"w">> \in {<<x>>}])
    /\ w141 = ([x \in {"p", "q"} |-> <<"w">> \in {<<x>>, <<"p">>}])
    /\ w142 = ([x \in {"p", "q"} |-> <<"w">> \in {<<x>>, <<"p">>, <<"w">>}])
    /\ w143 = ([x \in {"p", "q"} |-> {"w"} \in {{x}, {"p"}}])
    /\ w144 = ([x \in {"p", "q"} |-> {"w"} \cap {x}])
    /\ w145 = ([x \in {"p", "q"} |-> {"w", x} \ {x}])
    /\ w146 = ([x \in {"p", "q"} |-> {x} \ {"w"}])
    /\ w147 = ([x \in {"p", "q"} |-> {y \in {"w"} : y = x}])
    /\ w148 = ([x \in {"p", "q"} |-> CASE x = "w" -> 1 [] OTHER -> 2])
    /\ w149 = ([x \in {"p", "q"} |-> CASE x \in {"w", "z"} -> 1 [] x \in {"p", "z"} -> 3 [] OTHER -> 2])
    /\ w150 = ([x \in {"p", "q"} |-> [[a \in {"w"} |-> 1] EXCEPT ![x] = 3]])
    /\ w151 = ([x \in {"p", "q"} |-> [a \in {"w", "p"} |-> 1] = [a \in {x} |-> 1]])
    /\ w152 = ([x \in {"p", "q"} |-> ("w" :> 1 @@ x :> 2)["w"]])
    /\ w153 = ([x \in {"p", "q"} |-> ("p" :> 1 @@ x :> 2)["p"]])
    /\ w154 = ([x \in {"p", "q"} |-> \E y \in {"w", "z"} : y = x])
    /\ w155 = ([x \in {"p", "q"} |-> \E y \in {"w", x} : y = "p"])
    /\ w156 = ([x \in {"p", "q"} |-> x \in {"w"} \cup {"z"}])
    /\ w157 = ([x \in {"p", "q"} |-> x \in {"w"} \ {"z"}])
    /\ w158 = ([x \in {"p", "q"} |-> x \in UNION {{"w"}, {"z"}}])
    /\ w159 = ([x \in {"p", "q"} |-> Len(SelectSeq(<<"w", "z">>, LAMBDA y : y = x))])
    /\ w160 = ([x \in {"p", "q"} |-> <<x, "w">>[1] = "w"])
    /\ w161 = ([x \in {"p", "q"} |-> [i \in 1..2 |-> IF i = 1 THEN x ELSE "w"][2] = "p"])
    /\ w162 = ([x \in {"p", "q"} |-> {<<"w", 1>>, <<x, 2>>} \cap {<<"z", 1>>}])
    /\ w163 = ([x \in {"p", "q"} |-> {<<"w", 1>>} \subseteq {<<"z", 1>>, <<x, 1>>}])
    /\ w164 = ([x \in {"p", "q"} |-> {<<"w", 1>>} = {<<x, 1>>}])
    /\ w165 = ([x \in {TRUE} |-> x \in {FALSE, x}])
    /\ w166 = (1 \in {2, 3})
    /\ w167 = ({1} \in {{2}, {3}})
    /\ w168 = (<<1, "a">> \in {<<2, "b">>})
    /\ w169 = (<<1, "a">> = <<2, "b">>)
    /\ w170 = (fm \in [1..30 -> 1..3])
    /\ w171 = (fe \in [1..30 -> 1..3])
    /\ w172 = (TypeOK(fm))
    /\ w173 = (TypeOK(<<1, 2>>))
    /\ w174 = (TypeOK(<<>>))
    /\ w175 = (W1(2))
    /\ w176 = (\E n \in 1..3 : [i \in 1..n |-> 1] \in [1..30 -> 1..3])
    /\ w177 = (\E n \in 1..30 : [i \in 1..n |-> 1] \in [1..30 -> 1..3])
    /\ w178 = ([i \in 1..3 |-> <<1, 2>>] \in [1..3 -> (1..50) \X (1..50)])
    /\ w179 = ([i \in 1..30 |-> <<1, 2>>] \in [1..30 -> (1..3) \X (1..3)])
    /\ w180 = ([i \in 1..30 |-> <<1, 2>>] \in [1..30 -> {<<1, 2>>}])
    /\ w181 = ([i \in 1..30 |-> <<1, 2>>] \in [1..30 -> {<<1, 2>>, <<2>>}])
    /\ w182 = ([i \in 1..30 |-> {<<1, 2>>}] \in [1..30 -> SUBSET {<<1, 2>>, <<2>>}])
    /\ w183 = ([i \in 1..30 |-> [a |-> 1]] \in [1..30 -> {[a |-> 1], [a |-> 2]}])
    /\ w184 = ([i \in 1..30 |-> [a |-> 1]] \in [1..30 -> {[x \in {"a"} |-> 1]}])
    /\ w185 = ([i \in 1..30 |-> [x \in {"a", "b"} |-> 1]] \in [1..30 -> {[a |-> 1, b |-> 2]}])
    /\ w186 = ([i \in 1..30 |-> [x \in {"a", "b"} |-> 1]] \in [1..30 -> [a : {1}, b : {2}]])
    /\ w187 = ({[x \in 1..2 |-> 1]} \in SUBSET {<<i, j>> : i \in 1..10, j \in 1..10})
    /\ w188 = ({<<1, 2>>} \in SUBSET {[x \in 1..2 |-> i] : i \in 1..30})
    /\ w189 = ({<<1>>} \in SUBSET {<<i>> : i \in 1..30})
    /\ w190 = ({<<1, 1>>, <<1>>} \in SUBSET {<<i, i>> : i \in 1..30})
    /\ w191 = ({[x \in 1..2 |-> 1]} \in SUBSET ({<<1, 1>>} \cup {<<i>> : i \in 1..30}))
    /\ w192 = ({} \in SUBSET {<<i, i>> : i \in 1..30})
    /\ w193 = ({{}} \in SUBSET {{i, i} : i \in 1..30})
    /\ w194 = (<<{}>> \in Seq(SUBSET (1..30)))
    /\ w195 = (<<{}, {<<>>}>> \in Seq(SUBSET Seq(1..30)))
    /\ w196 = ([x \in {} |-> 1] \in [{} -> 1..3])
    /\ w197 = ([x \in {} |-> 1] \in [1..30 -> 1..3])
    /\ w198 = (<<>> \in [1..30 -> 1..3])
    /\ w199 = (<<>> \in [{"a"} -> 1..3])
    /\ w200 = (<<>> \in [a : 1..3])
    /\ w201 = (<<>> \in [a : Nat])
    /\ w202 = (<<>> \in (1..3) \X (1..3))
    /\ w203 = (<<>> \in Nat \X (1..3))
    /\ w204 = ({<<>>} \subseteq [1..30 -> 1..3])
    /\ w205 = (ff \in [{"a", "b", "c"} -> 1..3])
    /\ w206 = (ff \in [{"a", "b"} \cup {"c"} -> 1..3])
    /\ w207 = (ff \in [{"a", "b"} \ {"c"} -> 1..3])
    /\ w208 = (ff \in [{x \in {"a", "b", "c"} : x # "c"} -> 1..3])
    /\ w209 = (ff \in [{x \in {"a", "b", "c"} : x # "c"} -> Nat])
    /\ w210 = ([x \in {y \in 1..40 : y > 1} |-> 1] \in [2..40 -> 1..3])
    /\ w211 = ([x \in {y \in 1..40 : y > 1} |-> 1] \in [1..40 -> 1..3])
    /\ w212 = ([x \in {y \in 1..40 : y > 0} |-> 1] \in [1..40 -> 1..3])
    /\ w213 = ([x \in {<<1, 2>>, <<2, 1>>} |-> 1] \in [(1..2) \X (1..2) -> 1..3])
    /\ w214 = ([x \in (1..2) \X (1..10) |-> 1] \in [(1..2) \X (1..10) -> 1..3])
    /\ w215 = ([x \in (1..2) \X (1..10), y \in {"a"} |-> 1] \in [((1..2) \X (1..10)) \X {"a"} -> 1..3])
    /\ w216 = ([x \in {{1}, {2}} |-> 1] \in [{{1}, {2}} -> 1..3])
    /\ w217 = ([x \in SUBSET {1, 2, 3, 4, 5} |-> 1] \in [SUBSET (1..5) -> 1..3])
    /\ w218 = ([a |-> [i \in 1..29 |-> 1]] \in [a : [1..30 -> 1..3]])
    /\ w219 = ([a |-> [i \in 1..29 |-> 1]] \in [a : [1..29 -> 1..3]])
    /\ w220 = ({[a |-> fe]} \subseteq [a : [1..30 -> 1..3]])
    /\ w221 = (\A S \in SUBSET {1, 2} : S \in SUBSET (1..40) /\ S \in (SUBSET (1..40)) \ {{41}})
    /\ w222 = ([S \in SUBSET {1, 2} |-> S \in {T \in SUBSET (1..40) : T # {} /\ T \in SUBSET (1..1)}])
    /\ w223 = ([[q |-> 1, w |-> [t \in 1..1 |-> "q"]] EXCEPT !["w"] = [s \in 1..2 |-> "w"]])
    /\ w224 = ([[q |-> 1, w |-> [t \in 1..1 |-> "q"]] EXCEPT !["w"] = [s \in 1..2 |-> "w"]] = [q |-> 2, w |-> [g \in 1..2 |-> "p"]])
    /\ w225 = ([[q |-> 1, w |-> [t \in 1..2 |-> "q"]] EXCEPT !["w"] = [s \in 1..2 |-> "w"]] = [q |-> 2, w |-> [g \in 1..2 |-> "p"]])
    /\ w226 = ([[q |-> 1, w |-> [t \in 1..1 |-> "q"]] EXCEPT !["w"] = <<"w">>])
    /\ w227 = ([[q |-> 1, w |-> [t \in 1..1 |-> 1]] EXCEPT !["w"] = <<2, 3>>])
    /\ w228 = ([[w |-> [t \in 1..1 |-> 1]] EXCEPT !.w = [t \in 1..2 |-> 1]])
    /\ w229 = ([[w |-> [t \in 1..1 |-> 1]] EXCEPT !.w = [t \in 1..2 |-> 1]].w[2])
    /\ w230 = ([[w |-> <<1>>] EXCEPT !.w = [t \in 1..2 |-> 1]])
    /\ w231 = ([[w |-> <<1>>] EXCEPT !.w = <<1, 2>>] = [w |-> [t \in 1..2 |-> 1]])
    /\ w232 = ({[w |-> [t \in 1..1 |-> 1]], [w |-> [t \in 1..2 |-> 1]]})
    /\ w233 = ({[w |-> [t \in 1..1 |-> 1]]} \cup {[w |-> [t \in 1..2 |-> 1]]})
    /\ w234 = (<<[w |-> [t \in 1..1 |-> 1]], [w |-> [t \in 1..2 |-> 1]]>>)
    /\ w235 = (<<[w |-> [t \in 1..1 |-> 1]], [w |-> [t \in 1..2 |-> 1]], [w |-> <<1>>], [w |-> <<>>]>>)
    /\ w236 = ([w |-> [t \in 1..1 |-> 1]] = [w |-> [t \in 1..2 |-> 1]])
    /\ w237 = ([[q |-> 1, w |-> [t \in 1..1 |-> 0]] EXCEPT !["w"] = [s \in 1..2 |-> 0]] = [q |-> 2, w |-> [g \in 1..2 |-> 0]])
    /\ w238 = ([[q |-> 1, w |-> [t \in 1..1 |-> 0]] EXCEPT !["w"] = [s \in 1..2 |-> 0], !.q = 3] = [q |-> 2, w |-> [g \in 1..2 |-> 0]])
    /\ w239 = ([[q |-> 1, w |-> [t \in 1..1 |-> 0]] EXCEPT !["w"] = [s \in 1..2 |-> 0], !.q = 3, !.w = <<0>>])
    /\ w240 = ([[q |-> <<1, 2>>, w |-> [t \in 1..1 |-> 0]] EXCEPT !["w"] = [s \in 1..2 |-> 0], !.q = 3, !.w = <<0>>])
    /\ w241 = (<<([[q |-> <<"q", 0, "w">>, w |-> [t \in 1..1 |-> "q"]] EXCEPT !["q"][1] = ("w"), !["w"] = ([s \in 1..2 |-> "w"]), !["q"][3] = ("w")] = [q |-> <<"p", 3, "p">>, w |-> [g \in 1..2 |-> "p"]])>>)
    /\ w242 = (<<([[q |-> <<"q", 0>>, w |-> [t \in 1..1 |-> "q"]] EXCEPT !["q"][1] = ("w"), !["w"] = ([s \in 1..2 |-> "w"])] = [q |-> <<"p", 3>>, w |-> [g \in 1..2 |-> "p"]])>>)
    /\ w243 = ([[q |-> <<1, "a">>, w |-> [t \in 1..1 |-> 0]] EXCEPT !["w"] = [s \in 1..2 |-> 0]])
    /\ w244 = ([[q |-> <<1, "a">>, w |-> [t \in 1..1 |-> 0]] EXCEPT !.q = <<2, "b">>, !["w"] = [s \in 1..2 |-> 0]])
    /\ w245 = ([[q |-> <<1, "a">>, w |-> [t \in 1..1 |-> 0]] EXCEPT !.q[1] = 5, !["w"] = [s \in 1..2 |-> 0]])
    /\ w246 = (LET a0 == R(1) a1 == (a0 + a0) % 97 a2 == (a1 + a1) % 97 a3 == (a2 + a2) % 97 a4 == (a3 + a3) % 97 a5 == (a4 + a4) % 97 a6 == (a5 + a5) % 97 a7 == (a6 + a6) % 97 a8 == (a7 + a7) % 97 a9 == (a8 + a8) % 97 a10 == (a9 + a9) % 97 a11 == (a10 + a10) % 97 a12 == (a11 + a11) % 97 a13 == (a12 + a12) % 97 a14 == (a13 + a13) % 97 a15 == (a14 + a14) % 97 a16 == (a15 + a15) % 97 a17 == (a16 + a16) % 97 a18 == (a17 + a17) % 97 a19 == (a18 + a18) % 97 IN a19)
    /\ w247 = (LET a0 == R(1) a1 == a0 + 1 a2 == a1 + 1 a3 == a2 + 1 a4 == a3 + 1 a5 == a4 + 1 a6 == a5 + 1 a7 == a6 + 1 a8 == a7 + 1 a9 == a8 + 1 a10 == a9 + 1 a11 == a10 + 1 a12 == a11 + 1 a13 == a12 + 1 a14 == a13 + 1 a15 == a14 + 1 a16 == a15 + 1 a17 == a16 + 1 a18 == a17 + 1 a19 == a18 + 1 IN a19)
    /\ w248 = (LET a0 == R(1) a1 == (a0 + a0 + a0) % 97 a2 == (a1 + a0 + a0) % 97 a3 == (a2 + a1 + a0) % 97 a4 == (a3 + a2 + a1) % 97 a5 == (a4 + a3 + a2) % 97 a6 == (a5 + a4 + a3) % 97 a7 == (a6 + a5 + a4) % 97 a8 == (a7 + a6 + a5) % 97 a9 == (a8 + a7 + a6) % 97 a10 == (a9 + a8 + a7) % 97 a11 == (a10 + a9 + a8) % 97 a12 == (a11 + a10 + a9) % 97 a13 == (a12 + a11 + a10) % 97 a14 == (a13 + a12 + a11) % 97 a15 == (a14 + a13 + a12) % 97 a16 == (a15 + a14 + a13) % 97 a17 == (a16 + a15 + a14) % 97 a18 == (a17 + a16 + a15) % 97 a19 == (a18 + a17 + a16) % 97 IN a19)
    /\ w249 = (LET a0 == R(1) a1 == IF a0 > 50 THEN a0 - 50 ELSE a0 + 1 a2 == IF a1 > 50 THEN a1 - 50 ELSE a1 + 2 a3 == IF a2 > 50 THEN a2 - 50 ELSE a2 + 3 a4 == IF a3 > 50 THEN a3 - 50 ELSE a3 + 4 a5 == IF a4 > 50 THEN a4 - 50 ELSE a4 + 5 a6 == IF a5 > 50 THEN a5 - 50 ELSE a5 + 6 a7 == IF a6 > 50 THEN a6 - 50 ELSE a6 + 7 a8 == IF a7 > 50 THEN a7 - 50 ELSE a7 + 8 a9 == IF a8 > 50 THEN a8 - 50 ELSE a8 + 9 a10 == IF a9 > 50 THEN a9 - 50 ELSE a9 + 10 a11 == IF a10 > 50 THEN a10 - 50 ELSE a10 + 11 a12 == IF a11 > 50 THEN a11 - 50 ELSE a11 + 12 a13 == IF a12 > 50 THEN a12 - 50 ELSE a12 + 13 a14 == IF a13 > 50 THEN a13 - 50 ELSE a13 + 14 a15 == IF a14 > 50 THEN a14 - 50 ELSE a14 + 15 a16 == IF a15 > 50 THEN a15 - 50 ELSE a15 + 16 a17 == IF a16 > 50 THEN a16 - 50 ELSE a16 + 17 a18 == IF a17 > 50 THEN a17 - 50 ELSE a17 + 18 a19 == IF a18 > 50 THEN a18 - 50 ELSE a18 + 19 IN a19)
    /\ w250 = (LET a0 == R(1) IN <<a0 + 0, a0 + 1, a0 + 2, a0 + 3, a0 + 4, a0 + 5, a0 + 6, a0 + 7, a0 + 8, a0 + 9, a0 + 10, a0 + 11, a0 + 12, a0 + 13, a0 + 14, a0 + 15, a0 + 16, a0 + 17, a0 + 18, a0 + 19>>)
    /\ w251 = (R(0) > 0 /\ R(1) > 0 /\ R(2) > 0 /\ R(3) > 0 /\ R(4) > 0 /\ R(0) > 0 /\ R(1) > 0 /\ R(2) > 0 /\ R(3) > 0 /\ R(4) > 0 /\ R(0) > 0 /\ R(1) > 0 /\ R(2) > 0 /\ R(3) > 0 /\ R(4) > 0 /\ R(0) > 0 /\ R(1) > 0 /\ R(2) > 0 /\ R(3) > 0 /\ R(4) > 0)
    /\ w252 = (LET b0 == R(0) + 0 b1 == R(1) + 1 b2 == R(2) + 2 b3 == R(3) + 3 b4 == R(4) + 4 b5 == R(5) + 5 b6 == R(6) + 6 b7 == R(0) + 7 b8 == R(1) + 8 b9 == R(2) + 9 b10 == R(3) + 10 b11 == R(4) + 11 b12 == R(5) + 12 b13 == R(6) + 13 b14 == R(0) + 14 b15 == R(1) + 15 b16 == R(2) + 16 b17 == R(3) + 17 b18 == R(4) + 18 b19 == R(5) + 19 IN b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3 + b4 * b4 + b5 * b5 + b6 * b6 + b7 * b7 + b8 * b8 + b9 * b9 + b10 * b10 + b11 * b11 + b12 * b12 + b13 * b13 + b14 * b14 + b15 * b15 + b16 * b16 + b17 * b17 + b18 * b18 + b19 * b19)
Next == UNCHANGED <<w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14,
    w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28,
    w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40, w41, w42,
    w43, w44, w45, w46, w47, w48, w49, w50, w51, w52, w53, w54, w55, w56,
    w57, w58, w59, w60, w61, w62, w63, w64, w65, w66, w67, w68, w69, w70,
    w71, w72, w73, w74, w75, w76, w77, w78, w79, w80, w81, w82, w83, w84,
    w85, w86, w87, w88, w89, w90, w91, w92, w93, w94, w95, w96, w97, w98,
    w99, w100, w101, w102, w103, w104, w105, w106, w107, w108, w109, w110, w111, w112,
    w113, w114, w115, w116, w117, w118, w119, w120, w121, w122, w123, w124, w125, w126,
    w127, w128, w129, w130, w131, w132, w133, w134, w135, w136, w137, w138, w139, w140,
    w141, w142, w143, w144, w145, w146, w147, w148, w149, w150, w151, w152, w153, w154,
    w155, w156, w157, w158, w159, w160, w161, w162, w163, w164, w165, w166, w167, w168,
    w169, w170, w171, w172, w173, w174, w175, w176, w177, w178, w179, w180, w181, w182,
    w183, w184, w185, w186, w187, w188, w189, w190, w191, w192, w193, w194, w195, w196,
    w197, w198, w199, w200, w201, w202, w203, w204, w205, w206, w207, w208, w209, w210,
    w211, w212, w213, w214, w215, w216, w217, w218, w219, w220, w221, w222, w223, w224,
    w225, w226, w227, w228, w229, w230, w231, w232, w233, w234, w235, w236, w237, w238,
    w239, w240, w241, w242, w243, w244, w245, w246, w247, w248, w249, w250, w251, w252>>
====

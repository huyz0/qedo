---- MODULE M ----
\* How terms are written in Qedo: values that change their form, sets without end, and names.
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS N, Proc, a, b, None

big == N > 2
q == IF big THEN <<4, 5, 6>> ELSE <<>>
\* A list, a tuple and two maps that are the same.
pair == <<7, 8>>
Zero == [i \in {0, 1} |-> i + 5]
Msg == [type : {"req"}, from : Proc, n : Nat]
RECURSIVE Fold(_, _, _)
Fold(F(_, _), start, S) ==
    IF S = {} THEN start ELSE LET x == CHOOSE y \in S : TRUE IN F(x, Fold(F, start, S \ {x}))
Small(S) == {x \in S : x < 3}
In(e, S) == e \in S
Both(S, T) == S \cap T
Naturals2 == Nat \ {2}
Record(n) == [n |-> n, def |-> n + 1]
f[x \in 1..3, y \in {a, b}] == <<y, x>>
Up[n \in Nat] == IF n = 0 THEN <<>> ELSE Append(Up[n - 1], n)
Two[p \in (1..2) \X {a, b}] == p[2]
Id(e) == e
var == 3

VARIABLES x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20,
    x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38,
    x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56,
    x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74,
    x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92,
    x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108,
    x109, x110, x111, x112, x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123,
    x124, x125, x126, x127, x128, x129, x130, x131, x132, x133, x134, x135, x136, x137, x138,
    x139, x140, x141, x142, x143, x144, x145, x146, x147, x148, x149, x150, x151, x152, x153,
    x154, x155, x156, x157, x158, x159, x160, x161, x162, x163, x164, x165, x166, x167, x168,
    x169, x170, x171, x172, x173, x174, x175, x176, x177, x178, x179, x180, x181, x182, x183,
    x184, x185, x186, x187, x188, x189, x190, x191, x192, x193, x194, x195, x196, x197, x198,
    x199, x200, x201, x202, x203, x204, x205, x206, x207, x208, x209, x210, x211, x212, x213,
    x214, x215, x216, x217, x218, x219, x220, x221, x222, x223, x224, x225, x226, x227, x228,
    x229, x230, x231, x232, x233, x234, x235, x236, x237, x238, x239, x240, x241, x242

Init ==
    /\ x1 = (-7 \div 2)
    /\ x2 = (7 \div (0 - 2))
    /\ x3 = ((0 - 7) \div (0 - 2))
    /\ x4 = (N \div 2)
    /\ x5 = (-7 % 3)
    /\ x6 = (2 ^ 5)
    /\ x7 = (N ^ 0)
    /\ x8 = (-N)
    /\ x9 = (- (N - 5))
    /\ x10 = (1..N - 1)
    /\ x11 = (((1..N) \ {2}) \ {3})
    /\ x12 = ({1, 2} \cup ({3} \cap {3}))
    /\ x13 = ((N - 1) - 1)
    /\ x14 = (N - (1 - 1))
    /\ x15 = (2 * (N + 1))
    /\ x16 = ((N * 2) % 4)
    /\ x17 = (-1..1)
    /\ x18 = 5..1
    /\ x19 = (big => N = 2)
    /\ x20 = ((big => FALSE) => TRUE)
    /\ x21 = (~(N = 3))
    /\ x22 = (~(N # 3))
    /\ x23 = (~(N \in {3}))
    /\ x24 = (~(N \notin {3}))
    /\ x25 = (~(big /\ N = 2))
    /\ x26 = ((big <=> TRUE) <=> FALSE)
    /\ x27 = (big /\ (N = 2 \/ N = 3) /\ TRUE)
    /\ x28 = ("a" = "b")
    /\ x29 = ("a" # "b")
    /\ x30 = (a = b)
    /\ x31 = (a = "a")
    /\ x32 = (<<a, 1>> = <<b, 1>>)
    /\ x33 = (<<a, 1>> \in {<<b, 1>>, <<a, N>>})
    /\ x34 = ([x |-> a] = [x |-> b])
    /\ x35 = (a \in {b})
    /\ x36 = (a \in {})
    /\ x37 = (a \in {b, IF big THEN a ELSE b})
    /\ x38 = (a \notin Proc)
    /\ x39 = ({a} \subseteq Proc)
    /\ x40 = ({} \subseteq Proc)
    /\ x41 = (1 \in Nat)
    /\ x42 = (-1 \in Nat)
    /\ x43 = (N - 4 \in Nat)
    /\ x44 = (-1 \in Int)
    /\ x45 = (2 \in Naturals2)
    /\ x46 = ({1, 2} \subseteq Naturals2)
    /\ x47 = ({1, 3} \subseteq Naturals2)
    /\ x48 = ({1, 2} \subseteq Nat \cup {-1})
    /\ x49 = ({1, -1} \subseteq Nat \cup {-1})
    /\ x50 = ({1, -2} \in SUBSET (Nat \cup {-1} \cup {-3}))
    /\ x51 = (3 \in Nat \cap Int \cap 1..5)
    /\ x52 = ({-1, 0, 1} \cap Nat)
    /\ x53 = (Nat \cap {-1, 0, 1})
    /\ x54 = ({-1, 0, 1} \ Nat)
    /\ x55 = ({-1, 0, 1} \cap Int)
    /\ x56 = Both({-3, 3}, Nat)
    /\ x57 = Both(Nat, {-3, 3})
    /\ x58 = ({} \cap Nat)
    /\ x59 = ("a" \in STRING)
    /\ x60 = ({"a", "x y"} \subseteq STRING \ {"a"})
    /\ x61 = (q \in Seq(Nat))
    /\ x62 = (q \in Seq({4, 5}))
    /\ x63 = (<<>> \in Seq({}))
    /\ x64 = (<<1, 2>> \in Seq(1..2))
    /\ x65 = (<<1, "a">> \in Seq({1, 2, 3}) \cup {<<1, "a">>})
    /\ x66 = (<<1, "a">> \in Nat \X STRING)
    /\ x67 = (<<1, 2, 3>> \in Nat \X Nat \X {4})
    /\ x68 = (<<N, a>> \in (1..N) \X Proc)
    /\ x69 = ([i \in 1..N |-> i] \in Seq(Nat))
    /\ x70 = ([i \in 1..N |-> i] \in [1..3 -> Nat])
    /\ x71 = ([i \in 1..N |-> i] \in [1..4 -> Nat])
    /\ x72 = (Zero \in [0..1 -> 5..6])
    /\ x73 = (Zero \in [{0} -> Nat])
    /\ x74 = ({Zero} \subseteq [0..1 -> Nat])
    /\ x75 = ([p \in Proc |-> {N}] \in [Proc -> SUBSET Nat])
    /\ x76 = ([type |-> "req", from |-> a, n |-> N] \in Msg)
    /\ x77 = ([type |-> "ans", from |-> a, n |-> N] \in Msg)
    /\ x78 = ([from |-> a, n |-> N] \in Msg)
    /\ x79 = ({[type |-> "req", from |-> a, n |-> N]} \subseteq Msg)
    /\ x80 = ({[type |-> "req", from |-> a, n |-> -1]} \in SUBSET Msg)
    /\ x81 = [v : {1}, w : {}]
    /\ x82 = [v : {1, 2}, w : {a}]
    /\ x83 = (3 \in {n \in Nat : n > 2})
    /\ x84 = ({x \in 1..4 : x \in {n \in Nat : n > 2}})
    /\ x85 = (<<1, 2>> \in {<<x, y>> \in Nat \X Nat : x < y})
    /\ x86 = (1 \in (IF big THEN Nat ELSE Int))
    /\ x87 = (1 \in (LET S == Nat \ {1} IN S))
    /\ x88 = In(1, Nat)
    /\ x89 = In(-1, Nat)
    /\ x90 = (Small({1, 5}) \cup Small({2}))
    /\ x91 = (2 \in Small(Nat))
    /\ x92 = (Len(Append(q, 7)))
    /\ x93 = Append(q, "z")
    /\ x94 = Append(<<>>, a)
    /\ x95 = Append(pair, 9)
    /\ x96 = Append(<<1>>, 2)
    /\ x97 = (pair \o q)
    /\ x98 = (<<>> \o q)
    /\ x99 = Tail(pair)
    /\ x100 = Tail(q)
    /\ x101 = Head(pair)
    /\ x102 = Head(<<a, 1>>)
    /\ x103 = Tail(<<a, 1>>)
    /\ x104 = SubSeq(q, 2, 3)
    /\ x105 = SubSeq(q, 2, 1)
    /\ x106 = SubSeq(pair \o pair, N - 1, 4)
    /\ x107 = SelectSeq(q, LAMBDA x : x > 4)
    /\ x108 = SelectSeq(pair, LAMBDA x : TRUE)
    /\ x109 = Len(pair)
    /\ x110 = Len(<<>>)
    /\ x111 = Len("abc")
    /\ x112 = (q[2])
    /\ x113 = (q[N])
    /\ x114 = (pair[N - 1])
    /\ x115 = (<<1, a>>[N - 1])
    /\ x116 = (<<1, 2, 3>>[2])
    /\ x117 = <<a>>
    /\ x118 = (<<a>>[1])
    /\ x119 = {<<a>>, <<>>}
    /\ x120 = <<>>
    /\ x121 = {<<1>>, <<1, 2>>}
    /\ x122 = <<{1}, {}>>
    /\ x123 = (IF big THEN <<1, 2>> ELSE q)
    /\ x124 = (IF big THEN Zero ELSE q)
    /\ x125 = (IF big THEN Zero ELSE pair)
    /\ x126 = (IF big THEN pair ELSE Zero)
    /\ x127 = (IF big THEN q ELSE Zero)
    /\ x128 = {pair, q}
    /\ x129 = {pair, Zero}
    /\ x130 = ({q} \cup {pair})
    /\ x131 = (q = <<4, 5, 6>>)
    /\ x132 = (pair = [i \in 1..2 |-> i + 6])
    /\ x133 = (Zero = pair)
    /\ x134 = (DOMAIN q)
    /\ x135 = (DOMAIN pair)
    /\ x136 = (DOMAIN Zero)
    /\ x137 = (DOMAIN [x |-> 1, y |-> 2])
    /\ x138 = (DOMAIN <<>>)
    /\ x139 = ([x |-> 1, y |-> a].y)
    /\ x140 = ([x |-> 1, y |-> 2]["x"])
    /\ x141 = ([x |-> 1, y |-> 2][CHOOSE t \in {"x", "y"} : t # "x"])
    /\ x142 = ([x |-> 1, y |-> 2] = [t \in {"x", "y"} |-> IF t = "x" THEN 1 ELSE 2])
    /\ x143 = (IF big THEN [x |-> 1, y |-> 2] ELSE [t \in {"x", "y"} |-> 3])
    /\ x144 = ([x |-> [y |-> 1]].x.y)
    /\ x145 = (<<[k |-> 1], [l |-> a]>>)
    /\ x146 = (<<[k |-> 1, m |-> 1], [r |-> [k |-> {a}, m |-> 1]]>>)
    /\ x147 = Record(1)
    /\ x148 = (Record(1).def)
    /\ x149 = ([q EXCEPT ![2] = 9])
    /\ x150 = ([q EXCEPT ![2] = @ + 1, ![2] = @ * 2])
    /\ x151 = ([q EXCEPT ![N - 1] = 9, ![N] = @ + 1])
    /\ x152 = ([q EXCEPT ![7] = 9])
    /\ x153 = ([pair EXCEPT ![1] = a])
    /\ x154 = ([pair EXCEPT ![N - 2] = 9])
    /\ x155 = ([pair \o pair EXCEPT ![4] = 0])
    /\ x156 = ([Zero EXCEPT ![0] = @ + 1])
    /\ x157 = ([Zero EXCEPT ![N - 3] = 9, ![1] = @ + 1])
    /\ x158 = ([Zero EXCEPT ![5] = 9])
    /\ x159 = ([[x |-> 1, y |-> 2] EXCEPT !.x = @ + 5])
    /\ x160 = ([[x |-> 1, y |-> 2] EXCEPT !["y"] = a])
    /\ x161 = ([[x |-> 1, y |-> 2] EXCEPT !.x = 3, !.y = @ + 1, !.x = @ + 1])
    /\ x162 = ([[x |-> <<1, 2>>] EXCEPT !.x[2] = @ + 5])
    /\ x163 = ([[x |-> <<1, 2>>] EXCEPT !.x[2] = 5, !.x[1] = 6])
    /\ x164 = ([[p \in Proc |-> [m |-> 0]] EXCEPT ![a].m = @ + 1, ![b].m = 7])
    /\ x165 = ([[p \in Proc |-> q] EXCEPT ![a][1] = @ + 1])
    /\ x166 = ([f EXCEPT ![1, a] = <<b, 9>>])
    /\ x167 = (1 :> 2)
    /\ x168 = (1 :> 2 @@ 2 :> 3)
    /\ x169 = (3 :> 2 @@ 4 :> 3)
    /\ x170 = (1 :> 2 @@ 1 :> 3)
    /\ x171 = (N :> 2 @@ 4 :> 3)
    /\ x172 = (Zero @@ (7 :> 1))
    /\ x173 = (q @@ (4 :> 7))
    /\ x174 = (q @@ q)
    /\ x175 = (pair @@ <<1, 2, 3>>)
    /\ x176 = ([x |-> 1] @@ [x |-> 2, y |-> a])
    /\ x177 = ([x |-> 1] @@ [y |-> {a}])
    /\ x178 = (<<>> @@ (1 :> 2))
    /\ x179 = (UNION {{1}, {2, 3}})
    /\ x180 = (UNION {{x, x + 3} : x \in 1..2})
    /\ x181 = (UNION {})
    /\ x182 = (UNION {1..x : x \in 1..N})
    /\ x183 = (SUBSET {1, a})
    /\ x184 = (SUBSET {})
    /\ x185 = {S \in SUBSET (1..3) : Cardinality(S) = 2}
    /\ x186 = Cardinality(Proc)
    /\ x187 = IsFiniteSet(Proc)
    /\ x188 = (Proc \X {1})
    /\ x189 = ({1, 2} \X {a} \X {3})
    /\ x190 = {x + y : x \in 1..2, y \in 3..4}
    /\ x191 = {x + y : x, y \in 1..2}
    /\ x192 = ({<<y, x>> : <<x, y>> \in {<<1, 2>>}})
    /\ x193 = ({x[1] : x \in {<<1, a>>}})
    /\ x194 = {p \in (1..2) \X (1..2) : p[1] = p[2]}
    /\ x195 = {<<x, y>> \in (1..2) \X (1..2) : x < y}
    /\ x196 = [x \in 1..2, y \in {a} |-> <<x, y>>]
    /\ x197 = [<<x, y>> \in {<<1, 2>>} |-> x + y]
    /\ x198 = [x \in {} |-> 1]
    /\ x199 = [1..2 -> {a, b}]
    /\ x200 = [{} -> {1}]
    /\ x201 = [{"x", "y"} -> {1}]
    /\ x202 = (f[2, b])
    /\ x203 = (f[<<1, a>>])
    /\ x204 = (Two[<<1, b>>])
    /\ x205 = (Up[3])
    /\ x206 = Fold(LAMBDA x, y : x + y, 0, 1..4)
    /\ x207 = Fold(\cup, {}, {{1}, {2}})
    /\ x208 = (\A x \in 1..3, y \in {3, 4} : x <= y)
    /\ x209 = (\A x, y \in 1..2 : x = y)
    /\ x210 = (\E x \in 1..3 : \A y \in 1..3 : y <= x)
    /\ x211 = (\E <<x, y>> \in {<<1, 2>>} : x > y)
    /\ x212 = (\A x \in {} : x = 1)
    /\ x213 = (CHOOSE x \in 1..5 : x * x = 16)
    /\ x214 = (CHOOSE <<x, y>> \in {<<1, 2>>, <<2, 1>>} : x > y)
    /\ x215 = (CASE N = 1 -> 1 [] N = 3 -> 5 [] OTHER -> 0)
    /\ x216 = (CASE N = 1 -> 1 [] N = 3 -> 5)
    /\ x217 = (IF N = 1 THEN 1 ELSE IF N = 2 THEN 2 ELSE 3)
    /\ x218 = ((IF big THEN 1 ELSE 2) + 1)
    /\ x219 = (LET x == N y == x + x IN y * y)
    /\ x220 = (LET g(x) == x + N IN g(g(1)))
    /\ x221 = (LET g[x \in 1..2] == x + N IN g[1] + g[2])
    /\ x222 = "a b"
    /\ x223 = {"", "a b", "a_b", "a-b", "1", "var", "N", "Proc", "none", "Zero", "zero"}
    /\ x224 = ([var |-> 1, int |-> 2, type |-> 3, for |-> 4].for)
    /\ x225 = var
    /\ x226 = {None, a}
    /\ x227 = (None = None)
    /\ x228 = {"None"}
    /\ x229 = (\A in \in 1..2, set \in {1} : in >= set)
    /\ x230 = Print("x", 5)
    /\ x231 = PrintT(<<1, "a">>)
    /\ x232 = Assert(TRUE, "no")
    /\ x233 = TLCEval(q)
    /\ x234 = (Id(Id(Proc)))
    /\ x235 = BOOLEAN
    /\ x236 = (big \in BOOLEAN)
    /\ x237 = {big}
    /\ x238 = ({1, 2} = 1..2)
    /\ x239 = ({} = {x \in 1..2 : x > 5})
    /\ x240 = ({{}} = {{x \in 1..2 : x > 5}})
    /\ x241 = (<<{}, 1>> = <<{1}, 1>>)
    /\ x242 = (99999 * 9999)
Next == UNCHANGED <<x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20,
    x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38,
    x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56,
    x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74,
    x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92,
    x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108,
    x109, x110, x111, x112, x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123,
    x124, x125, x126, x127, x128, x129, x130, x131, x132, x133, x134, x135, x136, x137, x138,
    x139, x140, x141, x142, x143, x144, x145, x146, x147, x148, x149, x150, x151, x152, x153,
    x154, x155, x156, x157, x158, x159, x160, x161, x162, x163, x164, x165, x166, x167, x168,
    x169, x170, x171, x172, x173, x174, x175, x176, x177, x178, x179, x180, x181, x182, x183,
    x184, x185, x186, x187, x188, x189, x190, x191, x192, x193, x194, x195, x196, x197, x198,
    x199, x200, x201, x202, x203, x204, x205, x206, x207, x208, x209, x210, x211, x212, x213,
    x214, x215, x216, x217, x218, x219, x220, x221, x222, x223, x224, x225, x226, x227, x228,
    x229, x230, x231, x232, x233, x234, x235, x236, x237, x238, x239, x240, x241, x242>>
====

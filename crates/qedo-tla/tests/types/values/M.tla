---- MODULE M ----
\* What many terms are. Each variable has one value.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC
CONSTANTS N, Proc, a, z
VARIABLES x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111, x112, x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123, x124, x125, x126, x127, x128, x129, x130, x131, x132, x133, x134, x135, x136, x137, x138, x139, x140, x141, x142, x143, x144, x145, x146, x147, x148, x149, x150, x151, x152, x153, x154, x155, x156, x157, x158, x159, x160, x161, x162, x163, x164, x165, x166, x167

q == IF N > 2 THEN <<4, 5, 6>> ELSE <<>>
str == CHOOSE t \in {"a", "b"} : t # "a"
Range(f) == {f[i] : i \in DOMAIN f}
Max(S) == CHOOSE i \in S : \A j \in S : j <= i
RECURSIVE Wrap(_, _)
Wrap(F(_), n) == IF n = 0 THEN F(0) ELSE Wrap(LAMBDA k : <<n>>, n - 1)
RECURSIVE Times(_, _)
Times(F(_), n) == IF n = 0 THEN {} ELSE {F(n)} \cup Times(F, n - 1)
Twice(F(_), e) == F(F(e))
Ap(F(_), e) == F(e)
Ap2(F(_, _), e, f) == F(e, f)
Fact[n \in 0..4] == IF n = 0 THEN 1 ELSE n * Fact[n - 1]
Down[n \in 0..3] == IF n = 0 THEN <<>> ELSE Append(Down[n - 1], n)
RECURSIVE Sum(_)
Sum(S) == IF S = {} THEN 0 ELSE LET i == Max(S) IN i + Sum(S \ {i})
RECURSIVE Rev(_)
Rev(l) == IF l = <<>> THEN <<>> ELSE Append(Rev(Tail(l)), Head(l))
RECURSIVE Grow(_, _)
Grow(n, l) == IF n = 0 THEN l ELSE Grow(n - 1, <<n>> \o l)
RECURSIVE Even(_)
RECURSIVE Odd(_)
Even(n) == IF n = 0 THEN TRUE ELSE Odd(n - 1)
Odd(n) == IF n = 0 THEN FALSE ELSE Even(n - 1)
\* The inner use must not see the arguments of the outer one.
Outer(n) == LET Inner(m) == <<n, m>> IN Inner(Inner("x"))
Deep(n) == LET A(m) == LET B(k) == <<n, m, k>> IN B({m}) IN A("y")
---- MODULE A ----
CONSTANT K
F(n) == {n, K}
====
I == INSTANCE A WITH K <- a
Two(K) == INSTANCE A

Init ==
    \* numbers
    /\ x1 = Len("abc")
    /\ x2 = 7 \div 2
    /\ x3 = (-7) \div 2
    /\ x4 = (-7) % 2
    /\ x5 = 2 ^ 5
    /\ x6 = -N
    /\ x7 = \hff
    /\ x8 = 3 - 5
    /\ x9 = N * N
    /\ x10 = Cardinality(Proc)
    \* sets
    /\ x11 = {}
    /\ x12 = {1}
    /\ x13 = {1, 2}
    /\ x14 = {1, 2, 3} \ {2}
    /\ x15 = {1, 2} \cap {2, 3}
    /\ x16 = {1, 2} \cup {3}
    /\ x17 = 1..N
    /\ x18 = 2..N
    /\ x19 = 5..1
    /\ x20 = {i \in 1..N : i > 1}
    /\ x21 = {i + 1 : i \in 1..N}
    /\ x22 = SUBSET {1, 2}
    /\ x23 = SUBSET (1..4)
    /\ x24 = UNION {{1}, {2, 3}}
    /\ x25 = UNION {1..i : i \in 1..N}
    /\ x26 = {1, 2} \X {"a"}
    /\ x27 = {<<i, j>> : i, j \in 1..2}
    /\ x28 = Proc
    /\ x29 = {a, "a"}
    /\ x30 = BOOLEAN
    /\ x31 = {TRUE}
    /\ x32 = {1..i : i \in 1..N}
    /\ x33 = {{}}
    /\ x34 = {{}, {1}}
    /\ x35 = {S \in SUBSET Proc : Cardinality(S) = 2}
    /\ x36 = {CHOOSE i \in 1..N : i > 1}
    \* functions
    /\ x37 = <<>>
    /\ x38 = <<1>>
    /\ x39 = <<1, "b">>
    /\ x40 = <<1, <<2, 3>>>>
    /\ x41 = [i \in 1..N |-> i * i]
    /\ x42 = [i \in 2..N |-> i]
    /\ x43 = [i \in {} |-> 0]
    /\ x44 = [p \in Proc |-> 0]
    /\ x45 = [p \in Proc, i \in 1..2 |-> i]
    /\ x46 = [<<i, j>> \in {1} \X {2} |-> i + j]
    /\ x47 = [i \in 1..2 |-> [j \in 1..i |-> j]]
    /\ x48 = [s \in {"a", "b"} |-> s]
    /\ x49 = [a |-> 1, b |-> "x"]
    /\ x50 = [a |-> [b |-> {}]]
    /\ x51 = [i \in 1..Len(q) |-> q[Len(q) + 1 - i]]
    /\ x52 = DOMAIN <<4, 5>>
    /\ x53 = DOMAIN [a |-> 1]
    /\ x54 = DOMAIN [p \in Proc |-> 0]
    /\ x55 = DOMAIN q
    /\ x56 = {1, 2} \cup DOMAIN q
    /\ x57 = <<1, "b">>[2]
    /\ x58 = [a |-> 1].a
    /\ x59 = [s \in {"a", "b"} |-> s].a
    /\ x60 = [p \in Proc, i \in 1..2 |-> i][a, 2]
    /\ x61 = [{1, 2} -> {3}]
    /\ x62 = [1..2 -> BOOLEAN]
    /\ x63 = [{} -> {1}]
    /\ x64 = [{"a"} -> {1}]
    /\ x65 = [a : {1, 2}, b : {"x"}]
    /\ x66 = (<<1>> \in Seq({1}))
    /\ x67 = [Proc -> [1..2 -> {0}]]
    \* EXCEPT
    /\ x68 = [q EXCEPT ![1] = "s"]
    /\ x69 = [q EXCEPT ![9] = "s"]
    /\ x70 = [q EXCEPT ![1] = @ + 1, ![2] = -@]
    /\ x71 = [<<1, "b">> EXCEPT ![2] = 5]
    /\ x72 = [<<1, "b">> EXCEPT ![Len(q) - 1] = {}]
    /\ x73 = [[a |-> 0] EXCEPT !.a = {}]
    /\ x74 = [[a |-> 0] EXCEPT !["a"] = {}]
    /\ x75 = [[a |-> 0] EXCEPT !.b = 3]
    /\ x76 = [[a |-> 0, b |-> 0] EXCEPT ![str] = "t"]
    /\ x77 = [[a |-> <<1, 2>>] EXCEPT !.a[2] = TRUE]
    /\ x78 = [[p \in Proc |-> 0] EXCEPT ![a] = "s"]
    \* sequences
    /\ x79 = Append(q, 5)
    /\ x80 = Append(<<>>, "x")
    /\ x81 = Append([i \in 1..2 |-> 0], 1)
    /\ x82 = <<1>> \o <<"a">>
    /\ x83 = (1 :> 5) \o [i \in {1, 2} |-> i]
    /\ x84 = Head(<<"a", 1>>)
    /\ x85 = Tail(q)
    /\ x86 = Tail(1 :> "a" @@ 2 :> "b")
    /\ x87 = SubSeq(q, 2, 3)
    /\ x88 = SelectSeq(q, LAMBDA e : e > 4)
    /\ x89 = Len(q)
    /\ x90 = Len(1 :> 2)
    /\ x91 = Append(SetToBag({1, 2}), 5)
    /\ x92 = SortSeq(q, LAMBDA e, f : e > f)
    \* TLC
    /\ x93 = 1 :> 2
    /\ x94 = "a" :> 2
    /\ x95 = a :> 2
    /\ x96 = Len(q) :> 2
    /\ x97 = (1 :> 2 @@ 2 :> "b")
    /\ x98 = (2 :> 2 @@ 1 :> "b")
    /\ x99 = (1 :> "own" @@ <<1, 2>>)
    /\ x100 = ([a |-> 1] @@ [b |-> 2])
    /\ x101 = ([a |-> 1] @@ [a |-> "x", b |-> 2])
    /\ x102 = ([p \in Proc |-> 0] @@ (z :> {}))
    /\ x103 = (q @@ (9 :> 1))
    /\ x104 = Permutations({1, 2})
    /\ x105 = TLCEval(5)
    /\ x106 = Print("", 5)
    \* bags
    /\ x107 = EmptyBag
    /\ x108 = SetToBag({1, 3})
    /\ x109 = SetToBag({1}) (+) SetToBag({3})
    /\ x110 = SetToBag({1, 2}) (-) SetToBag({2})
    /\ x111 = BagToSet(SetToBag(Proc))
    /\ x112 = BagUnion({SetToBag({1}), SetToBag({2})})
    /\ x113 = BagOfAll(LAMBDA e : e > 1, SetToBag({1, 2, 3}))
    /\ x114 = SubBag(SetToBag({1}))
    /\ x115 = BagCardinality(SetToBag(Proc))
    /\ x116 = CopiesIn(1, <<3, 4>>)
    \* joined
    /\ x117 = IF N > 2 THEN 1 ELSE "a"
    /\ x118 = IF N > 2 THEN <<1, 2>> ELSE <<"b", 1>>
    /\ x119 = IF N > 2 THEN <<1, 2>> ELSE <<1>>
    /\ x120 = IF N > 2 THEN <<>> ELSE <<1>>
    /\ x121 = IF N > 2 THEN <<>> ELSE [a |-> 1]
    /\ x122 = IF N > 2 THEN [a |-> 1] ELSE [a |-> "x"]
    /\ x123 = IF N > 2 THEN [a |-> 1] ELSE [b |-> 1]
    /\ x124 = IF N > 2 THEN [a |-> 1] ELSE a :> 1
    /\ x125 = IF N > 2 THEN [i \in 1..2 |-> 0] ELSE <<"x", "y">>
    /\ x126 = IF N > 2 THEN {} ELSE <<>>
    /\ x127 = IF N > 2 THEN {1, 2} ELSE 1..3
    /\ x128 = CASE N = 1 -> a [] N = 3 -> 5 [] OTHER -> TRUE
    /\ x129 = {<<1>>, 2 :> 1}
    /\ x130 = {<<1, 2>>} \cup {[i \in 1..2 |-> i]}
    /\ x131 = {[a |-> 1]} \cup {[a |-> 2, b |-> 3]}
    /\ x132 = <<IF N > 2 THEN {} ELSE {1}, a>>
    \* what cannot be computed, but need not be
    /\ x133 = {Head(<<>>) : i \in {}}
    /\ x134 = [i \in {} |-> Head(<<>>)]
    /\ x135 = IF N > 2 THEN 1 ELSE {}[1]
    /\ x136 = IF N > 2 THEN 1 ELSE Tail("abc")
    \* definitions
    /\ x137 = Range(q)
    /\ x138 = Range([a |-> "x"])
    /\ x139 = Max({4, 6})
    /\ x140 = Twice(LAMBDA e : e + 1, 5)
    /\ x141 = Twice(LAMBDA e : <<e>>, 5)
    /\ x142 = Ap(Range, q)
    /\ x143 = Ap(Cardinality, {7})
    /\ x144 = Ap2(+, 2, 3)
    /\ x145 = Ap2(\cup, {2}, {a})
    /\ x146 = Fact[4]
    /\ x147 = Down[3]
    /\ x148 = Sum({1, 2, 3})
    /\ x149 = Rev(q)
    /\ x150 = Grow(3, <<>>)
    /\ x151 = Even(4)
    /\ x152 = LET x == 5 f(y) == {x, y} IN f(a)
    /\ x153 = LET RECURSIVE g(_) g(n) == IF n = 0 THEN {} ELSE {n} \cup g(n - 1) IN g(3)
    /\ x154 = LET h[n \in 0..2] == IF n = 0 THEN a ELSE n IN h
    /\ x155 = {5} \cup {a}
    /\ x156 = (5 \in {})
    /\ x157 = I!F(3)
    /\ x158 = Two(4)!F(3)
    /\ x159 = Outer(5)
    /\ x160 = Deep(4)
    /\ x161 = Len(IF N > 2 THEN "abc" ELSE <<1>>)
    /\ x162 = BagUnion({})
    /\ x163 = (1..3000) \X (1..3000) \X {}
    /\ x164 = Wrap(LAMBDA k : k, 3)
    /\ x165 = Times(LAMBDA k : <<k, a>>, 2)
    /\ x166 = \b101
    /\ x167 = \o17
Next == UNCHANGED <<x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111, x112, x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123, x124, x125, x126, x127, x128, x129, x130, x131, x132, x133, x134, x135, x136, x137, x138, x139, x140, x141, x142, x143, x144, x145, x146, x147, x148, x149, x150, x151, x152, x153, x154, x155, x156, x157, x158, x159, x160, x161, x162, x163, x164, x165, x166, x167>>
====

---- MODULE M ----
\* Values of different kinds that come together, and the forms that they get in Qedo.
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS N, a, b, None
lst == IF N > 2 THEN <<4, 5>> ELSE <<>>
two == IF N > 2 THEN <<1, 2>> ELSE <<3, 4>>
tup == <<<<1, 2>>, 3>>
ab == [a |-> <<1, 2>>]
Keep(v) == v
L(v) == LET w == v IN w
Fst(S) == {z \in S : z = z}
Op2(F(_, _), S, T) == F(S, T)
Call(F(_), v) == F(v)
b1 == IF N > 2 THEN 1 ELSE TRUE
One(k) == [i \in {k} |-> i]
Hk(T) == \E k \in {[i \in 1..2 |-> 5], <<1, -1>>} : k \in T
Hs(T) == \E x \in {1, 2} : {x, 3} \in SUBSET T
E1(v) == v = 1
E2(v) == v = 2

VARIABLES y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14,
    y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27, y28,
    y29, y30, y31, y32, y33, y34, y35, y36, y37, y38, y39, y40, y41, y42,
    y43, y44, y45, y46, y47, y48, y49, y50, y51, y52, y53, y54, y55, y56,
    y57, y58, y59, y60, y61, y62, y63, y64, y65, y66, y67, y68, y69, y70,
    y71, y72, y73, y74, y75, y76, y77, y78, y79, y80, y81, y82, y83, y84,
    y85, y86, y87, y88, y89, y90, y91, y92, y93, y94, y95, y96, y97, y98,
    y99, y100, y101, y102, y103, y104, y105, y106, y107, y108, y109, y110, y111, y112,
    y113, y114, y115, y116, y117, y118, y119, y120, y121, y122, y123, y124, y125, y126,
    y127, y128, y129, y130, y131, y132, y133, y134, y135, y136, y137, y138, y139, y140,
    y141, y142, y143, y144, y145, y146, y147, y148, y149, y150, y151, y152, y153, y154,
    y155, y156, y157, y158, y159, y160, y161, y162, y163, y164, y165, y166

Init ==
    /\ y1 = (<<L(1), L(TRUE), L("p"), L({1}), L({"p"}), L({{1}}), L({TRUE}), L(<<1>>), L(<<{1}>>), L(<<1, 2>>), L(<<1, {2}>>), L(<<1, 2, 3>>), L(lst), L(<<lst>>), L([k \in {5} |-> 1]), L([k \in {5} |-> {1}]), L([k \in {"p"} |-> 1]), L([k \in {{1}} |-> 1]), L([a |-> 1]), L([a |-> {1}]), L([c |-> 1]), L([a |-> 1, c |-> 1]), L([a |-> {1}, c |-> 1]), L({[a |-> 1], [c |-> 1]}), L({[a |-> 1], [d |-> 1]}), L({[a |-> 1], [c |-> TRUE]})>>)
    /\ y2 = (<<L(<<1, 2>>), L(<<1, 2, 3>>)>>)
    /\ y3 = (<<L(<<1, {2}>>), L(<<1, 2>>)>>)
    /\ y4 = (<<L(<<{1}, 2>>), L(<<1, 2>>)>>)
    /\ y5 = (<<L([k \in {5} |-> 1]), L([k \in {5} |-> {1}])>>)
    /\ y6 = (<<L([k \in {5} |-> 1]), L([k \in {TRUE} |-> 1])>>)
    /\ y7 = (<<L([a |-> 1]), L([c |-> 1])>>)
    /\ y8 = (<<L([a |-> 1]), L([a |-> {1}])>>)
    /\ y9 = (<<L({[a |-> 1], [c |-> 1]}), L({[a |-> 1]})>>)
    /\ y10 = (<<L({[a |-> 1], [c |-> 1]}), L({[a |-> 1], [c |-> {1}]})>>)
    /\ y11 = (<<L({[a |-> 1], [c |-> 1]}), L({[a |-> 1], [d |-> 1]})>>)
    /\ y12 = (<<L({1}), L({})>>)
    /\ y13 = (<<L([k \in {5} |-> {1}]), L([k \in {5} |-> {}])>>)
    /\ y14 = (<<L(<<1, {}>>), L(<<1, {2}>>)>>)
    /\ y15 = (<<L([a |-> 1]), L(<<1>>)>>)
    /\ y16 = (<<L({1}), L(<<1>>)>>)
    /\ y17 = (<<L({1}), L([k \in {5} |-> 1])>>)
    /\ y18 = (<<L(5), L({5})>>)
    /\ y19 = (<<L(lst), L(<<1, 2>>)>>)
    /\ y20 = (<<L(two), L(lst)>>)
    /\ y21 = (<<L([a |-> {1}, c |-> 1]), L([a |-> {}, c |-> 2])>>)
    /\ y22 = (<<L([a |-> {1}, c |-> 1]), L([a |-> {}, c |-> {2}])>>)
    /\ y23 = (~(~E1(N)))
    /\ y24 = (~(N \notin {3, 4}))
    /\ y25 = (~(N \notin {4, 5}))
    /\ y26 = ([i \in 0..1 |-> lst[i + 1]])
    /\ y27 = ([i \in -1..0 |-> lst[i + 2]])
    /\ y28 = ([i \in -2..-1 |-> lst[i + 3]])
    /\ y29 = ([i \in 2..3 |-> lst[i - 1]])
    /\ y30 = ([i \in 2..3 |-> lst[i - 2 + 1]])
    /\ y31 = ([i \in 2..3 |-> lst[i - 3 + 2]])
    /\ y32 = ([i \in 0..1 |-> lst[i + N - 2]])
    /\ y33 = ([i \in 0..1 |-> lst[N + i - N + 1]])
    /\ y34 = (Call(LAMBDA u : {z \in u : z > 1}, {1, 2} \cup {3}))
    /\ y35 = (Call(LAMBDA u : {z + 1 : z \in u}, {1, 2} \cup {N}))
    /\ y36 = (Call(LAMBDA u : {z \in {1, 2} : z \in u}, {1, 2} \cup {N}))
    /\ y37 = ({abcdef + uvwxyz : <<abcdef, uvwxyz>> \in {<<1, 2>>}})
    /\ y38 = ({abcde + uvwxyz : <<abcde, uvwxyz>> \in {<<1, 2>>}})
    /\ y39 = ([i \in 1..2 |-> <<1, 5>>[i]])
    /\ y40 = ([i \in 1..2 |-> <<{1}, {}>>[i]])
    /\ y41 = ([i \in 1..2 |-> <<<<1, 2>>, lst>>[i]])
    /\ y42 = ([i \in 1..2 |-> <<<<1, 2>>, <<3, 4>>>>[i]])
    /\ y43 = ({r.a : r \in {[a |-> 1], [a |-> 2, c |-> 3]}})
    /\ y44 = ([[u \in BOOLEAN |-> 1] EXCEPT ![TRUE] = 2])
    /\ y45 = ([[u \in BOOLEAN |-> 1] EXCEPT ![TRUE] = 2, ![FALSE] = @ + 4])
    /\ y46 = (LET v == IF N = 3 THEN <<1, 2>> ELSE IF N = 4 THEN lst ELSE 1 IN v[1])
    /\ y47 = (LET v == IF N = 3 THEN <<1, 2>> ELSE IF N = 4 THEN lst ELSE TRUE IN v[1])
    /\ y48 = (LET v == IF N = 3 THEN <<1, 2>> ELSE IF N = 4 THEN lst ELSE "p" IN v[1])
    /\ y49 = (LET v == IF N = 3 THEN <<1, 2>> ELSE IF N = 4 THEN lst ELSE {1} IN v[1])
    /\ y50 = ((LET v == IF N = 3 THEN {<<1, 2>>} ELSE IF N = 4 THEN {lst} ELSE 1 IN Cardinality(v)))
    /\ y51 = (<<<<1, 2>>, 3>> = <<lst, 3>>)
    /\ y52 = (tup = <<lst, 3>>)
    /\ y53 = (tup = <<two, 3>>)
    /\ y54 = (Append(IF N = 3 THEN <<1, 2>> ELSE <<3, 4>>, 5))
    /\ y55 = (Append((CASE N = 3 -> <<1, 2>>), 3))
    /\ y56 = (Append([k \in UNION {} |-> 1], 2))
    /\ y57 = ({<<i, i + 1>> : i \in 1..2} \cup {lst})
    /\ y58 = (Fst({<<1, 2>>}) \cup {lst})
    /\ y59 = (Append(<<<<1, 2>>>>, lst))
    /\ y60 = (SubSeq(<<<<1, 2>>, <<3, 4>>>>, 2, 2) \o <<lst>>)
    /\ y61 = (Keep(<<<<1, 2>>, <<3, 4>>>>) \o <<lst>>)
    /\ y62 = (Append(Append(<<<<1, 2>>>>, <<3, 4>>), lst))
    /\ y63 = (<<lst>> \o SelectSeq(<<<<1, 2>>, <<3, 4>>>>, LAMBDA s : s[1] = 3))
    /\ y64 = (IF N = 3 THEN [k \in {5} |-> <<1, 2>>] ELSE [k \in {5} |-> lst])
    /\ y65 = (IF N = 3 THEN [k \in {5} |-> <<k, 2>>] ELSE [k \in {5} |-> lst])
    /\ y66 = ((IF N = 3 THEN (5 :> <<1, 2>>) ELSE (5 :> lst)))
    /\ y67 = ((IF N = 3 THEN Keep([k \in {5} |-> <<1, 2>>]) ELSE [k \in {5} |-> lst]))
    /\ y68 = (IF N = 3 THEN [a |-> <<1, 2>>] ELSE [a |-> lst])
    /\ y69 = ({ab, [a |-> lst]})
    /\ y70 = ({ab, [a |-> two]})
    /\ y71 = (IF N = 3 THEN [k \in {{}} |-> 1] ELSE [k \in {{1}} |-> 1])
    /\ y72 = ({[k \in {<<1, 2>>} |-> 1], [k \in {two} |-> 2]})
    /\ y73 = (None = TRUE)
    /\ y74 = (None = 1)
    /\ y75 = (1 = None)
    /\ y76 = (None = {1})
    /\ y77 = (None = <<1>>)
    /\ y78 = (None = [a |-> 1])
    /\ y79 = (None = "a")
    /\ y80 = (TRUE = None)
    /\ y81 = ({1} = None)
    /\ y82 = (<<1>> = None)
    /\ y83 = (None \in {1, 2})
    /\ y84 = (1 \in {None})
    /\ y85 = ({1} \in {None})
    /\ y86 = (None # {})
    /\ y87 = ((IF N = 3 THEN <<1>> ELSE 1) = <<2, 3>>)
    /\ y88 = ((IF N = 3 THEN <<1>> ELSE TRUE) = <<2, 3>>)
    /\ y89 = ((IF N = 3 THEN <<1>> ELSE {1}) = <<2, 3>>)
    /\ y90 = (<<1, 2>> = <<1, 2, 3>>)
    /\ y91 = (<<1, a>> = <<2, b>>)
    /\ y92 = (<<1, a>> = <<2, None>>)
    /\ y93 = (<<{a}, 1>> = <<{b}, 1>>)
    /\ y94 = (<<a, 1>> \in {<<b, 1>>, <<None, 2>>})
    /\ y95 = (<<a, 1>> \in {<<b, 1>>, <<a, 1, 2>>})
    /\ y96 = (<<a, 1>> \in {<<a, 1>>, <<b, 2>>})
    /\ y97 = (<<a, 1>> \in {<<a, N - 2>>, <<b, 2>>})
    /\ y98 = (Op2(\cap, {1, 2}, {2, 3}))
    /\ y99 = (Op2(\in, 1, {2, 3}))
    /\ y100 = (Op2(\subseteq, {2}, {2, 3}))
    /\ y101 = (Op2(\notin, 4, {2, 3}))
    /\ y102 = (FALSE /\ 1)
    /\ y103 = (TRUE \/ 1)
    /\ y104 = (FALSE => 1)
    /\ y105 = (Len(lst) \div 2)
    /\ y106 = ((Len(lst) + 1) \div 2)
    /\ y107 = ((Len(lst) * 3) \div 2)
    /\ y108 = ((Len(lst) \div 1) \div 2)
    /\ y109 = ((Len(lst) - 3) \div 2)
    /\ y110 = ((N - 6) \div 2)
    /\ y111 = ((0 - Len(lst)) \div 3)
    /\ y112 = ((-N) \div 2)
    /\ y113 = (N \div 2)
    /\ y114 = (1 \notin Nat)
    /\ y115 = (-1 \notin Nat)
    /\ y116 = (N \notin STRING \cup {3})
    /\ y117 = ("p" \in STRING)
    /\ y118 = ("p" \in STRING \ {"q"})
    /\ y119 = ({"p"} \subseteq STRING)
    /\ y120 = ((IF N = 3 THEN {1, 2} ELSE {2, 3}) \cup {{} : i \in {}})
    /\ y121 = ([k \in {2, 5} |-> k])
    /\ y122 = ([k \in {{1}, {2}} |-> k])
    /\ y123 = (<<One(4), One(5)>>)
    /\ y124 = ({} \in {{}, {1}})
    /\ y125 = ((N = 3 /\ (N = 3 /\ (N = 3 /\ (N = 4 \/ N = 3)))))
    /\ y126 = (1 .. 3 \cup {5})
    /\ y127 = (CHOOSE t \in {<<1, 2>>, <<3, 4>>} : t[1] = 3)
    /\ y128 = ({t \in {<<1, 2>>, <<3, 4>>} : t = two})
    /\ y129 = (UNION {{{1}}, {{}}})
    /\ y130 = (UNION {{<<1, 2>>}, {lst}})
    /\ y131 = (DOMAIN (IF N = 3 THEN <<>> ELSE [k \in {5} |-> 1]))
    /\ y132 = (DOMAIN (IF N = 4 THEN <<>> ELSE [k \in {5} |-> 1]))
    /\ y133 = ([k \in {[a |-> 1], [a |-> 2]} |-> 3])
    /\ y134 = ([k \in {<<1, "p">>, <<2, "q">>} |-> 3])
    /\ y135 = ([k \in {[u \in {5} |-> 1]} |-> 3])
    /\ y136 = (Hk([1..2 -> Nat]))
    /\ y137 = (Hk([1..2 -> 5..6]))
    /\ y138 = (Hs({z \in Nat : z < 9}))
    /\ y139 = ([a |-> L([a |-> {1}, c |-> 1])])
    /\ y140 = (<<[a |-> <<1, {2}>>], [a |-> <<1, {}>>]>>)
    /\ y141 = (<<[a |-> [k \in {5} |-> {1}]], [a |-> [k \in {5} |-> {}]]>>)
    /\ y142 = (<<[a |-> <<1, 2>>], [a |-> <<1, {2}>>]>>)
    /\ y143 = (<<[a |-> <<1, 2>>], [a |-> <<{1}, 2>>]>>)
    /\ y144 = (<<[a |-> [k \in {5} |-> 1]], [a |-> [k \in {5} |-> TRUE]]>>)
    /\ y145 = (<<[a |-> [k \in {5} |-> 1]], [a |-> [k \in {TRUE} |-> 1]]>>)
    /\ y146 = (<<[a |-> 1], [a |-> TRUE]>>)
    /\ y147 = (<<[a |-> 1], [a |-> {}]>>)
    /\ y148 = (<<[a |-> <<>>], [a |-> <<1>>], [a |-> lst]>>)
    /\ y149 = (<<[a |-> [k \in {5} |-> 1]].a[5], [a |-> [k \in {TRUE} |-> 1]].a[TRUE]>>)
    /\ y150 = (<<[a |-> [k \in {5} |-> 1]].a[5], [a |-> [k \in {5} |-> TRUE]].a[5]>>)
    /\ y151 = (<<[a |-> [b |-> 1]].a.b, [a |-> [c |-> 1]].a.c>>)
    /\ y152 = (<<[a |-> [b |-> 1]].a.b, [a |-> [b |-> TRUE]].a.b>>)
    /\ y153 = ({SelectSeq(<<>>, LAMBDA k : TRUE), <<1>>})
    /\ y154 = ({SelectSeq(<<>>, LAMBDA k : TRUE), <<{1}>>})
    /\ y155 = (<<[a |-> SelectSeq(<<>>, LAMBDA k : TRUE)], [a |-> <<{<<1, 2>>}>>]>>)
    /\ y156 = (IF N = 3 THEN SelectSeq(<<>>, LAMBDA k : TRUE) ELSE [k \in 1..2 |-> 1])
    /\ y157 = (SelectSeq(<<>>, LAMBDA k : TRUE) = [k \in 1..2 |-> 1])
    /\ y158 = (SelectSeq(<<>>, LAMBDA k : TRUE) = <<1, TRUE>>)
    /\ y159 = (SelectSeq(<<>>, LAMBDA k : TRUE) = [k \in {5} |-> 1])
    /\ y160 = (SelectSeq(<<>>, LAMBDA k : TRUE) = [k \in (IF N = 3 THEN {} ELSE {5}) |-> 1])
    /\ y161 = (UNION {})
    /\ y162 = (UNION {{}})
    /\ y163 = (SUBSET {})
    /\ y164 = (SUBSET {{}})
    /\ y165 = ([k \in (IF N = 3 THEN {"a"} ELSE {"b"}) |-> 1] \in [a : Nat])
    /\ y166 = ([k \in (IF N = 3 THEN {"b"} ELSE {"a"}) |-> 1] \in [a : Nat])
Next == UNCHANGED <<y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14,
    y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27, y28,
    y29, y30, y31, y32, y33, y34, y35, y36, y37, y38, y39, y40, y41, y42,
    y43, y44, y45, y46, y47, y48, y49, y50, y51, y52, y53, y54, y55, y56,
    y57, y58, y59, y60, y61, y62, y63, y64, y65, y66, y67, y68, y69, y70,
    y71, y72, y73, y74, y75, y76, y77, y78, y79, y80, y81, y82, y83, y84,
    y85, y86, y87, y88, y89, y90, y91, y92, y93, y94, y95, y96, y97, y98,
    y99, y100, y101, y102, y103, y104, y105, y106, y107, y108, y109, y110, y111, y112,
    y113, y114, y115, y116, y117, y118, y119, y120, y121, y122, y123, y124, y125, y126,
    y127, y128, y129, y130, y131, y132, y133, y134, y135, y136, y137, y138, y139, y140,
    y141, y142, y143, y144, y145, y146, y147, y148, y149, y150, y151, y152, y153, y154,
    y155, y156, y157, y158, y159, y160, y161, y162, y163, y164, y165, y166>>
====

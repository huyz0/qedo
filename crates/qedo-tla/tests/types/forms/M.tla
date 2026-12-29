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
E1(v) == v = 1
E2(v) == v = 2

VARIABLES x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14,
    x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28,
    x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42,
    x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56,
    x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70,
    x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84,
    x85, x86, x87, x88, x89, x90, x91, x92, x93, x94, x95, x96, x97, x98,
    x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111, x112,
    x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123, x124, x125, x126,
    x127, x128, x129, x130, x131, x132, x133, x134

Init ==
    /\ x1 = (<<L(1), L(TRUE), L("p"), L({1}), L({"p"}), L({{1}}), L({TRUE}), L(<<1>>), L(<<{1}>>), L(<<1, 2>>), L(<<1, {2}>>), L(<<1, 2, 3>>), L(lst), L(<<lst>>), L([k \in {5} |-> 1]), L([k \in {5} |-> {1}]), L([k \in {"p"} |-> 1]), L([k \in {{1}} |-> 1]), L([a |-> 1]), L([a |-> {1}]), L([c |-> 1]), L([a |-> 1, c |-> 1]), L([a |-> {1}, c |-> 1]), L({[a |-> 1], [c |-> 1]}), L({[a |-> 1], [d |-> 1]}), L({[a |-> 1], [c |-> TRUE]})>>)
    /\ x2 = (<<L(<<1, 2>>), L(<<1, 2, 3>>)>>)
    /\ x3 = (<<L(<<1, {2}>>), L(<<1, 2>>)>>)
    /\ x4 = (<<L(<<{1}, 2>>), L(<<1, 2>>)>>)
    /\ x5 = (<<L([k \in {5} |-> 1]), L([k \in {5} |-> {1}])>>)
    /\ x6 = (<<L([k \in {5} |-> 1]), L([k \in {TRUE} |-> 1])>>)
    /\ x7 = (<<L([a |-> 1]), L([c |-> 1])>>)
    /\ x8 = (<<L([a |-> 1]), L([a |-> {1}])>>)
    /\ x9 = (<<L({[a |-> 1], [c |-> 1]}), L({[a |-> 1]})>>)
    /\ x10 = (<<L({[a |-> 1], [c |-> 1]}), L({[a |-> 1], [c |-> {1}]})>>)
    /\ x11 = (<<L({[a |-> 1], [c |-> 1]}), L({[a |-> 1], [d |-> 1]})>>)
    /\ x12 = (<<L({1}), L({})>>)
    /\ x13 = (<<L([k \in {5} |-> {1}]), L([k \in {5} |-> {}])>>)
    /\ x14 = (<<L(<<1, {}>>), L(<<1, {2}>>)>>)
    /\ x15 = (<<L([a |-> 1]), L(<<1>>)>>)
    /\ x16 = (<<L({1}), L(<<1>>)>>)
    /\ x17 = (<<L({1}), L([k \in {5} |-> 1])>>)
    /\ x18 = (<<L(5), L({5})>>)
    /\ x19 = (<<L(lst), L(<<1, 2>>)>>)
    /\ x20 = (<<L(two), L(lst)>>)
    /\ x21 = (<<L([a |-> {1}, c |-> 1]), L([a |-> {}, c |-> 2])>>)
    /\ x22 = (<<L([a |-> {1}, c |-> 1]), L([a |-> {}, c |-> {2}])>>)
    /\ x23 = (~(~E1(N)))
    /\ x24 = (~(N \notin {3, 4}))
    /\ x25 = (~(N \notin {4, 5}))
    /\ x26 = ([i \in 0..1 |-> lst[i + 1]])
    /\ x27 = ([i \in -1..0 |-> lst[i + 2]])
    /\ x28 = ([i \in -2..-1 |-> lst[i + 3]])
    /\ x29 = ([i \in 2..3 |-> lst[i - 1]])
    /\ x30 = ([i \in 2..3 |-> lst[i - 2 + 1]])
    /\ x31 = ([i \in 2..3 |-> lst[i - 3 + 2]])
    /\ x32 = ([i \in 0..1 |-> lst[i + N - 2]])
    /\ x33 = ([i \in 0..1 |-> lst[N + i - N + 1]])
    /\ x34 = (Call(LAMBDA u : {z \in u : z > 1}, {1, 2} \cup {3}))
    /\ x35 = (Call(LAMBDA u : {z + 1 : z \in u}, {1, 2} \cup {N}))
    /\ x36 = (Call(LAMBDA u : {z \in {1, 2} : z \in u}, {1, 2} \cup {N}))
    /\ x37 = ({abcdef + uvwxyz : <<abcdef, uvwxyz>> \in {<<1, 2>>}})
    /\ x38 = ({abcde + uvwxyz : <<abcde, uvwxyz>> \in {<<1, 2>>}})
    /\ x39 = ([i \in 1..2 |-> <<1, 5>>[i]])
    /\ x40 = ([i \in 1..2 |-> <<{1}, {}>>[i]])
    /\ x41 = ([i \in 1..2 |-> <<<<1, 2>>, lst>>[i]])
    /\ x42 = ([i \in 1..2 |-> <<<<1, 2>>, <<3, 4>>>>[i]])
    /\ x43 = ({r.a : r \in {[a |-> 1], [a |-> 2, c |-> 3]}})
    /\ x44 = ([[u \in BOOLEAN |-> 1] EXCEPT ![TRUE] = 2])
    /\ x45 = ([[u \in BOOLEAN |-> 1] EXCEPT ![TRUE] = 2, ![FALSE] = @ + 4])
    /\ x46 = (LET v == IF N = 3 THEN <<1, 2>> ELSE IF N = 4 THEN lst ELSE 1 IN v[1])
    /\ x47 = (LET v == IF N = 3 THEN <<1, 2>> ELSE IF N = 4 THEN lst ELSE TRUE IN v[1])
    /\ x48 = (LET v == IF N = 3 THEN <<1, 2>> ELSE IF N = 4 THEN lst ELSE "p" IN v[1])
    /\ x49 = (LET v == IF N = 3 THEN <<1, 2>> ELSE IF N = 4 THEN lst ELSE {1} IN v[1])
    /\ x50 = ((LET v == IF N = 3 THEN {<<1, 2>>} ELSE IF N = 4 THEN {lst} ELSE 1 IN Cardinality(v)))
    /\ x51 = (<<<<1, 2>>, 3>> = <<lst, 3>>)
    /\ x52 = (tup = <<lst, 3>>)
    /\ x53 = (tup = <<two, 3>>)
    /\ x54 = (Append(IF N = 3 THEN <<1, 2>> ELSE <<3, 4>>, 5))
    /\ x55 = (Append((CASE N = 3 -> <<1, 2>>), 3))
    /\ x56 = (Append([k \in UNION {} |-> 1], 2))
    /\ x57 = ({<<i, i + 1>> : i \in 1..2} \cup {lst})
    /\ x58 = (Fst({<<1, 2>>}) \cup {lst})
    /\ x59 = (Append(<<<<1, 2>>>>, lst))
    /\ x60 = (SubSeq(<<<<1, 2>>, <<3, 4>>>>, 2, 2) \o <<lst>>)
    /\ x61 = (Keep(<<<<1, 2>>, <<3, 4>>>>) \o <<lst>>)
    /\ x62 = (Append(Append(<<<<1, 2>>>>, <<3, 4>>), lst))
    /\ x63 = (<<lst>> \o SelectSeq(<<<<1, 2>>, <<3, 4>>>>, LAMBDA s : s[1] = 3))
    /\ x64 = (IF N = 3 THEN [k \in {5} |-> <<1, 2>>] ELSE [k \in {5} |-> lst])
    /\ x65 = (IF N = 3 THEN [k \in {5} |-> <<k, 2>>] ELSE [k \in {5} |-> lst])
    /\ x66 = ((IF N = 3 THEN (5 :> <<1, 2>>) ELSE (5 :> lst)))
    /\ x67 = ((IF N = 3 THEN Keep([k \in {5} |-> <<1, 2>>]) ELSE [k \in {5} |-> lst]))
    /\ x68 = (IF N = 3 THEN [a |-> <<1, 2>>] ELSE [a |-> lst])
    /\ x69 = ({ab, [a |-> lst]})
    /\ x70 = ({ab, [a |-> two]})
    /\ x71 = (IF N = 3 THEN [k \in {{}} |-> 1] ELSE [k \in {{1}} |-> 1])
    /\ x72 = ({[k \in {<<1, 2>>} |-> 1], [k \in {two} |-> 2]})
    /\ x73 = (None = TRUE)
    /\ x74 = (None = 1)
    /\ x75 = (1 = None)
    /\ x76 = (None = {1})
    /\ x77 = (None = <<1>>)
    /\ x78 = (None = [a |-> 1])
    /\ x79 = (None = "a")
    /\ x80 = (TRUE = None)
    /\ x81 = ({1} = None)
    /\ x82 = (<<1>> = None)
    /\ x83 = (None \in {1, 2})
    /\ x84 = (1 \in {None})
    /\ x85 = ({1} \in {None})
    /\ x86 = (None # {})
    /\ x87 = ((IF N = 3 THEN <<1>> ELSE 1) = <<2, 3>>)
    /\ x88 = ((IF N = 3 THEN <<1>> ELSE TRUE) = <<2, 3>>)
    /\ x89 = ((IF N = 3 THEN <<1>> ELSE {1}) = <<2, 3>>)
    /\ x90 = (<<1, 2>> = <<1, 2, 3>>)
    /\ x91 = (<<1, a>> = <<2, b>>)
    /\ x92 = (<<1, a>> = <<2, None>>)
    /\ x93 = (<<{a}, 1>> = <<{b}, 1>>)
    /\ x94 = (<<a, 1>> \in {<<b, 1>>, <<None, 2>>})
    /\ x95 = (<<a, 1>> \in {<<b, 1>>, <<a, 1, 2>>})
    /\ x96 = (<<a, 1>> \in {<<a, 1>>, <<b, 2>>})
    /\ x97 = (<<a, 1>> \in {<<a, N - 2>>, <<b, 2>>})
    /\ x98 = (Op2(\cap, {1, 2}, {2, 3}))
    /\ x99 = (Op2(\in, 1, {2, 3}))
    /\ x100 = (Op2(\subseteq, {2}, {2, 3}))
    /\ x101 = (Op2(\notin, 4, {2, 3}))
    /\ x102 = (FALSE /\ 1)
    /\ x103 = (TRUE \/ 1)
    /\ x104 = (FALSE => 1)
    /\ x105 = (Len(lst) \div 2)
    /\ x106 = ((Len(lst) + 1) \div 2)
    /\ x107 = ((Len(lst) * 3) \div 2)
    /\ x108 = ((Len(lst) \div 1) \div 2)
    /\ x109 = ((Len(lst) - 3) \div 2)
    /\ x110 = ((N - 6) \div 2)
    /\ x111 = ((0 - Len(lst)) \div 3)
    /\ x112 = ((-N) \div 2)
    /\ x113 = (N \div 2)
    /\ x114 = (1 \notin Nat)
    /\ x115 = (-1 \notin Nat)
    /\ x116 = (N \notin STRING \cup {3})
    /\ x117 = ("p" \in STRING)
    /\ x118 = ("p" \in STRING \ {"q"})
    /\ x119 = ({"p"} \subseteq STRING)
    /\ x120 = ((IF N = 3 THEN {1, 2} ELSE {2, 3}) \cup {{} : i \in {}})
    /\ x121 = ([k \in {2, 5} |-> k])
    /\ x122 = ([k \in {{1}, {2}} |-> k])
    /\ x123 = (<<One(4), One(5)>>)
    /\ x124 = ({} \in {{}, {1}})
    /\ x125 = ((N = 3 /\ (N = 3 /\ (N = 3 /\ (N = 4 \/ N = 3)))))
    /\ x126 = (1 .. 3 \cup {5})
    /\ x127 = (CHOOSE t \in {<<1, 2>>, <<3, 4>>} : t[1] = 3)
    /\ x128 = ({t \in {<<1, 2>>, <<3, 4>>} : t = two})
    /\ x129 = (UNION {{{1}}, {{}}})
    /\ x130 = (UNION {{<<1, 2>>}, {lst}})
    /\ x131 = (UNION {})
    /\ x132 = (UNION {{}})
    /\ x133 = (SUBSET {})
    /\ x134 = (SUBSET {{}})
Next == UNCHANGED <<x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14,
    x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28,
    x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42,
    x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56,
    x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70,
    x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84,
    x85, x86, x87, x88, x89, x90, x91, x92, x93, x94, x95, x96, x97, x98,
    x99, x100, x101, x102, x103, x104, x105, x106, x107, x108, x109, x110, x111, x112,
    x113, x114, x115, x116, x117, x118, x119, x120, x121, x122, x123, x124, x125, x126,
    x127, x128, x129, x130, x131, x132, x133, x134>>
====

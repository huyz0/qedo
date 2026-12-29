---- MODULE M ----
\* Names that the import would like to give itself.
EXTENDS Integers, Sequences, TLC
CONSTANTS N, a
Words == {"x", "r", "t", "i", "k", "m", "l", "f", "g", "v", "a", "no_value"}
pair == <<"t", "m">>
list == IF N > 2 THEN <<"l", "i">> ELSE <<>>
map == [w \in {"k", "m"} |-> 1]
rec == [x |-> "g", r |-> "f"]
VARIABLES x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22

Init ==
    /\ x1 = ([k \in {"x", "r"} |-> 1] = [x |-> 1, r |-> 1])
    /\ x2 = ([{"x", "k"} -> {1}] = {[x |-> 1, k |-> 1]})
    /\ x3 = (<<"t", "l">> = [i \in 1..2 |-> IF i = 1 THEN "t" ELSE "l"])
    /\ x4 = Append(<<"m">>, "i")
    /\ x5 = (pair \o list)
    /\ x6 = {pair, list}
    /\ x7 = SubSeq(list, 1, 1)
    /\ x8 = ([list EXCEPT ![1] = "f"])
    /\ x9 = ([map EXCEPT !["k"] = @ + 1])
    /\ x10 = ([rec EXCEPT !.r = "r"])
    /\ x11 = (map @@ ("g" :> 2))
    /\ x12 = (rec = [k \in {"x", "r"} |-> "f"])
    /\ x13 = (UNION {{w, "x"} : w \in Words})
    /\ x14 = (Words \X {"a"})
    /\ x15 = (pair \in Seq(STRING))
    /\ x16 = (rec \in [x : STRING, r : {"f"}])
    /\ x17 = (map \in [{"k", "m"} -> Nat])
    /\ x18 = [<<v, w>> \in {pair} |-> v]
    /\ x19 = (CASE "x" = "r" -> "a" [] N = 3 -> "no_value")
    /\ x20 = {<<k, i>> \in Words \X {"t"} : k = i}
    /\ x21 = SelectSeq(list, LAMBDA l : l = "l")
    /\ x22 = (list @@ <<"x", "x", "x">>)
Next == UNCHANGED <<x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22>>
====

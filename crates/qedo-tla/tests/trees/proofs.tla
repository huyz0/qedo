---- MODULE proofs ----
THEOREM a OBVIOUS
THEOREM a PROOF OMITTED
THEOREM a BY b, MODULE M DEF c, MODULE N
THEOREM a PROOF BY ONLY b
THEOREM a BY DEF b
THEOREM a BY
THEOREM a BY (b), \A c : c DEF +, F
USE {b}
THEOREM ASSUME a, NEW b, NEW CONSTANT c \in S, CONSTANT F(_), NEW VARIABLE v, VARIABLE w,
               STATE s, NEW ACTION t, TEMPORAL u, NEW _+_, l :: ASSUME d PROVE e
        PROVE  f
THEOREM ASSUME 1 = 1, NEW a, a + b PROVE c
THEOREM Boxed == []ASSUME a []PROVE b
THEOREM Steps == a
<1> USE b DEF c
<1> HIDE b
<1> INSTANCE M
<1> DEFINE d == 1
           e[i \in S] == i
<1> h == 2
    LOCAL k == 3
<1> F(a) == 1
<1> a ++ b == 1
<1> ~ a == 1
<1> a ^+ == 1
<1>1. a
  <2>1. b BY <1>1
  <2>a. QED BY <2>1, <1>1
<1>2 HAVE a
<1>3... TAKE x, y
<1>4. TAKE x \in S, <<y, z>> \in T
<1>5. WITNESS 1, 2 \in S
<1>6. PICK x : x
  OBVIOUS
<1>7. PICK x \in S, y \in T : x = y
  <2> QED OBVIOUS
<1>8. CASE a
  PROOF
  <3>* b
  <3>- QED
<1>... a
<1>- a
<1>-.. a
<1>* a
<1>_a_1 a BY <1>_a_1
<1>9. SUFFICES ASSUME a PROVE b
  <2>1. a
  <*>2. b BY <*>1
  <*> QED
<1>10. SUFFICES b
  <+>1. a
    <+> QED
  <2> QED
<1> QED
THEOREM Same == a
<*>1. a
<*>2. b BY <*>1
<*> QED
After == 1
====

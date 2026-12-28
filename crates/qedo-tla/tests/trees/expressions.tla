---- MODULE expressions ----
Numbers == <<0, 007, 1.5, \b101, \O17, \hFf>>
Strings == <<"", "a b", "\"\\\n\t\r\f", "(* no comment *)">>
Names == <<x, _a, __a_, 1_2_a, 1a, 1_a, a_, WFx, S_, x1, TRUE>>
Calls == F(1, G(x), +, ~, -, -., LAMBDA a, b : a, ^#)
Symbols == +(1, 2) + F(-1, ~a, -b)
Selected == A!B(1)!C!2!<<!>>!:!@!~!(3, 4)!+(5, 6)
Unequal == F(A!=, A!=(1, 2)) \/ F(A!=)
Choice == IF a THEN b ELSE IF c THEN d ELSE e + 1
Cases == CASE a -> 1 [] b -> 2 [] OTHER -> 3
[] b == 1
CaseInCase == CASE a -> CASE b -> 1 [] c -> 2
Locals == LET a == 1  F(b) == b  RECURSIVE G(_)  G(c) == G(c)  I == INSTANCE M IN a
Quantifiers == \A a, b \in S, <<c, d>> \in T : \E e : \AA f : \EE g, h : \A i, j, k : a
Spelled == \forall a \in S : \exists b : a
Choose == CHOOSE a \in S : CHOOSE <<b, c>> \in T : CHOOSE d : a
Sets == <<{}, {1}, {1, 2}, {x \in S}, {x \in S, 2}, {<<a, b>> \in S}, {x}, {x, y},
          {1 \in S}, {x, 1 \in S}, {<< <<1>> \in S >>}, [f EXCEPT ![1] = {<<@, a>> \in S, @ \in S}]>>
Angles == <<{<<b, <<A>>_v>> \in S}, {<<<<A>>_v, 1>> \in S}, [<<b, <<A>>_v>> \in S -> T],
            f[<<b, <<A>>_v>> \in S], {<<a!<<, b>> \in S}, {<<A>>_v}>>
Filters == <<{x \in S : x > 1}, {<<x, y>> \in S : x > y}>>
Each == <<{x + 1 : x \in S}, {<<x, y>> : x \in S, y \in T}, {(x \in S) : x \in T}>>
Tuples == << <<>>, <<1>>, <<1, <<2>>>> >>
Functions == <<[x \in S |-> x], [x, y \in S, <<a, b>> \in T |-> x], [S -> T]>>
Records == <<[a |-> 1, b |-> 2], [a : S, b : T], [IF |-> 1], r.a.IF>>
Excepts == [f EXCEPT ![1] = @ + 1, ![2, 3].a["b"] = 4, !.c.LET = 5]
Actions == <<[A]_x, [A]_<<x, y>>, <<A>>_(x + y), [A]_I!x, [A]_I(1)!x, [A]_[a |-> x], <<A>>_{x}>>
Fair == WF_x(A) /\ SF_<<x, y>>(A) /\ WF_(x)(A) /\ WF_f(1)(A) /\ WF_I!x(A)
Labels == (_l :: a)
  /\ a /\ l :: b = m(x, y) :: c + d
Brackets == ((a))
====

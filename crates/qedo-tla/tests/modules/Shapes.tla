---- MODULE Shapes ----
\* Names in every kind of expression.
EXTENDS Integers
CONSTANT S
VARIABLES v, w

Sets(x) == <<{x, v}, {y \in S : y = x}, {<<y, z>> \in S \X S : y = z}, {y + z : y \in S, z \in {x}},
  SUBSET S, UNION {S}, S \X S \X {x}, x .. v>>
Functions(x) == <<[y \in S |-> y + x], [y, z \in S, <<p, q>> \in S |-> p], [S -> {x}], [a |-> x, b |-> v],
  [a : S, b : {x}], v[x], v[x, w], v.a>>
Changed(x) == [v EXCEPT ![x] = @ + x, ![w].a[x, x] = [w EXCEPT ![x] = @], !.b = @ + @]
Again(x) == [v EXCEPT ![[w EXCEPT ![1] = @][x]] = LET y == @ IN y + x]
Logic(x) ==
  /\ \A y \in S, z \in S : \/ y = z
                           \/ y = x
  /\ \E <<y, z>> \in S : y = z
  /\ \A y : y = x
  /\ (CHOOSE y \in S : y = x) = CHOOSE y : y = x
  /\ (CHOOSE <<y, z>> \in S : y = x) = CHOOSE <<y, z>> : y = z
  /\ IF x THEN v ELSE w
  /\ CASE x -> v [] v -> w [] OTHER -> x
  /\ CASE x -> v
  /\ ~x /\ -v < 1
Lets(x) ==
  LET y == x
      f(z) == z + y
      g[z \in S] == g[z] + f(z)
      RECURSIVE r(_)
      r(z) == r(z) + y
      deep(z) == LET y2 == y + z IN y2
  IN  f(y) + g[y] + r(y) + deep(y)
Action ==
  /\ v' = w
  /\ (v + w)' = 1
  /\ UNCHANGED <<v, w>>
  /\ ENABLED (v' = w)
Spec == v = 1 /\ [][Action]_<<v, w>> /\ <><<Action>>_v /\ WF_v(Action) /\ SF_<<v>>(Action \/ v = 1)
Temporal == (v = 1 ~> w = 1) /\ \EE y : y = v
Labelled == first :: v = w
\* The same name in different places is no clash.
One == \A y \in S : y = 1
Two == \A y \in S : y = 2

Inv == /\ v = 1
       /\ w = 2 => v = 3
Parts == <<Inv!1, Inv!2, Inv!2!1, Lets(1)!:, Sets(1)!1, Sets(1)!5, Inv!: >>
====

---- MODULE M ----
\* Definitions about time that take values, conditions, steps, operators and formulas about time.
\* TLC cannot read all of these.
EXTENDS Naturals
VARIABLES x, y

vars == <<x, y>>
Up == x' = (x + 1) % 3 /\ y' = y
Flip == y' = 1 - y /\ x' = x

Behavior(init, next, v) == init /\ [][next]_v
Fair(A(_), v) == \A i \in 0..1 : WF_v(A(i))
Spec == /\ Behavior(x = 0 /\ y = 0, Up \/ Flip, vars)
        /\ Fair(LAMBDA i : IF i = 0 THEN Up ELSE Flip, vars)

Both(P, Q) == P /\ Q
Comes(P) == \A i \in 0..1 : LET now(j) == P /\ y = i IN <>now(i)
Again(P(_)) == \A i \in 0..1 : []<>P(i)
AgainStep(A) == []<>A
Same(P) == P

\* The names in here are bound again inside of the argument.
Nested == Both(Same(Same(<>(x = 2))), Both(Comes(x < 3), Same(Comes(x < 3))))
Operators == Again(LAMBDA i : x = i + 1) /\ Again(LAMBDA i : \E j \in {i} : x = j)
Steps == AgainStep(<<x = 2 /\ Up>>_x)
Deep == Again(LAMBDA i : LET z == x - i IN z = 0)
\* The instance is copied for each use, with the value that its variable stands for.
With(P, t) == LET I == INSTANCE A WITH z <- (x + t) % 3 IN P /\ I!Fine
\* All definitions of `I` have the same parameter.
Shared(P) == LET I(k) == INSTANCE A WITH z <- (x + k) % 3
                 J(k) == I(k + 1)!Low
             IN [](P => I(1)!Low) /\ \A k \in 0..1 : []<>(J(k) /\ I(k)!Below(k + 2))
Instances == With(<>(x = 2), 1) /\ With([]<>(y = 0), 2) /\ Shared(x = 0)
====

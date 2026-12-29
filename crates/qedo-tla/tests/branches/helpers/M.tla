---- MODULE M ----
\* Definitions that take variables, steps and operators, or are there twice.
EXTENDS Integers
VARIABLES x, y

Set(v, value) == v = value
Assign(v, value) == v' = value
When(test, Step) == test /\ Step
Any(Step(_)) == \E i \in 0..1 : Step(i)
With(F(_, _), a, b) == Set(x', F(a, b))
Some(limit) == \E i \in 0..limit : i > y
Either == x' = 1 \/ x' = 0

Copy == INSTANCE A WITH z <- y
Next == \/ When(x < 2, Set(x', x + 1) /\ Set(y', y))
        \/ Any(LAMBDA n : x' = n /\ Assign(y, 1 - n))
        \/ Either /\ Either /\ Some(1) /\ UNCHANGED y
        \/ With(-, 1, x) /\ UNCHANGED y
        \/ UNCHANGED x /\ Copy!Turn
Init == x = 0 /\ y = 0
====

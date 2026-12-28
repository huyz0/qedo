---- MODULE Repeated ----
\* Instances that stand here twice, and operators of instances as arguments.
EXTENDS Nameless
CONSTANT Pair(_, _)
Outer == INSTANCE Through WITH e <- 7
P(a) == INSTANCE Smaller WITH c <- a
P(b) == INSTANCE Smaller WITH c <- <<b, 1>>
Again == <<Outer!Mine, P(1)!Sum(2), LET P(l) == INSTANCE Smaller WITH c <- l IN P(3)!Sum(4)>>
Call(F(_, _)) == F(1, 2)
Deep(q, r) == INSTANCE Middle WITH d <- q, Op <- Pair
Given == <<Call(P!Sum), Call(P!Sum!1), Call(Deep!Two)>>
Hands == INSTANCE Middle WITH d <- 1, Op <- P!Id
Three(F(_, _, _)) == F(1, 2, 3)
More == Three(Deep!E!Whole)
In_front == <<\cup({D}, {x}), \X({D}, {x}), \in(D, {x}) /\ '(x) = x, =(D, x)>>
====

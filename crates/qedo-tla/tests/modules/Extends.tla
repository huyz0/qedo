---- MODULE Extends ----
\* `Base` comes in twice, and `Other` declares some of its names too.
EXTENDS Base, More, Other, TLC
CONSTANT Limit
VARIABLE small
Here == <<Limit, small, Twice(1), Extra, OnlyOther, Shown(1), Fact[2]>>
Print1 == Print(Here, Assert(TRUE, "x"))
\* `Own` is local to `Base`.
Own == Known
====

---- MODULE Nameless ----
\* Definitions that come through several instances without names.
CONSTANT D
VARIABLE x
Next == TRUE
INSTANCE Smaller WITH c <- D
Outer == INSTANCE Through WITH e <- D
Uses == <<Id(1), Sum(2), Outer!Sum(3), Outer!Id(4), Outer!Mine>>
====

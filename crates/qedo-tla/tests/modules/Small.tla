---- MODULE Small ----
CONSTANTS C, F(_)
VARIABLE x
Next == x' = F(C)
Plus(n) == F(n)
Local == INSTANCE Smaller WITH c <- C
LOCAL Secret == C
Init == x = Secret
====

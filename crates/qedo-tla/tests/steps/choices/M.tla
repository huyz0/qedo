---- MODULE M ----
\* `IF` and `CASE` that stay as they are, and those that become branches.
EXTENDS Naturals, Sequences
VARIABLES x, y, z

Init == x = 0 /\ y = 0 /\ z = 0
Whole == IF x = 0 THEN x' = 1 /\ y' = x' ELSE x' = 0 /\ UNCHANGED y
Order == IF x < 2 THEN y' = 1 /\ x' = 2 ELSE x' \in {0, 1} /\ y' = 2
\* Nothing behind this needs its value.
First == Whole /\ z' = x
\* These need it.
Needs == Whole /\ z' = x'
Asks == Whole /\ z' = 0 /\ x' = 1
\* One without `x`, so what gives it a value depends on the arm.
Some == /\ IF y = 1 THEN x' = 2 ELSE x = 0
        /\ \/ x' = 2 /\ y' = 0 /\ UNCHANGED z
           \/ y = 1 /\ UNCHANGED <<y, z>>
Two == /\ IF x = 0 THEN x' = 1 ELSE x' = 0
       /\ IF y = 0 THEN y' = 1 ELSE y' = 0
       /\ IF z = 0 THEN z' = 1 ELSE z' = 0
TwoWithValues == /\ IF x = 0 THEN x' = 1 ELSE x' = 0
                 /\ IF y = 0 THEN y' \in {1, 2} /\ z' = y' ELSE y' = 0 /\ UNCHANGED z
\* The new value of `z` only makes sense after the condition in the `IF`.
Guard == (IF y = 1 THEN x' = 2 /\ y > 1 ELSE x' = 0 /\ y # 2) /\ y' = 0 /\ z' = <<1>>[y + 1]
Same == (IF x = 0 THEN UNCHANGED y /\ x' = 1 ELSE x' = 0 /\ y' = y) /\ z' = y'
Never == IF x = 0 THEN IF y = 0 THEN x' = 2 ELSE FALSE ELSE x = 1
Inside == /\ Never
          /\ x = 0
          /\ UNCHANGED <<y, z>>
Kinds == /\ CASE x = 0 -> x' = 1 [] x = 1 -> x' = 2 [] OTHER -> x' = 0
         /\ CASE y = 0 -> y' = 1 [] y > 0 -> y' = 0
         /\ UNCHANGED z
Next == \/ First \/ Needs \/ Asks \/ (y = 1 /\ Some) \/ Two \/ TwoWithValues \/ Inside \/ Guard \/ Same \/ Kinds
        \/ (Order /\ UNCHANGED z)
Limits == x < 3 /\ y < 3 /\ z < 3
====

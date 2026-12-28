---- MODULE operators ----
Left == a + b + c
Mixed == a + b * c - d
Less == a \in b /\ c = d /\ (e # f)
Row == a /\ b /\ ~ c /\ d
Implies == a /\ b => c \/ d
Same == a \land (b \lor c)
Spelled == a <=> b
Equiv == a \equiv b
Compare == <<a <= b, a =< b, a \leq b, a >= b, a \geq b, a /= b, a # b>>
Sets == <<a \cup b, a \union b, a \cap b, a \intersect b, a \ b>>
Circles == <<a (+) b, a \oplus b, a (-) b, a (.) b, a (/) b, a (\X) b, a \circ b, a \o b>>
Product == A \X B \X C
Nested == (A \X B) \times C
Minus == - a + b - - c
Tight == a + - b
Prime == x' = x + 1 /\ f[1]' = r.a'
Chain == f[1, 2].a[b]^+^*
Boxes == [] <> ~ x
Enabled == ENABLED x /\ UNCHANGED y
Subsets == SUBSET S \cup T
Domain == DOMAIN f \cup {1}
Range == 1 .. N - 1
Leads == a ~> b
Prefixes == ~ ~ a = b
====

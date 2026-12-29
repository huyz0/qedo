---- MODULE M ----
\* Definitions under `'`, where all variables have their new values.
EXTENDS Naturals, FiniteSets
VARIABLES x, y

Three == 3
Sum == x + y
Far == Sum + Three
New(v) == v'
Add(v) == v + x
Use(Op(_), v) == Op(v)
Each[n \in 0..3] == IF n = 0 THEN x ELSE Each[n - 1] + y
RECURSIVE Up(_), Down(_)
Up(n) == IF n = 0 THEN x ELSE Down(n) + 1
Down(n) == Up(n - 1) + y
Inner == LET a == x b(n) == a + n + y IN b(a) + Use(b, 1)
Mixed(v) == LET old == x IN v + old'
Sums(q) == x + y + q
More(q) == Sums(q) + 1
I(k) == INSTANCE A WITH z <- x + k

Init == x = 0 /\ y = 1
Is(v) == x' = v % 4 /\ y' = (y + 1) % 3
Next == \/ Is(1) /\ Sum' < 5 /\ Far' # Far
        \/ Is(x + 1) /\ New(x) + New(Sum) + New(Add(x)) > 2
        \/ Is(2) /\ Use(Add, y)' = Use(Add, y') + 0 /\ Use(LAMBDA v : v + y, 1)' < 9
        \/ Is(y) /\ Each'[2] # Each[2] /\ (Each[1])' < 9
        \/ Is(Sum) /\ Up(2)' # Up(2) /\ Down(1)' < 9
        \/ Is(3) /\ Inner' # Inner /\ Mixed(y) < Mixed(y') + 9
        \/ Is(0) /\ I(y)!Big' /\ I(1)!Twice' > 0
        \/ Is(1) /\ \E n \in {Sum', 1} : n = x' /\ {m \in {1, 2} : m > Add(m)'} = {}
        \/ Is(1) /\ (LET s == Sum' t(n) == n + Sum IN t(s)) > 2 /\ (LET s == Sum IN s)' > 1
        \/ Is(2) /\ Sums(Sums(1))' < 9 /\ Sums(More(1))' # 1 /\ Use(LAMBDA q : Sums(q) + 1, Sums(1))' > 0
        \/ \E n \in {1, 2} : x' = n /\ y' = (IF LET A == x' = n IN ENABLED (A /\ UNCHANGED y) THEN 1 ELSE 0)
        \/ Is(1) /\ \A n \in {1, 2} : LET own(q) == Sums(q) + n IN own(own(1))' > (LET E == ENABLED (x' = n) IN 3)
        \/ \E n \in {1, 2} : x' = n /\ y' = (IF LET A == x' = n  E == ENABLED (A /\ UNCHANGED y) IN E THEN 2 ELSE 0)
Limits == x < 4 /\ y < 3
====

-------------------- MODULE collections_of_several_types --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none, red, blue

VARIABLES pair, row, sets, by
vars == <<pair, row, sets, by>>

TypeOK ==
    /\ (Len(pair) = 2 /\ (pair[1] \notin {red, blue} /\ (\A x \in pair[1]: x \in 0..1)) /\ pair[2] \in 0..1) \/ pair \in {red, blue} \X (0..1)
    /\ (Len(row) <= 2 /\ (\A i \in DOMAIN row: row[i] \notin {red, blue} /\ (\A x \in row[i]: x \in 0..1))) \/ (Len(row) <= 2 /\ row \in Seq({red, blue}))
    /\ (\A x \in sets: x \notin {red, blue} /\ (\A x_1 \in x: x_1 \in 0..1)) \/ sets \in SUBSET {red, blue}
    /\ (DOMAIN by = 0..1 /\ (\A k \in DOMAIN by: by[k] \notin {red, blue} /\ (\A x \in by[k]: x \in 0..1))) \/ by \in [0..1 -> {red, blue}]

Init ==
    /\ pair = <<{1}, 0>>
    /\ row = <<{1}>>
    /\ sets = {{1}}
    /\ by = (1 :> {1}) @@ (0 :> {})

Names ==
    /\ pair' = <<red, 0>>
    /\ row' = <<red>>
    /\ sets' = {red}
    /\ by' = (1 :> red) @@ (0 :> red)

Sets ==
    /\ pair' = <<{}, 1>>
    /\ row' = <<>>
    /\ sets' = {}
    /\ by' = (1 :> {}) @@ (0 :> {0})

Next ==
    \/ Names
    \/ Sets

Spec == Init /\ [][Next]_vars

\* pair
pair_2 == pair # <<red, 0>>

\* row
row_2 == row # <<red>>

\* sets
sets_2 == sets # {red}

\* map
map == by # (1 :> red) @@ (0 :> red)
============================================================================

---- collections_of_several_types.cfg
SPECIFICATION Spec
CONSTANT none = none
CONSTANT red = red
CONSTANT blue = blue
CHECK_DEADLOCK FALSE
INVARIANT TypeOK
INVARIANT pair_2
INVARIANT row_2
INVARIANT sets_2
INVARIANT map

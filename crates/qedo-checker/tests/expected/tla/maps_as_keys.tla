-------------------- MODULE maps_as_keys --------------------
\* 
\* Written by `qedo export --tla`.
EXTENDS Integers, Sequences, FiniteSets, Bags, TLC

CONSTANT none

\* The maps with some of the keys.
Partial(keys, values) == UNION {[S -> values]: S \in SUBSET keys}

VARIABLES l, t
vars == <<l, t>>

TypeOK ==
    /\ Len(l) <= 2 /\ (\A i \in DOMAIN l: DOMAIN l[i] = Partial(0..0, 0..1) /\ (\A k \in DOMAIN l[i]: l[i][k] \in 0..1))
    /\ DOMAIN t = Partial(0..0, 0..1) /\ (\A k \in DOMAIN t: t[k] \in 0..1)

Init ==
    /\ l = <<>>
    /\ t = [x \in {<<>>, (0 :> 0), (0 :> 1)} |-> 0]

Set ==
    /\ t' = [t EXCEPT ![<<>>] = 1, ![(0 :> 1)] = [t EXCEPT ![<<>>] = 1][<<>>]]
    /\ UNCHANGED l

Lacks ==
    /\ LET new_l == <<t, (CHOOSE y \in {(CHOOSE y_1 \in {[k \in {pair[1]: pair \in x_1} |-> (CHOOSE pair \in x_1: pair[1] = k)[2]]: x_1 \in {{<<<<>>, x[old]>>: old \in DOMAIN x}}}: TRUE): x \in {(({} :> 1))}}: TRUE)>>
       IN  /\ Assert(Len(new_l) <= 2 /\ (\A i \in DOMAIN new_l: DOMAIN new_l[i] = Partial(0..0, 0..1) /\ (\A k \in DOMAIN new_l[i]: new_l[i][k] \in 0..1)), "l would leave its type")
           /\ l' = <<>>
           /\ UNCHANGED t

Next ==
    \/ Set
    \/ Lacks

Spec == Init /\ [][Next]_vars
============================================================

---- maps_as_keys.cfg
SPECIFICATION Spec
CONSTANT none = none
INVARIANT TypeOK

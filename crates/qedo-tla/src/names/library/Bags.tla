------------------------------- MODULE Bags -------------------------------
\* Bags as functions from their elements to numbers above zero. Written for Qedo.
EXTENDS TLC
LOCAL INSTANCE Integers

IsABag(B) == \A e \in DOMAIN B : B[e] \in Nat \ {0}

BagToSet(B) == DOMAIN B

SetToBag(S) == [e \in S |-> 1]

BagIn(e, B) == e \in DOMAIN B /\ B[e] > 0

EmptyBag == <<>>

CopiesIn(e, B) == IF e \in DOMAIN B THEN B[e] ELSE 0

B1 (+) B2 == [e \in DOMAIN B1 \cup DOMAIN B2 |-> CopiesIn(e, B1) + CopiesIn(e, B2)]

B1 (-) B2 ==
  [e \in {e \in DOMAIN B1 : B1[e] > CopiesIn(e, B2)} |-> B1[e] - CopiesIn(e, B2)]

B1 \sqsubseteq B2 == \A e \in DOMAIN B1 : B1[e] <= CopiesIn(e, B2)

\* The sum of `F(e)` for all `e` in `All`.
LOCAL Sum(F(_), All) ==
  LET RECURSIVE From(_)
      From(S) == IF S = {} THEN 0
                 ELSE LET e == CHOOSE e \in S : TRUE IN F(e) + From(S \ {e})
  IN From(All)

BagCardinality(B) == Sum(LAMBDA e : B[e], DOMAIN B)

BagUnion(S) ==
  [e \in UNION {DOMAIN B : B \in S} |-> Sum(LAMBDA B : CopiesIn(e, B), S)]

SubBag(B) ==
  LET RECURSIVE From(_)
      From(S) ==
        IF S = {} THEN {EmptyBag}
        ELSE LET e == CHOOSE e \in S : TRUE
                 rest == From(S \ {e})
             IN  rest \cup {(e :> n) @@ b : n \in 1..B[e], b \in rest}
  IN  From(DOMAIN B)

BagOfAll(F(_), B) ==
  [e \in {F(d) : d \in DOMAIN B} |-> Sum(LAMBDA d : B[d], {d \in DOMAIN B : F(d) = e})]
=============================================================================

---- MODULE Flat ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, Bags, TLC
CONSTANT N_0
D0_Named_0 == ((N_0) > (2))
ASSUME D0_Named_0
D1__0 == PrintT(<<"sets", {lx_28 \in ((0) .. (N_0)) : ((lx_28) > (1))}, {((lx_29) + (ly_30)) : lx_29, ly_30 \in ((1) .. (2))}, (SUBSET ({1, 2})), (UNION ({{1}, {2}}))>>)
ASSUME D1__0
D2__0 == PrintT(<<"tuples", {((la_24) + (lb_25)) : <<la_24, lb_25>> \in {<<1, 2>>, <<3, 4>>}}, {<<lc_26, ld_27>> \in (({1}) \X ({2, 3})) : ((ld_27) > (2))}>>)
ASSUME D2__0
D3__0 == PrintT(<<"records", [a |-> 1, b |-> "x"], [a : {1, 2}, b : {TRUE}], (([a |-> [b |-> 3]]).a).b>>)
ASSUME D3__0
D4__0 == PrintT(<<"changes", [[a |-> 1, b |-> <<5, 6>>] EXCEPT !.a = ((@) + (1)), !.b[2] = ((@) * (N_0))], [[lx_22 \in ((1) .. (2)) |-> lx_22] EXCEPT ![1] = (LET D34_q_0 == @  IN ((D34_q_0) - (7)))]>>)
ASSUME D4__0
D5__0 == PrintT(<<"choose", (CHOOSE lx_17 \in ((1) .. (9)) : ((((lx_17) * (lx_17))) = (49))), (CHOOSE <<le_18, lf_19>> \in {<<1, 5>>, <<2, 6>>} : ((le_18) = (2)))>>)
ASSUME D5__0
D6__0 == PrintT(<<"cases", (CASE (((N_0) = (1))) -> ("one") [] (((N_0) = (3))) -> ("three")), (CASE (FALSE) -> (1) [] OTHER -> (2)), (IF ((N_0) > (2)) THEN 1 ELSE 2)>>)
ASSUME D6__0
D7__0 == PrintT(<<"signs", (-(N_0)), ((7) - ((-(2)))), ((2) ^ (5)), ((7) \div (2)), (((-(7))) % (3)), ((<<1>>) \o (<<2>>)), ((((1) :> (2))) @@ (((3) :> (4)))), ((1) .. (3))>>)
ASSUME D7__0
D8__0 == PrintT(<<"functions", [{1} -> {2, 3}], (DOMAIN (<<4, 5>>)), ([lx_13, ly_14 \in ((1) .. (2)) |-> ((lx_13) * (ly_14))])[2, 2], [<<lg_15, lh_16>> \in {<<1, 2>>} |-> ((lg_15) - (lh_16))]>>)
ASSUME D8__0
D9__0 == PrintT(<<"words", BOOLEAN, ((TRUE) /\ (FALSE)), ((TRUE) => (FALSE)), (~ (TRUE)), (("a") \in (STRING)), ((1) \notin ({1})), (({1}) \subseteq ({1, 2})), (({1, 2}) \ ({1}))>>)
ASSUME D9__0
D10__0 == (\A lx_10 \in ((1) .. (2)), ly_11 \in {3} : (\E lz_12 \in ((1) .. (5)) : ((((((lz_12) = (((lx_10) + (ly_11))))) /\ (((((lz_12) > (3))) \/ (FALSE))))))))
ASSUME D10__0
D20_Fold_0(lOp_2(_, _), lstart_3, lset_4) == (LET RECURSIVE D24_Go_0(_, _) D24_Go_0(lsum_7, lleft_8) == (IF ((lleft_8) = ({})) THEN lsum_7 ELSE (LET D25_x_0 == (CHOOSE lx_9 \in lleft_8 : TRUE)  IN D24_Go_0(lOp_2(lsum_7, D25_x_0), ((lleft_8) \ ({D25_x_0})))))  IN D24_Go_0(lstart_3, lset_4))
D21_Fact_0 == (LET lFact_5[ln_6 \in ((0) .. (5))] == (IF ((ln_6) = (0)) THEN 1 ELSE ((ln_6) * ((lFact_5)[((ln_6) - (1))]))) IN lFact_5)
D11__0 == PrintT(<<"folds", D20_Fold_0(LAMBDA la_0, lb_1 : ((la_0) + (lb_1)), 0, ((1) .. (4))), D20_Fold_0(+, 1, ((1) .. (4))), D20_Fold_0(\cup, {}, {{1}, {2}}), (D21_Fact_0)[5]>>)
ASSUME D11__0
D12__0 == PrintT(<<"bags", BagToSet(SetToBag({1, 2})), Len(<<1, 2>>), Cardinality({1, 1}), D0_Named_0>>)
ASSUME D12__0
====

---- MODULE Flat ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, Bags, TLC
CONSTANT N_0
D0_Named_0 == ((N_0) > (2))
ASSUME D0_Named_0
D1__0 == PrintT(<<"sets", {lx_31 \in ((0) .. (N_0)) : ((lx_31) > (1))}, {((lx_32) + (ly_33)) : lx_32, ly_33 \in ((1) .. (2))}, (SUBSET ({1, 2})), (UNION ({{1}, {2}}))>>)
ASSUME D1__0
D2__0 == PrintT(<<"tuples", {((la_27) + (lb_28)) : <<la_27, lb_28>> \in {<<1, 2>>, <<3, 4>>}}, {<<lc_29, ld_30>> \in (({1}) \X ({2, 3})) : ((ld_30) > (2))}>>)
ASSUME D2__0
D3__0 == PrintT(<<"records", [a |-> 1, b |-> "x"], [a : {1, 2}, b : {TRUE}], (([a |-> [b |-> 3]]).a).b>>)
ASSUME D3__0
D4__0 == PrintT(<<"changes", [[a |-> 1, b |-> <<5, 6>>] EXCEPT !.a = ((@) + (1)), !.b[2] = ((@) * (N_0))], [[lx_25 \in ((1) .. (2)) |-> lx_25] EXCEPT ![1] = (LET D34_q_0 == @  IN ((D34_q_0) - (7)))]>>)
ASSUME D4__0
D5__0 == PrintT(<<"choose", (CHOOSE lx_20 \in ((1) .. (9)) : ((((lx_20) * (lx_20))) = (49))), (CHOOSE <<le_21, lf_22>> \in {<<1, 5>>, <<2, 6>>} : ((le_21) = (2)))>>)
ASSUME D5__0
D6__0 == PrintT(<<"cases", (CASE (((N_0) = (1))) -> ("one") [] (((N_0) = (3))) -> ("three")), (CASE (FALSE) -> (1) [] OTHER -> (2)), (IF ((N_0) > (2)) THEN 1 ELSE 2)>>)
ASSUME D6__0
D7__0 == PrintT(<<"signs", (-(N_0)), ((7) - ((-(2)))), ((2) ^ (5)), ((7) \div (2)), (((-(7))) % (3)), ((<<1>>) \o (<<2>>)), ((((1) :> (2))) @@ (((3) :> (4)))), ((1) .. (3))>>)
ASSUME D7__0
D8__0 == PrintT(<<"functions", [{1} -> {2, 3}], (DOMAIN (<<4, 5>>)), ([lx_16, ly_17 \in ((1) .. (2)) |-> ((lx_16) * (ly_17))])[2, 2], [<<lg_18, lh_19>> \in {<<1, 2>>} |-> ((lg_18) - (lh_19))]>>)
ASSUME D8__0
D9__0 == PrintT(<<"words", BOOLEAN, ((TRUE) /\ (FALSE)), ((TRUE) => (FALSE)), (~ (TRUE)), (("a") \in (STRING)), ((1) \notin ({1})), (({1}) \subseteq ({1, 2})), (({1, 2}) \ ({1}))>>)
ASSUME D9__0
D10__0 == (\A lx_13 \in ((1) .. (2)), ly_14 \in {3} : (\E lz_15 \in ((1) .. (5)) : ((((((lz_15) = (((lx_13) + (ly_14))))) /\ (((((lz_15) > (3))) \/ (FALSE))))))))
ASSUME D10__0
D20_Fold_0(lOp_5(_, _), lstart_6, lset_7) == (LET RECURSIVE D24_Go_0(_, _) D24_Go_0(lsum_10, lleft_11) == (IF ((lleft_11) = ({})) THEN lsum_10 ELSE (LET D25_x_0 == (CHOOSE lx_12 \in lleft_11 : TRUE)  IN D24_Go_0(lOp_5(lsum_10, D25_x_0), ((lleft_11) \ ({D25_x_0})))))  IN D24_Go_0(lstart_6, lset_7))
D21_Fact_0 == (LET lFact_8[ln_9 \in ((0) .. (5))] == (IF ((ln_9) = (0)) THEN 1 ELSE ((ln_9) * ((lFact_8)[((ln_9) - (1))]))) IN lFact_8)
D11__0 == PrintT(<<"folds", D20_Fold_0(LAMBDA la_3, lb_4 : ((la_3) + (lb_4)), 0, ((1) .. (4))), D20_Fold_0(+, 1, ((1) .. (4))), D20_Fold_0(\cup, {}, {{1}, {2}}), (D21_Fact_0)[5]>>)
ASSUME D11__0
D13_SetToBag_0(lS_0) == [le_2 \in lS_0 |-> 1]
D14_BagToSet_0(lB_1) == (DOMAIN (lB_1))
D12__0 == PrintT(<<"bags", D14_BagToSet_0(D13_SetToBag_0({1, 2})), Len(<<1, 2>>), Cardinality({1, 1}), D0_Named_0>>)
ASSUME D12__0
====

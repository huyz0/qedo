---- MODULE Flat ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, Bags, TLC
CONSTANT N_0
CONSTANT Q_1
CONSTANT One_2
CONSTANT Set_3
CONSTANT Op_4(_)
CONSTANT Named_7
VARIABLES v_8
D0_Init_0 == ((v_8) = (0))
R_250_INIT == D0_Init_0
D18_ThreeN_0 == ((N_0) + (3))
D19_Double_0(lx_10) == ((lx_10) * (2))
D21_BigK_0 == ((N_0) + (50))
D22_NewF_0(la_11, lb_12) == ((((la_11) * (lb_12))) + (D21_BigK_0))
D40_Hide_0 == 80
D23_UsesHidden_0 == ((D40_Hide_0) + (N_0))
D24_UsesK_0(lx_13) == ((((D21_BigK_0) + (N_0))) + (lx_13))
D39_Few_0 == ((0) .. (4))
D25_SmallNat_0 == {lx_21 \in ((0) .. (9)) : ((lx_21) \in (D39_Few_0))}
D27_IK_0 == 7
D36_IBigK_0 == ((100) + (50))
D28_IF_0(lx_14, ly_15) == ((((lx_14) + (ly_15))) + (D36_IBigK_0))
D38_IHide_0 == 80
D29_IUsesHidden_0 == ((D38_IHide_0) + (100))
D30_IUsesK_0(lx_16) == ((((D36_IBigK_0) + (100))) + (lx_16))
D35_IFew_0 == ((0) .. (4))
D31_ISmallNat_0 == {lx_20 \in ((0) .. (9)) : ((lx_20) \in (D35_IFew_0))}
D32_GetN_0(lx_17) == <<Q_1, 11, lx_17>>
D33_FromI_0(ln_18, lx_19) == <<"new", ln_18, lx_19, N_0>>
D1_Next_0 == (((((v_8)') = (((1) - (v_8))))) /\ (PrintT(<<"constants", N_0, One_2, Set_3, Op_4(4), D18_ThreeN_0, D19_Double_0(5), Named_7>>)) /\ (PrintT(<<"main", D21_BigK_0, D22_NewF_0(2, 3), D23_UsesHidden_0, D24_UsesK_0(1), D25_SmallNat_0, 70>>)) /\ (PrintT(<<"instance", D27_IK_0, D28_IF_0(2, 3), D29_IUsesHidden_0, D30_IUsesK_0(1), D31_ISmallNat_0>>)) /\ (PrintT(<<"names", D32_GetN_0(1), D33_FromI_0(5, 2)>>)))
R_260_NEXT == D1_Next_0
D2_Inv_0 == ((v_8) \in ({0, 1}))
R_276_INVARIANT == D2_Inv_0
D3_Limit_0 == ((v_8) < (5))
R_319_CONSTRAINT == D3_Limit_0
D4_Steps_0 == (((v_8)') < (5))
R_343_ACTION_CONSTRAINT == D4_Steps_0
D5_See_0 == <<v_8, One_2>>
R_289_VIEW == D5_See_0
D7_Permutations_0(lS_0) == (LET RECURSIVE D13_Row_0(_) D13_Row_0(lT_6) == (IF ((lT_6) = ({})) THEN <<>> ELSE (LET D14_x_0 == (CHOOSE lx_7 \in lT_6 : TRUE)  IN ((<<D14_x_0>>) \o (D13_Row_0(((lT_6) \ ({D14_x_0}))))))) D10_first_0 == D13_Row_0(lS_0) D9_Place_0(lx_4) == (CHOOSE li_5 \in ((1) .. (Len(D10_first_0))) : (((D10_first_0)[li_5]) = (lx_4))) RECURSIVE D8_Rows_0(_) D8_Rows_0(lT_2) == (IF ((lT_2) = ({})) THEN {<<>>} ELSE (UNION ({{((<<lx_8>>) \o (lr_9)) : lr_9 \in D8_Rows_0(((lT_2) \ ({lx_8})))} : lx_8 \in lT_2})))  IN {[lx_3 \in lS_0 |-> (lr_1)[D9_Place_0(lx_3)]] : lr_1 \in D8_Rows_0(lS_0)})
D6_Swaps_0 == D7_Permutations_0(Set_3)
R_302_SYMMETRY == D6_Swaps_0
====

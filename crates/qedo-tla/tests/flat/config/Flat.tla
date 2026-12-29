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
D10_ThreeN_0 == ((N_0) + (3))
D11_Double_0(lx_0) == ((lx_0) * (2))
D13_BigK_0 == ((N_0) + (50))
D14_NewF_0(la_1, lb_2) == ((((la_1) * (lb_2))) + (D13_BigK_0))
D33_Hide_0 == 80
D15_UsesHidden_0 == ((D33_Hide_0) + (N_0))
D16_UsesK_0(lx_3) == ((((D13_BigK_0) + (N_0))) + (lx_3))
D32_Few_0 == ((0) .. (4))
D17_SmallNat_0 == {lx_11 \in ((0) .. (9)) : ((lx_11) \in (D32_Few_0))}
D19_IK_0 == 7
D29_IBigK_0 == ((100) + (50))
D20_IF_0(lx_4, ly_5) == ((((lx_4) + (ly_5))) + (D29_IBigK_0))
D31_IHide_0 == 80
D21_IUsesHidden_0 == ((D31_IHide_0) + (100))
D22_IUsesK_0(lx_6) == ((((D29_IBigK_0) + (100))) + (lx_6))
D28_IFew_0 == ((0) .. (4))
D23_ISmallNat_0 == {lx_10 \in ((0) .. (9)) : ((lx_10) \in (D28_IFew_0))}
D24_GetN_0(lx_7) == <<Q_1, 11, lx_7>>
D25_FromI_0(ln_8, lx_9) == <<"new", ln_8, lx_9, N_0>>
D1_Next_0 == (((((v_8)') = (((1) - (v_8))))) /\ (PrintT(<<"constants", N_0, One_2, Set_3, Op_4(4), D10_ThreeN_0, D11_Double_0(5), Named_7>>)) /\ (PrintT(<<"main", D13_BigK_0, D14_NewF_0(2, 3), D15_UsesHidden_0, D16_UsesK_0(1), D17_SmallNat_0, 70>>)) /\ (PrintT(<<"instance", D19_IK_0, D20_IF_0(2, 3), D21_IUsesHidden_0, D22_IUsesK_0(1), D23_ISmallNat_0>>)) /\ (PrintT(<<"names", D24_GetN_0(1), D25_FromI_0(5, 2)>>)))
R_260_NEXT == D1_Next_0
D2_Inv_0 == ((v_8) \in ({0, 1}))
R_276_INVARIANT == D2_Inv_0
D3_Limit_0 == ((v_8) < (5))
R_319_CONSTRAINT == D3_Limit_0
D4_Steps_0 == (((v_8)') < (5))
R_343_ACTION_CONSTRAINT == D4_Steps_0
D5_See_0 == <<v_8, One_2>>
R_289_VIEW == D5_See_0
D6_Swaps_0 == Permutations(Set_3)
R_302_SYMMETRY == D6_Swaps_0
====

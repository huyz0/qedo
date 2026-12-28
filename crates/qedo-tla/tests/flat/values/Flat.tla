---- MODULE Flat ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, Bags, TLC
CONSTANT One_0
CONSTANT Same_1
CONSTANT Given_3
CONSTANT Whole_4
VARIABLES v_6
D0_Init_0 == ((v_6) = (0))
R_120_INIT == D0_Init_0
D6_NumberGet_0 == 7
D7_TextGet_0 == "text"
D8_ConstantGet_0 == One_0
D22_Next3_0(ln_15) == ((ln_15) + (3))
D40_AppliedC_0 == D22_Next3_0(3)
D9_AppliedGet_0 == D40_AppliedC_0
D3_Two_0 == 2
D10_NameGet_0 == D3_Two_0
D39_SumC_0 == ((One_0) + (D3_Two_0))
D11_SumGet_0 == D39_SumC_0
D30_Add_0(la_23, lb_24) == ((la_23) + (lb_24))
D13_NumberUse_0(lx_0, ly_1) == D30_Add_0(lx_0, ly_1)
D38_TextF_0(la_27, lb_28) == <<la_27, lb_28, One_0>>
D14_TextUse_0(lx_2, ly_3) == D38_TextF_0(lx_2, ly_3)
D15_ConstantUse_0(lx_4, ly_5) == ((lx_4) + (ly_5))
D16_NameUse_0(lx_6, ly_7) == D30_Add_0(lx_6, ly_7)
D17_SumUse_0(lx_8, ly_9) == ((lx_8) - (ly_9))
D18_AppliedUse_0(lx_10, ly_11) == ((lx_10) \o (ly_11))
D36_UnionC_0 == (({One_0}) \cup ({D3_Two_0}))
D19_UnionGet_0 == D36_UnionC_0
D20_ParamGet_0(lp_12) == lp_12
D34_ParamF_0(lp_12, la_25, lb_26) == ((la_25) + (((lb_26) * (lp_12))))
D21_ParamUse_0(lp_12, lx_13, ly_14) == D34_ParamF_0(lp_12, lx_13, ly_14)
D33_ItemC_0(lp_16, lG_17(_)) == lG_17(lp_16)
D23_ItemGet_0(lp_16, lG_17(_)) == D33_ItemC_0(lp_16, lG_17)
D32_CallC_0(lp_18) == D30_Add_0(lp_18, 1)
D24_CallGet_0(lp_18) == D32_CallC_0(lp_18)
D25_CallUse_0(lp_18, lx_19, ly_20) == D30_Add_0(lx_19, ly_20)
D29_ThroughC_0 == D20_ParamGet_0(40)
D26_ThroughGet_0 == D29_ThroughC_0
D27_InsideGet_0 == D6_NumberGet_0
D28_InsideUse_0(lx_21, ly_22) == D14_TextUse_0(lx_21, ly_22)
D1_Next_0 == (((((v_6)') = (((1) - (v_6))))) /\ (PrintT(<<"values", D6_NumberGet_0, D7_TextGet_0, D8_ConstantGet_0, D9_AppliedGet_0, D10_NameGet_0, D11_SumGet_0>>)) /\ (PrintT(<<"used", D13_NumberUse_0(1, 2), D14_TextUse_0(1, 2), D15_ConstantUse_0(1, 2), D16_NameUse_0(1, 2), D17_SumUse_0(1, 2)>>)) /\ (PrintT(<<"lists", D18_AppliedUse_0(<<1>>, <<2>>)>>)) /\ (PrintT(<<"language", D19_UnionGet_0>>)) /\ (PrintT(<<"with", D20_ParamGet_0(3), D21_ParamUse_0(3, 1, 2), D23_ItemGet_0(4, D22_Next3_0), D24_CallGet_0(5), D25_CallUse_0(5, 1, 2)>>)) /\ (PrintT(<<"through", D26_ThroughGet_0, D27_InsideGet_0, D28_InsideUse_0(1, 2)>>)) /\ (PrintT(<<"given", Same_1, Given_3, Whole_4>>)))
R_130_NEXT == D1_Next_0
D2_Is_0 == ((D3_Two_0) < (3))
R_145_INVARIANT == D2_Is_0
====

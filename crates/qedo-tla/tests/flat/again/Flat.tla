---- MODULE Flat ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, Bags, TLC
CONSTANT a_3
CONSTANT b_4
VARIABLES x_0, y_1, w_2, v_5, free_30, free_29, free_24, free_23
D0_Init_0 == ((((((((v_5) = (1))) /\ (((x_0) = (1))))) /\ (((y_1) = (1))))) /\ (((w_2) = (1))))
R_5_INIT == D0_Init_0 /\ free_30 = 0 /\ free_29 = 0 /\ free_24 = 0 /\ free_23 = 0
D27_JID_0 == (ENABLED (((free_30') = (5))))
D30_Jy_1 == 3
D28_JIE_0 == (ENABLED (((((free_29') = (<<9>>))) /\ ((free_30' = D30_Jy_1)))))
D26_JIPass_0 == <<D27_JID_0, D28_JIE_0>>
D3_JBoth_0 == D26_JIPass_0
D24_Py_2(lk_0) == lk_0
RECURSIVE D8_Turn_0(_)
D8_Turn_0(ln_3) == (LET D11_TPair_0 == <<b_4, a_3>> D9_now_0 == <<a_3, b_4, D11_TPair_0>> RECURSIVE D10_TDown_0(_) RECURSIVE D12_TTurn_0(_) D12_TTurn_0(ln_5) == (LET D15_TTPair_0 == <<a_3, b_4>> D13_now_0 == <<b_4, a_3, D15_TTPair_0>> RECURSIVE D14_TTDown_0(_) D14_TTDown_0(ln_6) == D8_Turn_0(((ln_6) - (1)))  IN (IF ((ln_5) = (0)) THEN <<D13_now_0>> ELSE <<D13_now_0, D14_TTDown_0(ln_5), D15_TTPair_0>>)) D10_TDown_0(ln_4) == D12_TTurn_0(((ln_4) - (1)))  IN (IF ((ln_3) = (0)) THEN <<D9_now_0>> ELSE <<D9_now_0, D10_TDown_0(ln_3), D11_TPair_0>>))
D16_STurn_0(ln_7) == (LET D19_STPair_0 == <<a_3, b_4>> D17_now_0 == <<b_4, a_3, D19_STPair_0>> D18_STDown_0(ln_8) == D8_Turn_0(((ln_8) - (1)))  IN (IF ((ln_7) = (0)) THEN <<D17_now_0>> ELSE <<D17_now_0, D18_STDown_0(ln_7), D19_STPair_0>>))
D6_SDown_0(ln_1) == D16_STurn_0(((ln_1) - (1)))
D7_Down_0(ln_2) == D8_Turn_0(((ln_2) - (1)))
D1_Next_0 == (((((v_5)') = (((3) - (v_5))))) /\ ((UNCHANGED (<<x_0, y_1, w_2>>))) /\ (PrintT(<<"free", D3_JBoth_0, ((<<((ENABLED (((free_24') = (5))))), ((ENABLED (((((free_23') = (<<9>>))) /\ ((free_24' = D24_Py_2(4)))))))>>))>>)) /\ (PrintT(<<"again", D6_SDown_0(3), D7_Down_0(3)>>)))
R_15_NEXT == D1_Next_0 /\ free_30' = free_30 /\ free_29' = free_29 /\ free_24' = free_24 /\ free_23' = free_23
====

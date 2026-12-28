---- MODULE Flat ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, Bags, TLC
VARIABLES v_0, w_1, free_64, free_65, free_75, free_76, free_72, free_70, free_67, free_66, free_63
D1_Init_0 == ((((v_0) = (0))) /\ (((w_1) = (1))))
D5_Twosum_0 == ((v_0) + (w_1))
D77_Plus_0(ln_22) == ((ln_22) + (1))
D6_Twoafter_0 == D77_Plus_0(v_0)
D7_TwocanDiffer_0 == (ENABLED ((((((v_0)') = (1))) /\ ((((w_1)') = (2))))))
D8_TwosumLater_0 == (D5_Twosum_0)'
D68_Low_0 == 7
D9_TwoAbove_0(lx_0) == ((lx_0) > (D68_Low_0))
D10_Twof_0 == (LET lf_24[ln_25 \in ((0) .. (3))] == (IF ((ln_25) = (0)) THEN D68_Low_0 ELSE (((lf_24)[((ln_25) - (1))]) + (1))) IN lf_24)
D64_Samehere_0 == v_0
D65_Samethere_0 == v_0
D12_Samesum_0 == ((D64_Samehere_0) + (D65_Samethere_0))
D78_SameNext_0(ln_23) == ((((ln_23) + (2))) % (3))
D13_Sameafter_0 == D78_SameNext_0(D64_Samehere_0)
D14_SamecanDiffer_0 == (ENABLED (((((free_64') = (1))) /\ (((free_65') = (2))))))
D15_SamesumLater_0 == (D12_Samesum_0)'
D16_SameStep_0 == (((((D64_Samehere_0)') = (D13_Sameafter_0))) /\ ((((D65_Samethere_0)') = (D64_Samehere_0))))
D17_SameSwap_0 == (((((D64_Samehere_0)') = (D65_Samethere_0))) /\ ((((D65_Samethere_0)') = (D64_Samehere_0))))
D75_Fixedhere_0 == ((v_0) + (w_1))
D76_Fixedthere_0 == 5
D18_Fixedsum_0 == ((D75_Fixedhere_0) + (D76_Fixedthere_0))
D19_Fixedafter_0 == D77_Plus_0(D75_Fixedhere_0)
D20_FixedcanDiffer_0 == (ENABLED (((((free_75') = (1))) /\ (((free_76') = (2))))))
D21_FixedsumLater_0 == (D18_Fixedsum_0)'
RECURSIVE D22_FixedDown_0(_)
D22_FixedDown_0(ln_1) == (IF ((ln_1) <= (D68_Low_0)) THEN <<ln_1>> ELSE D22_FixedDown_0(((ln_1) - (1))))
D72_Athere_0(lhere_2, ld_3) == lhere_2
D23_Atsum_0(lhere_2, ld_3) == ((D72_Athere_0(lhere_2, ld_3)) + (w_1))
D73_AtNext_0(lhere_2, ld_3, ln_21) == ((ln_21) * (lhere_2))
D24_Atafter_0(lhere_2, ld_3) == D73_AtNext_0(lhere_2, ld_3, D72_Athere_0(lhere_2, ld_3))
D25_AtcanDiffer_0(lhere_2, ld_3) == (ENABLED (((((free_72') = (1))) /\ (((w_1') = (2))))))
D26_AtBest_0(lhere_2, ld_3, lP_4(_)) == (\E lx_20 \in {ld_3, D72_Athere_0(lhere_2, ld_3)} : lP_4(lx_20))
D27_sum_0 == ((w_1) + (v_0))
RECURSIVE D71_TwoDown_0(_)
D71_TwoDown_0(ln_19) == (IF ((ln_19) <= (D68_Low_0)) THEN <<ln_19>> ELSE D71_TwoDown_0(((ln_19) - (1))))
D28_after_0 == D71_TwoDown_0(w_1)
D29_canDiffer_0 == (ENABLED ((((((w_1)') = (1))) /\ ((((v_0)') = (2))))))
D30_sumLater_0 == (D27_sum_0)'
D70_Pmine_0 == v_0
D31_Psees_0 == <<w_1, D70_Pmine_0, 1>>
D32_PcanChange_0 == (ENABLED (((((free_70') = (1))) /\ (((w_1') = (2))))))
D69_Qmine_0(lk_5) == lk_5
D33_Qsees_0(lk_5) == <<w_1, D69_Qmine_0(lk_5), 1>>
D67_TwoPmine_0 == w_1
D34_TwoPsees_0 == <<v_0, D67_TwoPmine_0, D68_Low_0>>
D35_TwoPcanChange_0 == (ENABLED (((((free_67') = (1))) /\ (((v_0') = (2))))))
D36_SamePcanChange_0 == (ENABLED (((((free_66') = (1))) /\ (((free_64') = (2))))))
D37_SameQcanChange_0(lk_6) == (ENABLED (((((free_63') = (1))) /\ (((free_64') = (2))))))
D38_Inside_0(ln_7) == (LET D58_Ihere_0 == ln_7 D48_k_0 == ((ln_7) + (1)) D60_Ithere_0 == ((D48_k_0) + (v_0)) D45_Isum_0 == ((D58_Ihere_0) + (D60_Ithere_0)) D62_INext_0(ln1_18) == ((ln1_18) + (ln_7)) D46_Iafter_0 == D62_INext_0(D58_Ihere_0) D55_Jhere_0(lm_13) == D48_k_0 D61_Jthere_0(lm_13) == lm_13 D47_Jsum_0(lm_13) == ((D55_Jhere_0(lm_13)) + (D61_Jthere_0(lm_13))) D52_IAbove_0(lx_15) == ((lx_15) > (D48_k_0)) D49_Jafter_0(lm_13) == D52_IAbove_0(D55_Jhere_0(lm_13)) D59_IPmine_0 == D60_Ithere_0 D50_IPsees_0 == <<D58_Ihere_0, D59_IPmine_0, D48_k_0>> D57_JQmine_0(lm_13, lk_14) == lk_14 D54_JLow_0(lm_13) == ((lm_13) + (ln_7)) D51_JQsees_0(lm_13, lk_14) == <<D55_Jhere_0(lm_13), D57_JQmine_0(lm_13, lk_14), D54_JLow_0(lm_13)>> D53_JBest_0(lm_13, lP_16(_)) == (\E lx_17 \in {D54_JLow_0(lm_13), D55_Jhere_0(lm_13)} : lP_16(lx_17))  IN <<D45_Isum_0, D46_Iafter_0, D47_Jsum_0(3), D49_Jafter_0(D48_k_0), D50_IPsees_0, D51_JQsees_0(1, 2), D53_JBest_0(1, D52_IAbove_0), D48_k_0>>)
D39_Twice_0(ln_8) == (IF ((ln_8) = (0)) THEN <<>> ELSE Append(D38_Inside_0(ln_8), D38_Inside_0(((ln_8) - (1)))))
D40_Apply_0(lF_10(_), lx_11) == lF_10(lx_11)
RECURSIVE D41_SameDown_0(_)
D41_SameDown_0(ln_12) == (IF ((ln_12) <= (0)) THEN <<ln_12>> ELSE D41_SameDown_0(((ln_12) - (1))))
D2_Next_0 == (((((((v_0)') = (((((v_0) + (1))) % (3))))) /\ ((((w_1)') = (((((w_1) + (2))) % (5))))))) /\ (PrintT(<<"two", D5_Twosum_0, D6_Twoafter_0, D7_TwocanDiffer_0, D8_TwosumLater_0, D9_TwoAbove_0(8), D10_Twof_0>>)) /\ (PrintT(<<"same", D12_Samesum_0, D13_Sameafter_0, D14_SamecanDiffer_0, D15_SamesumLater_0, D16_SameStep_0, D17_SameSwap_0>>)) /\ (PrintT(<<"fixed", D18_Fixedsum_0, D19_Fixedafter_0, D20_FixedcanDiffer_0, D21_FixedsumLater_0, D22_FixedDown_0(9)>>)) /\ (PrintT(<<"at", D23_Atsum_0(3, 2), D24_Atafter_0(5, 9), D25_AtcanDiffer_0(2, 1), D26_AtBest_0(1, 0, D9_TwoAbove_0)>>)) /\ (PrintT(<<"main", D27_sum_0, D28_after_0, D29_canDiffer_0, D30_sumLater_0, D31_Psees_0, D32_PcanChange_0, D33_Qsees_0(6)>>)) /\ (PrintT(<<"parts", D34_TwoPsees_0, D35_TwoPcanChange_0, D36_SamePcanChange_0, D37_SameQcanChange_0(v_0)>>)) /\ (PrintT(<<"let", D38_Inside_0(4), D39_Twice_0(2)>>)) /\ (PrintT(<<"apply", D40_Apply_0(LAMBDA lx_9 : D23_Atsum_0(lx_9, 1), 4), D40_Apply_0(D9_TwoAbove_0, w_1), D40_Apply_0(D41_SameDown_0, 1)>>)))
D0_Spec_0 == ((D1_Init_0) /\ (([] ([(((((((((D2_Next_0) /\ free_64' = free_64) /\ free_65' = free_65) /\ free_75' = free_75) /\ free_76' = free_76) /\ free_72' = free_72) /\ free_70' = free_70) /\ free_67' = free_67) /\ free_66' = free_66) /\ free_63' = free_63]_(<<<<<<<<<<<<<<<<<<<<v_0, w_1>>, free_64>>, free_65>>, free_75>>, free_76>>, free_72>>, free_70>>, free_67>>, free_66>>, free_63>>)))))
R_14_SPECIFICATION == D0_Spec_0 /\ free_64 = 0 /\ free_65 = 0 /\ free_75 = 0 /\ free_76 = 0 /\ free_72 = 0 /\ free_70 = 0 /\ free_67 = 0 /\ free_66 = 0 /\ free_63 = 0
D1_Init_1 == ((((v_0) = (0))) /\ (((w_1) = (1))))
D5_Twosum_1 == ((v_0) + (w_1))
D77_Plus_1(ln_22) == ((ln_22) + (1))
D6_Twoafter_1 == D77_Plus_1(v_0)
D7_TwocanDiffer_1 == (ENABLED ((((((v_0)') = (1))) /\ ((((w_1)') = (2))))))
D8_TwosumLater_1 == (D5_Twosum_1)'
D68_Low_1 == 7
D9_TwoAbove_1(lx_0) == ((lx_0) > (D68_Low_1))
D10_Twof_1 == (LET lf_24[ln_25 \in ((0) .. (3))] == (IF ((ln_25) = (0)) THEN D68_Low_1 ELSE (((lf_24)[((ln_25) - (1))]) + (1))) IN lf_24)
D64_Samehere_1 == v_0
D65_Samethere_1 == v_0
D12_Samesum_1 == ((D64_Samehere_1) + (D65_Samethere_1))
D78_SameNext_1(ln_23) == ((((ln_23) + (2))) % (3))
D13_Sameafter_1 == D78_SameNext_1(D64_Samehere_1)
D14_SamecanDiffer_1 == (ENABLED (((((free_64') = (1))) /\ (((free_65') = (2))))))
D15_SamesumLater_1 == (D12_Samesum_1)'
D16_SameStep_1 == (((((D64_Samehere_1)') = (D13_Sameafter_1))) /\ ((((D65_Samethere_1)') = (D64_Samehere_1))))
D17_SameSwap_1 == (((((D64_Samehere_1)') = (D65_Samethere_1))) /\ ((((D65_Samethere_1)') = (D64_Samehere_1))))
D75_Fixedhere_1 == ((v_0) + (w_1))
D76_Fixedthere_1 == 5
D18_Fixedsum_1 == ((D75_Fixedhere_1) + (D76_Fixedthere_1))
D19_Fixedafter_1 == D77_Plus_1(D75_Fixedhere_1)
D20_FixedcanDiffer_1 == (ENABLED (((((free_75') = (1))) /\ (((free_76') = (2))))))
D21_FixedsumLater_1 == (D18_Fixedsum_1)'
RECURSIVE D22_FixedDown_1(_)
D22_FixedDown_1(ln_1) == (IF ((ln_1) <= (D68_Low_1)) THEN <<ln_1>> ELSE D22_FixedDown_1(((ln_1) - (1))))
D72_Athere_1(lhere_2, ld_3) == lhere_2
D23_Atsum_1(lhere_2, ld_3) == ((D72_Athere_1(lhere_2, ld_3)) + (w_1))
D73_AtNext_1(lhere_2, ld_3, ln_21) == ((ln_21) * (lhere_2))
D24_Atafter_1(lhere_2, ld_3) == D73_AtNext_1(lhere_2, ld_3, D72_Athere_1(lhere_2, ld_3))
D25_AtcanDiffer_1(lhere_2, ld_3) == (ENABLED (((((free_72') = (1))) /\ (((w_1') = (2))))))
D26_AtBest_1(lhere_2, ld_3, lP_4(_)) == (\E lx_20 \in {ld_3, D72_Athere_1(lhere_2, ld_3)} : lP_4(lx_20))
D27_sum_1 == ((w_1) + (v_0))
RECURSIVE D71_TwoDown_1(_)
D71_TwoDown_1(ln_19) == (IF ((ln_19) <= (D68_Low_1)) THEN <<ln_19>> ELSE D71_TwoDown_1(((ln_19) - (1))))
D28_after_1 == D71_TwoDown_1(w_1)
D29_canDiffer_1 == (ENABLED ((((((w_1)') = (1))) /\ ((((v_0)') = (2))))))
D30_sumLater_1 == (D27_sum_1)'
D70_Pmine_1 == v_0
D31_Psees_1 == <<w_1, D70_Pmine_1, 1>>
D32_PcanChange_1 == (ENABLED (((((free_70') = (1))) /\ (((w_1') = (2))))))
D69_Qmine_1(lk_5) == lk_5
D33_Qsees_1(lk_5) == <<w_1, D69_Qmine_1(lk_5), 1>>
D67_TwoPmine_1 == w_1
D34_TwoPsees_1 == <<v_0, D67_TwoPmine_1, D68_Low_1>>
D35_TwoPcanChange_1 == (ENABLED (((((free_67') = (1))) /\ (((v_0') = (2))))))
D36_SamePcanChange_1 == (ENABLED (((((free_66') = (1))) /\ (((free_64') = (2))))))
D37_SameQcanChange_1(lk_6) == (ENABLED (((((free_63') = (1))) /\ (((free_64') = (2))))))
D38_Inside_1(ln_7) == (LET D58_Ihere_1 == ln_7 D48_k_1 == ((ln_7) + (1)) D60_Ithere_1 == ((D48_k_1) + (v_0)) D45_Isum_1 == ((D58_Ihere_1) + (D60_Ithere_1)) D62_INext_1(ln1_18) == ((ln1_18) + (ln_7)) D46_Iafter_1 == D62_INext_1(D58_Ihere_1) D55_Jhere_1(lm_13) == D48_k_1 D61_Jthere_1(lm_13) == lm_13 D47_Jsum_1(lm_13) == ((D55_Jhere_1(lm_13)) + (D61_Jthere_1(lm_13))) D52_IAbove_1(lx_15) == ((lx_15) > (D48_k_1)) D49_Jafter_1(lm_13) == D52_IAbove_1(D55_Jhere_1(lm_13)) D59_IPmine_1 == D60_Ithere_1 D50_IPsees_1 == <<D58_Ihere_1, D59_IPmine_1, D48_k_1>> D57_JQmine_1(lm_13, lk_14) == lk_14 D54_JLow_1(lm_13) == ((lm_13) + (ln_7)) D51_JQsees_1(lm_13, lk_14) == <<D55_Jhere_1(lm_13), D57_JQmine_1(lm_13, lk_14), D54_JLow_1(lm_13)>> D53_JBest_1(lm_13, lP_16(_)) == (\E lx_17 \in {D54_JLow_1(lm_13), D55_Jhere_1(lm_13)} : lP_16(lx_17))  IN <<D45_Isum_1, D46_Iafter_1, D47_Jsum_1(3), D49_Jafter_1(D48_k_1), D50_IPsees_1, D51_JQsees_1(1, 2), D53_JBest_1(1, D52_IAbove_1), D48_k_1>>)
D39_Twice_1(ln_8) == (IF ((ln_8) = (0)) THEN <<>> ELSE Append(D38_Inside_1(ln_8), D38_Inside_1(((ln_8) - (1)))))
D40_Apply_1(lF_10(_), lx_11) == lF_10(lx_11)
RECURSIVE D41_SameDown_1(_)
D41_SameDown_1(ln_12) == (IF ((ln_12) <= (0)) THEN <<ln_12>> ELSE D41_SameDown_1(((ln_12) - (1))))
D2_Next_1 == (((((((v_0)') = (((((v_0) + (1))) % (3))))) /\ ((((w_1)') = (((((w_1) + (2))) % (5))))))) /\ (PrintT(<<"two", D5_Twosum_1, D6_Twoafter_1, D7_TwocanDiffer_1, D8_TwosumLater_1, D9_TwoAbove_1(8), D10_Twof_1>>)) /\ (PrintT(<<"same", D12_Samesum_1, D13_Sameafter_1, D14_SamecanDiffer_1, D15_SamesumLater_1, D16_SameStep_1, D17_SameSwap_1>>)) /\ (PrintT(<<"fixed", D18_Fixedsum_1, D19_Fixedafter_1, D20_FixedcanDiffer_1, D21_FixedsumLater_1, D22_FixedDown_1(9)>>)) /\ (PrintT(<<"at", D23_Atsum_1(3, 2), D24_Atafter_1(5, 9), D25_AtcanDiffer_1(2, 1), D26_AtBest_1(1, 0, D9_TwoAbove_1)>>)) /\ (PrintT(<<"main", D27_sum_1, D28_after_1, D29_canDiffer_1, D30_sumLater_1, D31_Psees_1, D32_PcanChange_1, D33_Qsees_1(6)>>)) /\ (PrintT(<<"parts", D34_TwoPsees_1, D35_TwoPcanChange_1, D36_SamePcanChange_1, D37_SameQcanChange_1(v_0)>>)) /\ (PrintT(<<"let", D38_Inside_1(4), D39_Twice_1(2)>>)) /\ (PrintT(<<"apply", D40_Apply_1(LAMBDA lx_9 : D23_Atsum_1(lx_9, 1), 4), D40_Apply_1(D9_TwoAbove_1, w_1), D40_Apply_1(D41_SameDown_1, 1)>>)))
D0_Spec_1 == ((D1_Init_1) /\ (([] ([D2_Next_1]_(<<v_0, w_1>>)))))
R_28_PROPERTY == D0_Spec_1
====

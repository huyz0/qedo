---- MODULE Flat ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, Bags, TLC
VARIABLES x_0, y_1, free_50, free_53
D21_Up_0 == (((((x_0)') = (((((x_0) + (1))) % (3))))) /\ ((((y_1)') = (y_1))))
D27_Flip_0 == (((((y_1)') = (((1) - (y_1))))) /\ ((((x_0)') = (x_0))))
D28_vars_0 == <<x_0, y_1>>
D60_Spec_0 == (((LET D32_init_0 == ((((x_0) = (0))) /\ (((y_1) = (0))))  IN D32_init_0)) /\ (([] ([(((LET D33_next_0 == ((D21_Up_0) \/ (D27_Flip_0))  IN D33_next_0)) /\ free_50' = free_50) /\ free_53' = free_53]_(<<<<D28_vars_0, free_50>>, free_53>>)))) /\ ((\A li_27 \in ((0) .. (1)) : WF_(D28_vars_0)((LET D31_A_0(li_23) == (IF ((li_23) = (0)) THEN D21_Up_0 ELSE D27_Flip_0)  IN D31_A_0(li_27))))))
R_14_SPECIFICATION == D60_Spec_0 /\ free_50 = 0 /\ free_53 = 0
D61_Nested_1 == (<> (((x_0) = (2))))
R_0_PROPERTY == D61_Nested_1
D62_Nested_1 == (\A li_28 \in ((0) .. (1)) : (<> ((LET D41_P_1 == ((x_0) < (3))  IN (LET D40_now_1(lj_29) == ((D41_P_1) /\ (((y_1) = (li_28))))  IN D40_now_1(li_28))))))
R_1_PROPERTY == D62_Nested_1
D63_Nested_1 == (\A li_30 \in ((0) .. (1)) : (<> ((LET D44_P_1 == ((x_0) < (3))  IN (LET D43_now_1(lj_31) == ((D44_P_1) /\ (((y_1) = (li_30))))  IN D43_now_1(li_30))))))
R_2_PROPERTY == D63_Nested_1
D64_Operators_1 == (\A li_32 \in ((0) .. (1)) : ([] ((<> ((LET D45_P_1(li_11) == ((x_0) = (((li_11) + (1))))  IN D45_P_1(li_32)))))))
R_3_PROPERTY == D64_Operators_1
D65_Operators_1 == (\A li_33 \in ((0) .. (1)) : ([] ((<> ((LET D46_P_1(li_12) == (\E lj_13 \in {li_12} : ((x_0) = (lj_13)))  IN D46_P_1(li_33)))))))
R_4_PROPERTY == D65_Operators_1
D21_Up_1 == (((((x_0)') = (((((x_0) + (1))) % (3))))) /\ ((((y_1)') = (y_1))))
D66_Steps_1 == ([] ((<> (<<((((x_0) = (2))) /\ (D21_Up_1))>>_(x_0)))))
R_5_PROPERTY == D66_Steps_1
D67_Deep_1 == (\A li_34 \in ((0) .. (1)) : ([] ((<> ((LET D48_P_1(li_7) == (LET D18_z_1 == ((x_0) - (li_7))  IN ((D18_z_1) = (0)))  IN D48_P_1(li_34)))))))
R_6_PROPERTY == D67_Deep_1
D68_Instances_1 == (<> (((x_0) = (2))))
R_7_PROPERTY == D68_Instances_1
D69_Instances_1 == ((<>[](ENABLED ((((LET D50_Iz_2 == ((((x_0) + (1))) % (3))  IN ((free_50') = (((D50_Iz_2) + (1)))))) /\ (free_50') # ((LET D50_Iz_2 == ((((x_0) + (1))) % (3))  IN D50_Iz_2)))))) => ([]<>(<<(LET D50_Iz_1 == ((((x_0) + (1))) % (3))  IN (((D50_Iz_1)') = (((D50_Iz_1) + (1)))))>>_((LET D50_Iz_1 == ((((x_0) + (1))) % (3))  IN D50_Iz_1)))))
R_8_PROPERTY == D69_Instances_1
D70_Instances_1 == ([] ((<> (((y_1) = (0))))))
R_9_PROPERTY == D70_Instances_1
D71_Instances_1 == ((<>[](ENABLED ((((LET D53_Iz_3 == ((((x_0) + (2))) % (3))  IN ((free_53') = (((D53_Iz_3) + (1)))))) /\ (free_53') # ((LET D53_Iz_3 == ((((x_0) + (2))) % (3))  IN D53_Iz_3)))))) => ([]<>(<<(LET D53_Iz_1 == ((((x_0) + (2))) % (3))  IN (((D53_Iz_1)') = (((D53_Iz_1) + (1)))))>>_((LET D53_Iz_1 == ((((x_0) + (2))) % (3))  IN D53_Iz_1)))))
R_10_PROPERTY == D71_Instances_1
D72_Instances_1 == ([] ((LET D59_P_1 == ((x_0) = (0))  IN (LET D58_Iz_1(lk_39) == ((((x_0) + (lk_39))) % (3)) D57_IBelow_1(lk_37, lm_38) == ((D58_Iz_1(lk_37)) < (lm_38)) D55_ILow_1(lk_35) == D57_IBelow_1(lk_35, 2)  IN ((D59_P_1) => (D55_ILow_1(1)))))))
R_11_PROPERTY == D72_Instances_1
D73_Instances_1 == (\A lk_40 \in ((0) .. (1)) : ([] ((<> ((LET D58_Iz_1(lk_39) == ((((x_0) + (lk_39))) % (3)) D57_IBelow_1(lk_37, lm_38) == ((D58_Iz_1(lk_37)) < (lm_38)) D55_ILow_1(lk_35) == D57_IBelow_1(lk_35, 2) D56_J_1(lk_36) == D55_ILow_1(((lk_36) + (1)))  IN ((D56_J_1(lk_40)) /\ (D57_IBelow_1(lk_40, ((lk_40) + (2)))))))))))
R_12_PROPERTY == D73_Instances_1
====

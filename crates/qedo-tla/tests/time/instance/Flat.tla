---- MODULE Flat ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, Bags, TLC
VARIABLES v_0, free_4
D9_Init_0 == ((v_0) = (0))
D10_Next_0 == (((v_0)') = (((((v_0) + (1))) % (8))))
D12_Spec_0 == ((D9_Init_0) /\ (([] ([(D10_Next_0) /\ free_4' = free_4]_(<<v_0, free_4>>)))) /\ (WF_(v_0)(D10_Next_0)))
R_14_SPECIFICATION == D12_Spec_0 /\ free_4 = 0
D4_Cx_1 == ((v_0) \div (2))
D13_Lower_1 == ((D4_Cx_1) = (0))
R_0_PROPERTY == D13_Lower_1
D7_CUp_1 == (((D4_Cx_1)') = ((IF ((D4_Cx_1) = (3)) THEN 0 ELSE ((D4_Cx_1) + (1)))))
D14_Lower_1 == ([] ([D7_CUp_1]_(D4_Cx_1)))
R_1_PROPERTY == D14_Lower_1
D4_Cx_2 == ((v_0) \div (2))
D7_CUp_2 == ((free_4') = ((IF ((D4_Cx_2) = (3)) THEN 0 ELSE ((D4_Cx_2) + (1)))))
D15_Lower_1 == ((<>[](ENABLED (((D7_CUp_2) /\ (free_4') # (D4_Cx_2))))) => ([]<>(<<D7_CUp_1>>_(D4_Cx_1))))
R_2_PROPERTY == D15_Lower_1
D3_CCan_1 == (ENABLED (((free_4') = (3))))
D16_Can_1 == ([] (D3_CCan_1))
R_3_PROPERTY == D16_Can_1
====

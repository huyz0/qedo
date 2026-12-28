---- MODULE Flat ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, Bags, TLC
CONSTANT N_0
VARIABLES at_1, lamp_2
D6_Kid_0 == ((0) .. (N_0))
D17_Init_0 == ((((at_1) = ([lk_16 \in D6_Kid_0 |-> "home"]))) /\ (((lamp_2) = (0))))
D23_Switch_0 == (((((lamp_2)') = (((1) - (lamp_2))))) /\ ((UNCHANGED (at_1))))
D25_Go_0(lk_13) == (((((at_1)[lk_13]) = ("home"))) /\ ((((at_1)') = ([at_1 EXCEPT ![lk_13] = "school"]))) /\ ((UNCHANGED (lamp_2))))
D11_Return_0(lk_4) == (((((at_1)[lk_4]) = ("school"))) /\ ((((at_1)') = ([at_1 EXCEPT ![lk_4] = "home"]))) /\ ((UNCHANGED (lamp_2))))
D18_Next_0 == ((D23_Switch_0) \/ ((\E lk_15 \in D6_Kid_0 : ((D25_Go_0(lk_15)) \/ (D11_Return_0(lk_15))))))
D19_vars_0 == <<at_1, lamp_2>>
D26_Spec_0 == ((D17_Init_0) /\ (([] ([D18_Next_0]_(D19_vars_0)))) /\ ((\A lk_12 \in D6_Kid_0 : WF_(at_1)(D25_Go_0(lk_12)))) /\ ((\A lk_12 \in D6_Kid_0 : ((((lk_12) # (0))) => (SF_(<<at_1>>)(D11_Return_0(lk_12)))))) /\ ((\A lk_12 \in D6_Kid_0 : ((((lk_12) = (0))) => (WF_(D19_vars_0)(D11_Return_0(lk_12)))))) /\ (WF_(D19_vars_0)((LET D22_Dark_0 == ((D23_Switch_0) /\ (((lamp_2) = (1))))  IN D22_Dark_0))) /\ ((<> (([] ([((lamp_2) = (1))]_(lamp_2)))))))
R_29_SPECIFICATION == D26_Spec_0
D16_AllHome_0(lwhen_10) == (\A lk_11 \in D6_Kid_0 : (((at_1)[lk_11]) = (lwhen_10)))
D13_Start_0 == D16_AllHome_0("home")
D27_Safe_0 == D13_Start_0
R_0_PROPERTY == D27_Safe_0
D15_Places_0 == [D6_Kid_0 -> {"home", "school"}]
D14_TypeOK_0 == ((((at_1) \in (D15_Places_0))) /\ (((lamp_2) \in (((0) .. (1))))))
D28_Safe_0 == ([] (D14_TypeOK_0))
R_1_PROPERTY == D28_Safe_0
D29_Safe_0 == (\A lk_9 \in D6_Kid_0 : ([] ((((at_1)[lk_9]) # ("away")))))
R_2_PROPERTY == D29_Safe_0
D30_Moves_0 == ([] ([(LET D12_Same_0(lk_8) == ((((at_1)')[lk_8]) = ((at_1)[lk_8]))  IN (\E lk_6 \in D6_Kid_0 : (\A lj_7 \in ((D6_Kid_0) \ ({lk_6})) : D12_Same_0(lj_7))))]_(at_1)))
R_3_PROPERTY == D30_Moves_0
D31_Often_0 == (\A lk_3 \in D6_Kid_0 : ([] ((<> (<<D11_Return_0(lk_3)>>_(at_1))))))
R_4_PROPERTY == D31_Often_0
D32_Later_0 == (\A lk_1 \in D6_Kid_0 : (((LET D10_here_0(lplace_2) == (((at_1)[lk_1]) = (lplace_2))  IN D10_here_0("home"))) ~> ((LET D10_here_0(lplace_2) == (((at_1)[lk_1]) = (lplace_2))  IN D10_here_0("school")))))
R_5_PROPERTY == D32_Later_0
D33_Later_0 == (\A lk_1 \in D6_Kid_0 : ((([] ((<> ((LET D10_here_0(lplace_2) == (((at_1)[lk_1]) = (lplace_2))  IN D10_here_0("home"))))))) \/ ((<> (([] ((LET D10_here_0(lplace_2) == (((at_1)[lk_1]) = (lplace_2))  IN D10_here_0("school")))))))))
R_6_PROPERTY == D33_Later_0
D34_Some_0 == (\E lk_0 \in D6_Kid_0 : (~ ((<> (([] ((LET D8_all_0 == at_1  IN (LET D7_there_0 == (D8_all_0)[lk_0]  IN ((D7_there_0) = ("school")))))))))))
R_7_PROPERTY == D34_Some_0
====

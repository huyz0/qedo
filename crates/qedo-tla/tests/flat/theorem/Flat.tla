---- MODULE Flat ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, Bags, TLC
VARIABLES h_0, m_1, free_13
D6_Init_0 == ((h_0) \in (((0) .. (2))))
D15_Both_0 == (((((h_0)') = (((((h_0) + (1))) % (3))))) /\ ((((m_1)') = (m_1))))
D0_All_0 == ((((((D6_Init_0) /\ (((m_1) = (0))))) /\ (([] ([(D15_Both_0) /\ free_13' = free_13]_(<<<<h_0, m_1>>, free_13>>)))))) /\ (WF_(<<h_0, m_1>>)(D15_Both_0)))
R_14_SPECIFICATION == D0_All_0 /\ free_13 = 0
D2_Safe_1 == ((h_0) < (3))
R_47_INVARIANT == D2_Safe_1
D13_Outerhour_1 == ((((h_0) + (((2) * (m_1))))) % (3))
D11_OuterInit_1 == ((D13_Outerhour_1) \in (((0) .. (2))))
D12_OuterNext_1 == (((D13_Outerhour_1)') = (((((D13_Outerhour_1) + (1))) % (3))))
D13_Outerhour_2 == ((((h_0) + (((2) * (m_1))))) % (3))
D12_OuterNext_2 == ((free_13') = (((((D13_Outerhour_2) + (1))) % (3))))
D4_OuterSpec_1 == ((((D11_OuterInit_1) /\ (([] ([D12_OuterNext_1]_(D13_Outerhour_1)))))) /\ (((<>[](ENABLED (((D12_OuterNext_2) /\ (free_13') # (D13_Outerhour_2))))) => ([]<>(<<D12_OuterNext_1>>_(D13_Outerhour_1))))))
D6_Init_1 == ((h_0) \in (((0) .. (2))))
D7_Next_1 == (((h_0)') = (((((h_0) + (1))) % (3))))
D5_Spec_1 == ((((D6_Init_1) /\ (([] ([D7_Next_1]_(h_0)))))) /\ (WF_(h_0)(D7_Next_1)))
D1_Refines_1 == ((D4_OuterSpec_1) /\ (D5_Spec_1))
R_29_PROPERTY == D1_Refines_1
====

---- MODULE Flat ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, Bags, TLC
CONSTANT N_0
VARIABLES v_1
D0_Init_0 == ((v_1) = (0))
R_114_INIT == D0_Init_0
D3_D_0 == 100
D16_Max_0 == N_0
D5_Small_0(ln_0) == ((ln_0) < (D16_Max_0))
D8_E_0 == 200
D15_Mine_0 == <<D8_E_0, 5>>
D6_Deep_0 == <<D8_E_0, D15_Mine_0>>
D9_IMine_0 == <<D8_E_0, 5>>
D10_JMine_0 == <<D8_E_0, 5>>
D11_JDeep_0 == <<D8_E_0, D10_JMine_0>>
D12_G_0 == 7
D13_Minus_0(la_1, lb_2) == ((((10) * (la_1))) - (lb_2))
D1_Next_0 == (((((v_1)') = (((1) - (v_1))))) /\ (PrintT(<<"values", D3_D_0, 5, D5_Small_0(50), D6_Deep_0>>)) /\ (PrintT(<<"of A", D8_E_0, D9_IMine_0, D8_E_0, D10_JMine_0, D11_JDeep_0, 5>>)) /\ (PrintT(<<"shared", D12_G_0, D12_G_0>>)) /\ (PrintT(<<"signs", D13_Minus_0(3, 4), D13_Minus_0(3, 4)>>)))
R_124_NEXT == D1_Next_0
====

---- MODULE Flat ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, Bags, TLC
VARIABLES v_3
D0_Init_0 == ((v_3) = (0))
R_108_INIT == D0_Init_0
D4_D_0 == 7
D11_IX_0 == <<D4_D_0, 2>>
D3_IY_0 == <<D4_D_0, D11_IX_0>>
D6_G_0 == 9
D7_KPair_0 == <<D6_G_0, D6_G_0>>
D8_E_0 == 8
D9_Two_0 == <<D8_E_0, D8_E_0>>
D1_Next_0 == (((((v_3)') = (((1) - (v_3))))) /\ (PrintT(<<"local", D3_IY_0, D4_D_0>>)) /\ (PrintT(<<"named", D6_G_0, D6_G_0, D7_KPair_0>>)) /\ (PrintT(<<"inner", D8_E_0, D9_Two_0>>)) /\ (PrintT(<<"free", D6_G_0, D6_G_0, 4>>)))
R_118_NEXT == D1_Next_0
====

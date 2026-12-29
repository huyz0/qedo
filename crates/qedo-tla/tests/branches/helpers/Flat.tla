---- MODULE Flat ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, Bags, TLC
VARIABLES x_0, y_1
D0_Init_0 == ((((x_0) = (0))) /\ (((y_1) = (0))))
D22_Init_0 == ((D0_Init_0))
R_5_INIT == D22_Init_0
D10_Some_0(llimit_8) == (\E li_12 \in ((0) .. (llimit_8)) : ((li_12) > (y_1)))
D23_Next_0 == ((((((x_0) < (2))) /\ ((LET D18_value_0 == ((x_0) + (1))  IN (((x_0)') = (D18_value_0)))) /\ ((((y_1)') = (y_1))))) \/ ((((\E li_15 \in ((0) .. (1)) : (((((x_0)') = (li_15))) /\ ((LET D20_value_0 == ((1) - (li_15))  IN (((y_1)') = (D20_value_0))))))))) \/ ((((((x_0)') = (1))) /\ ((((x_0)') = (1))) /\ (D10_Some_0(1)) /\ ((UNCHANGED (y_1))))) \/ ((((((x_0)') = (1))) /\ ((((x_0)') = (0))) /\ (D10_Some_0(1)) /\ ((UNCHANGED (y_1))))) \/ ((((((x_0)') = (0))) /\ ((((x_0)') = (1))) /\ (D10_Some_0(1)) /\ ((UNCHANGED (y_1))))) \/ ((((((x_0)') = (0))) /\ ((((x_0)') = (0))) /\ (D10_Some_0(1)) /\ ((UNCHANGED (y_1))))) \/ ((((LET D21_value_0 == ((1) - (x_0))  IN (((x_0)') = (D21_value_0)))) /\ ((UNCHANGED (y_1))))) \/ ((((UNCHANGED (x_0))) /\ (((y_1) < (1))) /\ ((((y_1)') = (((y_1) + (1))))))) \/ ((((UNCHANGED (x_0))) /\ (((y_1) = (1))) /\ ((((y_1)') = (0))))))
R_15_NEXT == D23_Next_0
====

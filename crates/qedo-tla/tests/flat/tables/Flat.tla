---- MODULE Flat ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, Bags, TLC
CONSTANT Table_0(_, _)
CONSTANT Op_1(_)
D0__0 == PrintT(<<"tables", Table_0(1, 2), Table_0(2, 1), (CASE <<{1}>> = <<{1}>> -> 11 [] <<{1}>> = <<{2, 1}>> -> 12), (CASE <<{1, 2}>> = <<{1}>> -> 11 [] <<{1, 2}>> = <<{2, 1}>> -> 12)>>)
ASSUME D0__0
D3_Apply_0(lF_1(_), lx_2) == lF_1(lx_2)
D5_Both_0(lF_5(_, _), lx_6, ly_7) == lF_5(lx_6, ly_7)
D1__0 == PrintT(<<"arguments", D3_Apply_0(LAMBDA l_0 : (CASE <<l_0>> = <<{1}>> -> 11 [] <<l_0>> = <<{2, 1}>> -> 12), {1}), D3_Apply_0(Op_1, 3), D5_Both_0(LAMBDA l_3, l_4 : (CASE <<l_3, l_4>> = <<5, 1>> -> 21 [] <<l_3, l_4>> = <<5, 2>> -> 22), 5, 1), (CASE <<5, 2>> = <<5, 1>> -> 21 [] <<5, 2>> = <<5, 2>> -> 22)>>)
ASSUME D1__0
====

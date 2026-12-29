\* From https://github.com/tlaplus/CommunityModules, Copyright (c) 2019 TLA+, MIT License (see LICENSE).
------------------------- MODULE Combinatorics -------------------------
EXTENDS Naturals

factorial[n \in Nat] == 
    IF n = 0 THEN 1 ELSE n * factorial[n-1]

choose(n, k) ==
    factorial[n] \div (factorial[k] * factorial[n - k])

=========================================================================
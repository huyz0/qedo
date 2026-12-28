---- MODULE Middle ----
CONSTANTS d, Op(_, _)
E(e) == INSTANCE Smallest WITH n <- <<e, d>>
Two == Op(d, 2)
====

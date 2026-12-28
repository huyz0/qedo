---- MODULE Other ----
CONSTANTS Limit, Op(_)
VARIABLES big
Hidden == 2
OnlyOther == <<Limit, Op(big), Hidden>>
ASSUME Limit = Limit
====

--------------------------- MODULE Qedo_TLCExt ---------------------------
\* What of the module `TLCExt` says nothing about how TLC works. Written for Qedo.

AssertEq(a, b) == a = b

TLCDefer(expression) == TRUE

TLCNoOp(val) == val

TLCCache(expression, closure) == expression
=============================================================================

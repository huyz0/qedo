# Automatic verification

The verification planner produces a stable graph from bound action names.
Model checking, initialization, receiver inventory and individual method
proofs can proceed independently. Each history consumes the proofs for
its distinct methods. A missing proof blocks only the affected histories.
Pairs and optional triples include repeated calls. A model without bindings
has a single model-checking task.

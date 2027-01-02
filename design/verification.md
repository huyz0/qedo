# Automatic verification

The verification planner produces a stable graph from bound action names.
Model checking, initialization, receiver inventory and individual method
proofs can proceed independently. Each history consumes the proofs for
its distinct methods. A missing proof blocks only the affected histories.
Pairs and optional triples include repeated calls. A model without bindings
has a single model-checking task.

A verification run owns a fixed-size Rayon pool. Each task writes to its
assigned report slot. A nested batch uses the same pool and can run with
one worker. This keeps the aggregate number of active workers bounded.

Discovery resolves native bindings against the compiled model and source
tree. Object proofs require one receiver in one source file. The report
includes its language and type. Invalid bindings fail discovery, and
ignored actions remain visible in the coverage report.

Object JSON proofs prepare translator inputs once per action, then run
method proofs concurrently. One solver executable lookup is shared
across the run. Queries within a method remain ordered to preserve the
first failed prerequisite. Streaming text proofs retain serial output.

After method proofs, pair and triple jobs share the same worker budget.
A history whose method failed or was unsupported has an inconclusive row
naming the calls. Other histories still run. Each batch publishes results
in planner order, even if later jobs finish first.

Automatic concurrency uses available CPUs and estimates one GiB per
active job from Linux MemAvailable and the root cgroup v2 memory files
where readable. The estimate allows one to eight workers, with a ceiling
of two when memory is unknown. Object JSON proofs accept `--jobs N`
(1 through 64) to override the estimate. This controls parallel tasks.
It cannot enforce the memory use of an individual solver.

The unified report keeps the original model and object evidence in
separate sections. An absent implementation section means no bindings.
A counterexample takes precedence over incomplete checks. Only success
in every applicable section yields success. The combined exit codes are
0 for proved, 1 for counterexample and 2 for incomplete.

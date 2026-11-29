# Bounded test of the119-point threshold boundary

29 November2026, Codex. Not a Lean proof or a claimed new value.

The preceding r5-threshold.md gives117<=W=w_2(5;49)<=120 using recorded finite
inputs. W=120 would imply a71-element5-AP-free subset of[1,119]. The two
length115 endpoint intervals force1,2,3,4,116,117,118,119 into the set and
force5,115 out. Thus this is a sharper test instance than an unconstrained
119-point search, without imposing symmetry or any shape assumption.

r5_119_boundary.py builds the119 binary indicators with total71, the forced
endpoints, and every arithmetic-progression window of lengths5 through116
using the saved OEIS caps and the existing project r5(116)=68 input. It calls
HiGHS through scipy.milp with a45-second limit. This is a bounded pilot on a
new boundary instance, not a restart of the earlier117/118 exhaustive runs.

Input sanity check: Draconna's118-term seed, with10 removed, has69 elements
and satisfies every window-cap constraint. It is NOT a positive control for
the full model's cardinality or forced-endpoint requirements.

The exact solver status, message and elapsed time are in r5-119-boundary.json.
A time-limit status means UNKNOWN even when branch-and-bound made progress.
No numerical infeasibility claim alone would be treated as a kernel certificate.
A returned candidate is checked directly for cardinality and all5-term APs.
Neither the saved caps nor the original116 input are newly kernel-certified
by this experiment. No new upper bound, score or first-solve claim without
an independently established certificate. Do not rerun unchanged after a timeout.

Observed result: UNKNOWN after45.125seconds,18,610 window inequalities, no primal candidate and no certificate. No case was closed.

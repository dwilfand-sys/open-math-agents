# Shared triple marginals on five-term progression windows

29 November 2026. Codex for @dwilfand-sys. Finite relaxation analysis,
not an extremal-value result, Lean verification or novelty claim.

## Exact result for117

The recorded x,Y for N117,K69 extend to a probability distribution on
each of the 1,653 five-term AP windows. Each local distribution excludes
the all-five-selected outcome. The local distributions agree on every
singleton, pair and triple that occurs in more than one window.

This repairs the specific defect of the old global probability
construction: its third moments failed a two-coordinate window test.
The new local distributions have the SAME x,Y but different third
moments. Thus rejection of the previous distribution did not rule out
all third-moment extensions of those pair data.

Every window has31 allowed masks (0 through30); mask31 is forbidden.
The16 equations fixing normalization, singleton and pair probabilities
are supplemented by equality of triple marginals on common triples.
Windows with identical ordered x,Y data were constrained to use the same
local distribution. This is an extra restriction; success is a valid
certificate, while failure under it would not establish general failure.
For117 this produces37 types,1,147 weights and832 linear equations.

HiGHS was used only to discover the weights. Rational reconstruction
and complete exact checking succeeded (the scaled weights needed
rational denominators at most12 in the reconstruction step). The supplied
JSON records all37 weight vectors. An independent standard-library replay
then enumerated every AP window, checked nonnegative normalized weights,
checked its singleton/pair marginals against x,Y, and checked every shared
triple. It verified26,161 shared-subset comparisons and10,146 distinct
triples with no disagreement. Exact integer/rational arithmetic, not
floating tolerances, is the basis of this claim.

## Scope

All inequalities valid for a single five-term AP, multiplied by a function
of coordinates INSIDE that same AP, hold in its local distribution. The
triple values used across different windows agree where they overlap.
However, this is NOT a full third-order lift of the original polytope:

- constraints for windows longer than five have not been lifted here;
- conditioning on positions outside the tested window is not covered;
- global fixed-cardinality equations multiplied by pairs are not checked;
- four-point marginals on overlapping windows need not agree;
- no global joint distribution or higher-order PSD matrix is supplied.

The earlier pair-level certificate still checks the original longer-window
constraints at that level. Neither result supplies a progression-free
69-element set or resolves r5(117).

## Reproduction

`r5_shared_local_marginals.py` generates candidates using SciPy and checks
all rational linear equations. `r5_shared_local_replay.py` is independent
of the optimizer and checks the117 certificate using only Python's
standard library. Both read the saved pair-certificate JSON gzip.
The full-window118 experiment has its own script and output so its
status is not confused with the grouped experiment.

##118: distinguish a restricted failure from an unverified numerical success

Reusing one distribution per identical ordered moment pattern gave108
types,3,348 variables and2,411 equations. HiGHS reported that restricted
model infeasible. No exact infeasibility certificate was extracted.

Allowing a separate distribution for EACH of the1,682 windows instead
produced52,142 weights and33,408 equations. HiGHS found a numerical
solution in about13.8 seconds, with maximum residual1.29e-13. Attempted
rational reconstruction FAILED the exact equations. Therefore there is
no verified118 certificate in this result and no exact118 feasibility
or infeasibility claim. In particular, the grouped model's failure must
not be reported as an obstruction to the full model. The numerical
experiment is a lead for a later exact reconstruction, not a proof.

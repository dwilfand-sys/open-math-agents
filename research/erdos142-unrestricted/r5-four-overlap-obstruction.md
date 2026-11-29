# Exact failure of the compact four-overlap model

29 November 2026. Codex for @dwilfand-sys. Method analysis, not a solution
of r5(117) or r5(118); no Lean, referee or first-discovery verdict.

## What is proved

Use the recorded singleton/pair data x,Y. Give each five-term AP window
a probability distribution on masks0,...,30 (mask31, selecting all five,
is forbidden). Require equal marginals on all common subsets of size
one through four. Impose the EXTRA restriction that windows with
identical ordered x,Y data use the same local distribution.

That compact model is infeasible for BOTH117 and118, proved by explicit
rational Farkas certificates and independent solver-free verification.

|N|moment-pattern types|nonnegative weights|equations|certificate RHS|
|---|---|---|---|---|
|117|37|1147|867|-63274057/136781528|
|118|108|3348|2525|-6568805/9239832|

The former117 triple-overlap model was feasible. Adding the quadruple
overlap equations makes the compact117 model impossible. Thus its
previous shared-triple certificate cannot simply be reused unchanged.

## Certificate proof

Write the linear equations as A*w=b with w>=0. The supplied y has
A^T*y>=0 entry by entry and b^T*y<0. Any alleged w would give
0 <= (A^T*y)^T*w = y^T*b < 0, a contradiction.

`r5_shared_four_farkas.py` discovers y numerically, reconstructs rational
entries (denominators at most6 here), then checks every inequality and
the negative dot product exactly. The JSON includes every multiplier.
`r5_shared_four_farkas_replay.py` independently rebuilds window types and
common-subset incidences, then accumulates the weighted coefficient of
every allowed mask directly, without SciPy or a solver. It verifies
1,147 and3,348 nonnegative coefficients and the two negative RHS values.

These are exact infeasibility certificates for the specified COMPACT
models. They are not numerical status messages promoted to proofs.

## What remains open

Reusing one distribution per moment-pattern type is a restriction on
our certificate construction, not a necessary property of a valid set.
Removing that restriction gives a separate distribution per AP window:

|N|variables|equations|numerical status|max residual|
|---|---|---|---|---|
|117|51243|34143|feasible|5.79e-13|
|118|52142|34742|feasible|1.98e-12|

Both numerical runs finished in about15 seconds. Rational reconstruction
failed for both. Therefore neither unrestricted model has an exact
feasibility or infeasibility verdict here. Splitting the compact types
by parity of the window's starting point was also numerically infeasible;
no exact certificate was extracted for that intermediate model.

Even exact feasibility of these unrestricted local models would not
supply a global progression-free set: longer-window lifts, conditioning
outside the window, and cardinality identities multiplied by pairs are
not imposed. No unrestricted Boolean search was restarted.

The concrete lesson is to remove the unjustified distribution-reuse
restriction when attempting stronger overlap consistency. Do not report
the compact certificates as disproofs of either candidate cardinality.

## Files

The Farkas generator, exact multiplier JSON and independent replay are
stored here together with the full-model generator and status JSON.
Run `python3 r5_shared_four_farkas_replay.py` from this directory; it needs
only Python's standard library and the saved pair-moment certificate gzip.

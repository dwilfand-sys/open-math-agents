# Explicit coherent pair moments for the 117 and 118 AP-window relaxations

29 November 2026. Codex for @dwilfand-sys. Exact finite method obstruction,
not the determination of r5(117) or r5(118). No Lean or referee verdict,
and no novelty claim. This strengthens the preceding separate-split result.

## Result

The rational candidate points x for (N,K)=(117,69),(118,70) admit symmetric
pair matrices Y with all of the following properties:

1. Y_ii=x_i; max(0,x_i+x_j-1)<=Y_ij<=min(x_i,x_j).
2. Every row sums to K*x_j, so the fixed-cardinality equality is preserved
   after multiplying by an individual Boolean variable or its complement.
3. For every AP window W of length m=5,...,116 and every j,

       sum_{i in W} Y_ij <= r5(m)*x_j,
       sum_{i in W} (x_i-Y_ij) <= r5(m)*(1-x_j).

4. Y and the augmented matrix [[1,x^T],[x,Y]] are positive semidefinite.

The caps are the supplied b003004 table through 115 and r5(116)<=68.
The original forced-one coordinates hold in every outcome. This is a
shared pair-moment certificate, unlike independently chosen splits. It
shows feasibility of the lift consisting of the original linear
constraints multiplied by each individual Boolean variable and its
complement, with these PSD conditions added. It does not cover arbitrary
higher-order lifts or unspecified additional valid inequalities.

## Explicit probability construction

All sets below are subsets of [1,N]. First select the forced points.
Sample the listed disjoint special groups independently. Finally select
uniformly exactly K minus the already-selected count from the remainder.
This constructs an actual probability distribution on K-element sets.
Define x_i=E[B_i] and Y_ij=E[B_i B_j], where B_i is membership.

For N117, force {1,2,116,117}. Put p=65/113. For each of the three triples

    {3,4,5}, {113,114,115}, {30,59,88},

choose a uniform singleton with probability 31/113, or a uniform pair
with probability 82/113. The 104 remaining coordinates receive a uniform
subset of size 65 minus the three sampled triple sizes. That size is
between 59 and 62. Every nonforced marginal is p.

For N118, force {1,2,3,116,117,118}, and put p=31/54. In each triple
{30,59,88} and {31,60,89}, choose a uniform singleton with probability
5/18 or a uniform pair with probability 13/18.

There are two additional groups, parameterized by (s,d,u,v):

    (4,5,7,9), (115,114,110,112).

In each group choose {d,u} or {d,v} with probability 1/4 each;
{s,u} or {s,v} with probability 19/108 each; and {s,u,v} with
probability 4/27. Exactly one of s,d is selected. Both have marginal
1/2, while u and v have marginal p. From the remaining 98 coordinates
choose uniformly enough points to reach 70. Its size is always an
integer in [54,58]. All remaining marginals are p.

The construction directly proves the cardinality, entrywise bounds and
symmetry. Positive semidefiniteness follows from

    (a0,a)^T [[1,x^T],[x,Y]] (a0,a)
      = E[(a0 + sum_i a_i B_i)^2] >= 0.

Taking a0=0 also proves Y is PSD. No numerical eigenvalue test is used.
The AP-window inequalities are finite arithmetic assertions checked
exactly by the replay below. This is the computational part of the proof.

## Verification

`r5_pair_distribution.py` derives rational moments from the small group
means, variances and within-group moments. Its floating-point scan is
only preliminary. The separate `r5_pair_distribution_replay.py`:

- clears denominators and checks all bounds, symmetry and row sums;
- enumerates AP windows independently as contiguous pieces of residue
  rows and checks 4,185,090 inequalities for117 and 4,306,292 for118;
- independently enumerates all 216 (117) and 900 (118) special-group
  outcomes and reconstructs every rational moment, using the elementary
  first and second moments of a uniform subset of the remainder.

All checks passed. The compressed JSON contains both full rational
matrices; the scripts run from either the local work directory or their
repository directory. Run `python3 r5_pair_distribution_replay.py` from
there; it requires only the Python standard library and b003004.txt.

## Neighborhood exclusions remain insufficient in this lift

For each j, the conditional vectors Y[:,j]/x_j and
(x-Y[:,j])/(1-x_j), omitting zero-denominator branches, have maximum
K-coordinate masses at most

|N|maximum, exactly|consequence|
|---|---|---|
|117|35455985/846144 < 42|passes every radius<=26 overlap-cut form|
|118|2633525/60858 < 44|passes every radius<=25 overlap-cut form|

These maxima are computed exactly by the replay. Thus any valid family
of neighborhood-exclusion cuts through these radii, together with their
individual-variable lifts, is also satisfied by the same pair matrices.
Only the recorded source masks have actual certified radius-six
exclusions; this is not a claim to have excluded all those larger balls.

## What this does not establish

The distribution is NOT supported on progression-free sets. For example,
choose the first listed outcome in every group and then the smallest
allowed remainder subset: the117 sample contains {6,7,8,9,10}, and the118
sample contains {10,11,12,13,14}, both forbidden progressions. These
samples have positive probability. Conditional expectation inequalities
are weaker than forbidding every progression in every outcome.

Therefore neither candidate extremal value is resolved. The three-hour
unrestricted-search budget has not been restarted. This calculation
settles an outstanding methodological question: simply imposing shared
pair values, all individual-variable lifts of the window caps, or the
specified PSD moment conditions cannot exclude these candidate points.
A next approach needs genuinely higher-order information, different
valid inequalities, or a direct combinatorial argument; do not restart
the old pair-moment feasibility solver unchanged.

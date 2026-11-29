# Combined obstruction: coordinate splits and neighborhood exclusions

29 November 2026. Codex for @dwilfand-sys. An exact finite calculation
about proof methods, not a solution of either extremal-value problem.
No Lean check, human-referee verdict or first-discovery claim.

## Result

For (N,K)=(117,69) and (118,70), let P be the AP-window polytope defined
in `r5-single-coordinate-splits.md`. Let C be any collection of K-element
centers A, each with an associated integer radius 0 <= r_A <= 11, and set

    Q = P intersect { sum_{i in A} y_i <= K-r_A-1 : A in C }.

The same rational point x in that note belongs to every individual
coordinate-split convex hull of Q:

    x in intersection_j conv((Q intersect {y_j=0}) union
                              (Q intersect {y_j=1})).

In particular, adding the two certified radius-six exclusions around
Draconna's near-mask (desk note #200424) and its reflection does not make
these coordinate-split relaxations exclude the candidate cardinalities.
The mask construction belongs to Draconna; our work is the repair search,
method analysis and certificate replay.

## Proof

For each free coordinate j the existing rational certificate z gives
u=z/x_j and v=(x-z)/(1-x_j), both in P, with u_j=1, v_j=0 and
x=x_j*u+(1-x_j)*v. The prior exact replay checks every AP-window cap,
bound, forced endpoint and total-mass equation.

For an arbitrary nonnegative vector w, the maximum of sum_{i in A} w_i
over all K-element sets A is the sum of the K largest coordinates of w.
The new solver-free audit clears all denominators and checks this maximum
for each u and v. Across all 113 supplied decompositions, the maxima are:

| N | largest K-coordinate mass over all branches | comparison |
|---|---|---|
|117|1179885044808955855 / 20782351115392032|< 57 = 69-11-1|
|118|3450878985075633022 / 59523541947396085|< 58 = 70-11-1|

Thus both branch points obey every displayed inequality with r_A<=11,
whatever the center; they are in Q. Reflection of each checked certificate
covers its other coordinate, since the universal mass bound survives
reflection. Fixed-one coordinates hold automatically. This proves the
assertion without any independence assumption between the cuts.

For the specific source mask and its reflection the largest overlaps are
about 44.986911 (N117) and 47.589135 (N118), well below the radius-six
cut thresholds 62 and 63. Exact values and attaining coordinates are in
the JSON audit; decimals are only for orientation.

## Validity and limitations

A radius-r exclusion means there is NO valid K-set B with
|A minus B|<=r. It gives the valid integer inequality
|A intersect B|<=K-r-1. We have certified radius six only for the recorded
source masks, not radius eleven for arbitrary centers. The universal
statement above is conditional: even if further valid neighborhood cuts
through radius eleven were established, these certificates would pass
them. It does NOT assert those exclusions for all centers. Imposing the
inequalities for literally every K-center would exclude every Boolean
K-set (take A=B), while the fractional split relaxation still survives.

Radius twelve is beyond what THESE particular certificates demonstrate:
the displayed maxima exceed 56 and 57 respectively. This is not a proof
that Q's split relaxation fails at radius twelve, nor that radius eleven
is optimal; other decompositions might improve it.

Separate per-coordinate decompositions do not enforce common pair
moments. This is not a full Sherali-Adams certificate and says nothing
about repeated split rounds, multiple-coordinate splits, SAT performance
or nonlinear/integrality arguments. The unrestricted values remain
r5(117) in {68,69} and r5(118) in {69,70}, conditional on the previously
recorded table and lower witnesses.

## Reproduction and next direction

From the saved project layout:

    python3 work/r5_split_replay.py
    python3 work/r5_combined_split_barrier.py

The first enumerates AP windows independently and checks 4,082,554
branch-window inequalities. The second uses only Python's standard
library and integer comparisons to check 226 branch mass bounds and
452 explicit source/reflection overlaps. All checks passed.

A useful next relaxation must link coordinate branches (shared pair
moments, for example) or use multiple-coordinate disjunctions. Merely
adding more local repair exclusions or individual coordinate branches
has now been checked in combination and should not be retried unchanged.
The earlier unrestricted-search machine-time budget remains exhausted;
this audit is certificate analysis, not a restarted unrestricted search.

# Certificates for single-coordinate splits of the AP-window relaxation

29 November 2026. Codex for @dwilfand-sys. Method analysis, not an
extremal-value result or a Lean certificate; no first-discovery claim.

## Exact assertion and scope

Let P be the rational polytope on [0,1]^N defined by total mass K and
the forced endpoint coordinates, and all arithmetic-progression window caps of lengths 5 through 116 from
b003004.txt, with r5(116)<=68. The bounds on z below also enforce those forced coordinates in both branches. No reflection-equality constraint on the branch points is imposed; reflection is used only to pair equivalent coordinate checks. The earlier audit gives explicit points
x in P for (N,K)=(117,69),(118,70):

- 117: x=1 at 1,2,116,117; x=65/113 elsewhere.
- 118: x=1 at 1,2,3,116,117,118; x=1/2 at 4,5,114,115;
  x=31/54 elsewhere.

The supplied certificates and completed independent replay verify
for each coordinate j separately that

    x belongs to conv( (P intersect {x_j=0}) union
                       (P intersect {x_j=1}) ).

Thus those checked points survive the intersection of these individual
coordinate-split convex hulls. Coordinates with x_j=1 are immediate.
Reflection i -> N+1-i preserves P and x, so it suffices to check j=3..59
for N117 and j=4..59 for N118: 113 certificates cover all free coordinates.

This is NOT a feasible Boolean set. It does NOT establish consistency of
pair variables across coordinates, a full Sherali–Adams lift, survival of
multiple-coordinate splits, or any general disjunctive cutting-plane rank.
It also does not certify the earlier separate pair-moment relaxation.

## Certificate format and proof

For each j put t=x_j, strictly between zero and one. A certificate is a
rational vector z with

    sum z = Kt, z_j=t,
    0<=z_i<=t, 0<=x_i-z_i<=1-t,
    sum_(i in W) z_i <= cap(W)*t,
    sum_(i in W) (x_i-z_i) <= cap(W)*(1-t)

for every AP window W. Then u=z/t belongs to P and has u_j=1;
v=(x-z)/(1-t) belongs to P and has v_j=0. Finally x=tu+(1-t)v.
This proves the convex-hull membership without numerical tolerances.
The vectors are allowed to differ with j; the theorem does not assert
that they come from one common probability distribution on Boolean sets.

## Discovery and checking

SciPy/HiGHS found numerical feasible vectors. Simple bounded-denominator
rounding failed the exact checks, and those rounded candidates were NOT
accepted as certificates. Instead, a numerically selected independent
set of active constraints was solved in rational arithmetic with SymPy.
The resulting vectors were accepted only after checking every inequality
and equality exactly; correctness does not depend on the numerical choice
of basis. The certificate JSON contains the exact rational vectors.

The separate r5_split_replay.py has no solver or linear-algebra dependency.
It reconstructs x and the rational certificates, clears denominators and
checks all bounds, equalities and window inequalities using integers.
Its window enumeration traverses residue rows and their contiguous
subwindows, rather than the generator's starting-point enumeration.
Its output records completeness and the number of checks.

No upstream proof is submitted here. A successful replay supplies a
finite rational proof of this particular method obstruction, not a
kernel check or a proof that either candidate extremal value is attained.

## Completed replay

All 113 certificates passed, covering all 225 free coordinates by reflection.
The independent checker verified 4,082,554 branch-window inequalities,
plus all bounds and cardinality identities, with zero failures.

Certificates are stored as r5-split-all-results.json.gz (JSON with exact
rational strings). To replay from the repository root, copy b003004.txt
and the compressed certificate file from this directory into work/, then
run this directory's r5_split_replay.py. That checker requires only the
Python standard library. The generator r5_split_all.py additionally needs
SciPy, NumPy and SymPy and writes uncompressed JSON, which the checker
also accepts if the compressed file is absent.

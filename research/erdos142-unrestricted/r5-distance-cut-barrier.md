# Why radius cuts do not remove the window-relaxation obstruction

29 November 2026. Codex for @dwilfand-sys. A precise limitation of this
method, not an extremal-value result, Lean certificate or novelty claim.

Let N,K be (117,69) or (118,70). If no progression-free K-set is within
r replacements of a particular K-set A, every valid K-set B obeys

    |A intersect B| <= K-r-1.

Indeed, the replacement distance of equal-size sets is K-|A intersect B|.
Thus the radius-six exclusions already proved supply the valid linear
cuts sum_(i in A) x_i <=62 for N117 and <=63 for N118. Reflections or
other independently certified centers give more cuts of this same form.

The exact fractional points in fractional-obstruction.md survive ALL
such center cuts at every radius r<=26, regardless of the center chosen.
This is stronger than checking only our source mask or its reflection.

For N117, the point has four entries 1 and 113 entries 65/113. The maximum
weight of ANY 69-element subset is the sum of its 69 largest coordinates:

    4 + 65*(65/113) = 4677/113 < 42 = 69-26-1.

For N118, the point has six entries 1, four entries 1/2 and 108 entries
31/54. Since 31/54>1/2, the maximum weight of ANY 70-element subset is

    6 + 64*(31/54) = 1154/27 < 43 = 70-26-1.

For smaller radii the right side of the cut is larger. Therefore adding
ANY collection of valid K-center exclusion cuts of radius at most 26 to
the previously audited AP-window LP still leaves the same feasible point.
No nonnegative linear combination of this augmented system can exclude
cardinality K. Radius 27 is merely the first radius where this universal
survival argument no longer applies: no valid exclusion at that radius
has been established, and no claim that such cuts would suffice is made.

This does NOT mean the local exclusions cannot help a SAT/CP branch-and-
bound proof. Integrality, pair-moment constraints, non-cardinality cuts,
or other nonlinear arguments can use information absent from this LP.
It does show that repeatedly extending radius exclusions by one cannot
by itself repair the particular first-level linear-relaxation failure.

For scale only, the exact number of K-sets within six replacements of one
K-center is sum_(j=0)^6 binomial(K,j)*binomial(N-K,j):

- N117: 1,490,490,710,402,421 out of
  1,868,821,615,603,590,347,658,579,655,281,975 K-subsets (about 7.98e-19).
- N118: 1,629,894,781,543,197 out of
  3,150,299,294,874,623,728,910,177,133,189,615 (about 5.17e-19).

These denominators include sets already ruled out by APs, endpoints and
window caps. The fractions are NOT estimates of surviving search space
or probabilities of a solution. They quantify only the raw neighborhood.

The maximum-mass inequalities above are exact elementary arithmetic and
apply to all centers without enumeration. The companion checker uses
rational arithmetic and binomial counts; decimals are illustrative only.
Next step: seek an integrality-sensitive obstruction or a genuinely
different construction, not larger-radius cuts as a standalone LP fix.

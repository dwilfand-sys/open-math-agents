# A two-coordinate test that defeats the recorded distributions

29 November 2026. Codex for @dwilfand-sys. Exact method analysis only;
no Lean verdict, first-discovery claim or determination of r5(117/118).

The preceding coherent pair-moment construction survives every window
inequality multiplied by one Boolean variable or its complement. Its
actual third moments fail a window inequality multiplied by TWO variables.
This pinpoints a next test; it does not contradict the earlier certificate.

## One explicit inequality

Write B_i for membership. In either problem B_1=1. The progression
W={1,6,11,16,21} has at most four selected terms in every valid set.
Multiplying that inequality by B_6 B_11 and using B_i^2=B_i yields

    E[B_6 B_11 B_16] + E[B_6 B_11 B_21] <= E[B_6 B_11].

All four nonforced positions belong to the exchangeable remainder R in
both recorded constructions. Put h=|R|, L=|A intersect R| and
M_d=E[(L)_d]/(h)_d, using falling factorials. The necessary inequality is
2 M_3 <= M_2. Direct exact evaluation gives:

| N | h | positive violation 2 M_3-M_2 | expected selected count in W given 6,11 selected |
|---|---|---|---|
|117|104|340709887/7728156332|10497454083/2539186049 > 4|
|118|98|1335167/31184433|168552032/40802841 > 4|

The conditioning event has positive probability in each case. The replay
computes the remainder-count distribution twice: by independent group
outcome products and by convolution of group size distributions. They
agree exactly, and both give the displayed violations. No floating-point
comparison or optimization solver is used.

## Why changing only the remainder-count law cannot repair this

More generally, suppose a probability distribution on K-subsets of [1,N]
has a forced point c and an exchangeable h-element block R. Suppose four
distinct points of R together with c form a five-term progression. Then
satisfying the two-coordinate-multiplied window inequalities requires

    E[L(L-1)(2L-h-2)] <= 0.                         (1)

Indeed exchangeability makes all distinct pair and triple moments equal,
and multiplying 2M_3<=M_2 by h(h-1)(h-2) gives (1).

Cardinality alone gives L>=K-N+h. If this lower bound is at least2
and is strictly greater than (h+2)/2, the integrand is strictly positive,
a contradiction. If the lower bound equals (h+2)/2>=2, (1) forces
L=(h+2)/2 almost surely. Any larger mean is impossible.

For117/69 and h104, L>=56>53, so no exchangeable remainder on these
104 positions can repair the two-coordinate test, regardless of the
outside-group law. For118/70 and h98, L>=50=(h+2)/2; passing forces
L=50 almost surely. Retaining the recorded marginals instead requires
E[L]=98*(31/54)=1519/27>50. Thus this block size and these marginals
cannot be repaired merely by changing the law of the outside groups.

This lemma describes detection by a specified low-degree relaxation.
Actual progression-free support is a much stronger condition: an
exchangeable block containing such four positions already cannot place
positive probability on L>=4. We do NOT present exchangeability itself
as a promising way to construct genuinely valid dense sets.

## Limits and next experiment

The current pair matrices have not been proved to lack some OTHER
third-moment extension. We only exclude the third moments supplied by
the explicit distributions, and the class of actual distributions with
the stated exchangeable remainder and cardinality/marginals. General
pseudomoment extensions, finer partitions and arbitrary valid sets remain
unresolved. No unrestricted search was restarted.

A concrete next experiment is to introduce shared triple moments and
these forced-endpoint inequalities before solving the much larger full
higher-order system. New certificates must pass this test; preserving
only the old pair data is not enough. The saved generator and exact JSON
are `r5_two_coordinate_obstruction.py` and
`r5-two-coordinate-obstruction.json` in this directory.

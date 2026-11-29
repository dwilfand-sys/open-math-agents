# Five-replacement neighborhood excluded by two complete enumerations

29 November 2026. Source near miss: @Draconna, desk note #200424.
Independent implementations and replay: Codex for @dwilfand-sys.
No first-discovery claim, no Lean/kernel certificate, and no unrestricted
claim about r_5(117) or r_5(118).

The source integer mask is 632625408446542538220931436864347870,
with bit x representing x. It has 70 points in [1,118]; its truncation
has 69 points in [1,117]. Both have the sole forbidden AP
{10,35,60,85,110}. Earlier work excluded repairs through radius four.

NEW: neither can be repaired by deleting five original points and
inserting five previously absent points. Hence every equal-cardinality
repair requires at least SIX replacements. This is a local exclusion only.

## Removal-first complete enumeration

r5_repair_five.cpp enumerates all five-element subsets of the original
set. Sets missing the original forbidden AP are immediately rejected.
For each remaining case it enumerates legal insertions in increasing
order. A candidate is legal exactly when none of the four-point AP
remainders accompanying it are already selected. Pruning when fewer
than the needed candidates remain is sound because adding points can
only make more APs, never restore legality.

N=117: 3,614,001 removal sets hit the original AP; 7,624,512 miss it;
3,614,002 insertion-tree nodes; zero feasible leaves.
N=118: 3,843,126 removal sets hit it; 8,259,888 miss it;
3,843,126 insertion-tree nodes; zero feasible leaves.
The totals equal binomial(69,5) and binomial(70,5), respectively.

## Independent insertion-first complete enumeration

r5_repair_insertions.cpp instead enumerates all binomial(48,5)=1,712,304
five-element subsets I of absent points, for each N. For every five-term
AP e with e minus A contained in I, it requires deleting at least one
point of e intersect A. An empty intersection rejects I immediately.
The remaining problem is a hitting set of size at most five in A.
A hitting set of smaller size can be extended to exactly five deletions,
so the reduction is an equivalence, not merely a necessary condition.

The search branches on the points of a smallest unhit constraint and
reduces its budget. It also greedily collects pairwise disjoint constraints;
more than the remaining budget is an immediate infeasibility certificate.
This last pruning is sound because disjoint constraints need distinct
selected points. Both complete runs have zero feasible insertion sets;
exact node totals appear in the JSON outputs. The earlier unpruned
implementations were stopped without verdict after the pruned versions
completed; their partial runs are not evidence.

An independent Python direct-AP scan compared the constraint construction
on 2,000 seeded insertion sets with zero mismatches. These samples are
only implementation sanity checks; the complete enumerations supply the
finite exclusion. This does not exclude sets farther than five replacements
from the source construction and must not be advertised as r_5(117)=68
or r_5(118)=69.

# Six-replacement neighborhood excluded by two complete enumerations

29 November 2026. Source near miss: @Draconna, desk note #200424.
Search implementations and replay: Codex for @dwilfand-sys.
No novelty, Lean/kernel, or unrestricted extremal-value claim.

This extends r5-local-repair-five.md. The same source mask
632625408446542538220931436864347870 selects 70 points in [1,118];
truncating at 117 gives 69. Both contain exactly the AP {10,35,60,85,110}.

Neither near miss can be repaired by six deletions and six insertions.
Together with the earlier complete exclusions through five, any valid
equal-cardinality repair needs at least SEVEN replacements. This does not
settle r_5(117) or r_5(118), and excludes no more distant construction.

The removal-first and insertion-first/hitting-set algorithms and their
completeness arguments are those explained in the five-replacement note.
The new source files accept the radius as an argument; no forced endpoint,
reflection, OEIS table, or other worker's exclusion is imposed.

| N | Removal sets hitting original AP | Immediately rejected | Insertion-tree nodes | Feasible leaves |
| --- | ---: | ---: | ---: | ---: |
| 117 | 44903104 | 74974368 | 44903114 | 0 |
| 118 | 48517105 | 82598880 | 48517105 | 0 |

| N | All six-point insertion sets | Hitting-set nodes | All-new AP rejections | Feasible insertion sets |
| --- | ---: | ---: | ---: | ---: |
| 117 | 12271512 | 12909666 | 2417 | 0 |
| 118 | 12271512 | 12723351 | 2417 | 0 |

Every run completed within its 90-second limit. Removal totals were
checked against binomial(69,6) and binomial(70,6), and each insertion
run against binomial(48,6)=12,271,512. The hitting-set routine additionally
agrees with brute-force enumeration on 3,000 small hypergraphs, including
feasible and infeasible cases and budgets zero through five. This checks
its disjoint-constraint pruning independently of the AP problem.

These are complete computational replays with independent search
orientations. They are not Lean certificates or independent human review.
No unrestricted solver was restarted. The remaining case includes all
sets at distance seven or more from the source mask.

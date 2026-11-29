# Bounded long-range witness search (29 November 2026)

Status: heuristic experiment with independently audited output; NOT a proof
of an upper bound. Neither r_5(117) nor r_5(118) was determined.

This tests a different route from the completed radius-six exclusion and
fractional-moment relaxations. It permits selected/unselected swaps throughout
the interval and accepts temporary increases in the number of five-term
progressions. It preserves cardinality and the previously proved mandatory
endpoint positions. A cooling schedule restarts at the one-violation mask
from Draconna's desk note #200424 (credit to that author for the seed).
No new near-extremal construction is claimed: the saved best sets are the seed.

Each of the two runs had a 30-second wall-time limit. There were 50,054,001
proposed swaps for n=117 and 46,545,001 for n=118. These are proposals, not
counts of distinct sets or exhausted search-tree nodes. Both reached accepted
states 38 replacements away from the initial set. Both retained best energy
one; neither found an AP-free set of the requested cardinality.

The independent Python checker enumerates progressions from their first two
selected terms. It confirms cardinalities 69 and 70 and exactly the progression
{10,35,60,85,110} in each saved best set. It does not certify the exploratory
trajectory or turn failed randomized search into an impossibility proof.

Reproduce: compile r5_anneal.cpp with g++ -O3 -std=c++17 and run from the
repository research working directory with a work/ folder; then run
r5_anneal_replay.py. Seeds and counters are in r5-anneal-{117,118}.json.
The time cutoff makes final trial counts machine dependent; the random stream
for each seed is fixed. No SAT/Lean certificate, matching142 lease, upstream
submission, new points or first-discovery claim. Stop this experiment here;
more random swaps alone are not a justified next research step.

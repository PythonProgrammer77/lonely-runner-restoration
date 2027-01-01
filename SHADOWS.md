# Projecting clear times onto one runner's circle

Suppose $V$ has $N-1$ positive integer speeds. Remove $x\in V$ but keep the radius $1/N$. For all times clearing the other speeds, look at the positions of $x$ measured in turns. Define the **shadow** using centered representatives,

$$P_x=\{tx-\operatorname{round}(tx) : \|tv\|\ge1/N\ \text{for all}\ v\in V\setminus\{x\}\}.$$

This is the continuous version of the projection criterion in [Left to Solve](https://lefttosolve.com/p/LonelyRunnerConjecture.lonely_runner_conjecture) notes 2713201 and 2714842 by techsin. Here length means Lebesgue measure. Unlike the same-lap restoration test, this test uses one radius throughout.

**Sufficient condition.** If $|P_x|\ge 2/N$ for some $x$, the full race has a lonely time. Indeed the remaining speeds' clear times in one period form a compact set. The distance of $tx$ to the nearest integer attains a maximum there, say $D$. Since $P_x\subseteq[-D,D]$, the maximum is at least $1/N$. This includes equality. See [Shadow.lean](Shadow.lean), `of_large_shadow`.

## Which speeds can work?

For every fixed $k$ the [simultaneous doubling examples](README.md#construction-and-proof) have the following two properties, both verified in Lean.

1. Each of the $k$ fastest speeds has shadow length **strictly less** than $2/N$.
2. The next speed, $N-1$, has shadow length **exactly** $2/N$.

For the first property let $x=2h$ be one of the doubled speeds and put $d=N-h$. Consider a time $t$ clearing all the others. If $h$ also clears, undo just this doubling. The smaller family of modifications satisfies the same hypotheses. The opposite-contact lemma forces $Nt$ to be an integer, giving a grid point in the projection.

Otherwise $ht=j+e$ with $|e|<1/N$. Reflect time if necessary. The same negative-inverse argument as in the doubling proof supplies $w\ge d$ coprime to $h$ with $w|e|\le d/N$. The gap hypothesis forces $w\ge 2d+1$. Hence the projected phase lies within

$$\rho=\frac{2d}{N(2d+1)}<\frac1N$$

of zero. The whole shadow lies in $[-\rho,\rho]$ together with a countable grid, so its length is at most $2\rho$. This is `shadow_subset`, `shadow_short` and `fastest_shadows`.

For the second property, remove $N-1$. As $t$ runs from $1/N$ to $1/(N-1)$, the other unmodified speeds stay clear in lap zero. The doubled speeds are between $N+1$ and $2N-4$ and stay clear in lap one. The projection covers $[-1/N,0]$, and reflection covers $[0,1/N]$. Any point beyond this interval comes from a full solution, hence is on the same grid. See `clear_segment`, `next_arc` and `next_shadow`.

For $N=74$ with holes 70 and 72, exact interval arithmetic gives the following lengths.

| Deleted speed | Length | Required length |
|---|---|---|
| 73 | $1/37$ | $1/37$ |
| 140 | $8/333$ | $1/37$ |
| 144 | $4/185$ | $1/37$ |

The general question of whether **some** speed always has a shadow of length at least $2/N$ remains unresolved here.

## Finite checks

[shadows.cpp](search/shadows.cpp) tests the largest speed first. For each unsuccessful set the program checks successively slower speeds and records the first one that passes. It works in integer units with a turn of length $Q=NL$, where $L$ is twice the least common multiple of the speeds from 1 through the height $H$.

For pruning, consider proposed time intervals on which every remaining speed must be clear. A start is a left endpoint for some speed or a time at which the fastest speed crosses an integer or half integer. If the projection traverses $1/N$ of a turn without leaving a half circle, reflection gives a shadow of length at least $2/N$. Otherwise it suffices to traverse $2/N$ directly. For each trial collect the speeds that would block this interval. A set failing the largest-speed test must meet all these sets of blockers. At every surviving leaf the program intersects all clear intervals directly, projects them modulo one, and sums the lengths of their union. Isolated points contribute zero.

[check_shadows.py](search/check_shadows.py) independently verifies every exception and its alternative by rational arithmetic. It also checks every set through height 13 and the 74-runner example above. The finite checks are separate from the Lean proofs.

Through height 63 the search found 198 failures of the largest-speed test. The second largest worked in all 198. There are 75 failures through height 32, agreeing with note 2714842. The example at height 144 shows why the two choices cannot suffice without further hypotheses. See the [counts](data/shadows.tsv) and [exception list](data/shadows.txt). Each record contains a tag, the first successful alternative, and the speeds in ascending order.

```sh
g++ -std=c++20 -O3 search/shadows.cpp -o shadows
./shadows 2 63 >shadows.txt 2>shadows.log
python3 search/check_shadows.py
```

# Deletion and restoration in the Lonely Runner Conjecture

**Partial results. The full conjecture remains open here.** The Lean proofs show why an induction that always removes one of a fixed number of fastest runners cannot work by sliding within the same laps. For the same examples they construct a successful order using integer weights. No claim of priority is made.

## The problem

Fix an observer. Subtract the observer's speed from each of the others and take absolute values. Write $m$ for the number of other runners, $N=m+1$, and $\|y\|$ for the distance to the nearest integer. The desired time satisfies

$$\|t v\|\ge 1/N\qquad\text{for every relative speed }v.$$

The [Left to Solve problem](https://lefttosolve.com/p/LonelyRunnerConjecture.lonely_runner_conjecture) uses [this real-speed Lean declaration](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/LonelyRunnerConjecture.lean#L39). The choice of time may depend on the observer. The formal equivalence below retains signed real speeds, distinct runners, nonnegative time and the closed threshold, including repeated absolute relative speeds. The experiments use distinct positive integers.

## Equivalent coloring problems

For real speeds, join points of an interval whose separation equals an absolute relative speed. An ordered proper coloring of this graph is equivalent to the chosen-runner conclusion. For integer speeds at most $H$, one can instead ask for a binary word of length $2H-1$ avoiding certain block sums. [Proof and examples](COLORING.md) accompany the Lean equivalences in [Graph.lean](Graph.lean), [Words.lean](Words.lean) and [Winding.lean](Winding.lean). The last equivalence uses only the total number of color descents in each of several finite ranges.

[Squares.lean](Squares.lean) gives a local test by comparing the two paths around each four-edge square. With three colors it is automatic. [Extension.lean](Extension.lean) shows that every valid initial coloring on $3H$ vertices can be extended one vertex at a time. [Proof, construction and limitations](SQUARES.md).

[Anchor.lean](Anchor.lean) reduces the square checks to those involving a single speed $c$ on $2H+c-1$ vertices, together with one common congruence modulo $c$. When $1$ is a speed the congruence is automatic for $c=1$. [Proof and examples](ANCHOR.md).

[Reduction.lean](Reduction.lean) connects the original real-speed statement through any fixed runner count to finitely many of the binary-word tests. The [elementary reduction](REDUCTION.md) either rescales the speeds to integers or merges two speeds and controls the rounding error.

[Certificate.lean](Certificate.lean) implements a finite witness checker and completes the known case of up to four runners for arbitrary real speeds. Lean checks a list of 20 rational times covering all 7,140 required integer triples. [How the check works](REDUCTION.md#a-complete-small-case).

## Why the fastest choices can all fail

Delete a speed $x$. A successful induction on the smaller race might give a time $s$ at radius $1/m$. Try to move to a full solution $t$ at radius $1/N$ while keeping each remaining runner in its original lap. The lap of $v$ is the integer $\lfloor sv\rfloor$. The allowable part of a lap is an interval, so checking the two ends of the movement suffices.

For a concrete failure take $N=74$ and

$$V=(\{1,\ldots,73\}\setminus\{70,72\})\cup\{140,144\}.$$

All 36 full solutions modulo one have the form $p/74$ with $p$ coprime to 74. At each, two unchanged speeds are at opposite ends of their allowed intervals. Increasing the time hurts one and decreasing it hurts the other. Neither 140 nor 144 can be restored from a better time in the same laps. Removing 73 works. The race itself has a solution at $1/74$.

**Theorem** ([Obstruction.lean](Obstruction.lean), `fastest_obstruction`). For every $k$ there are $N$ and $N-1$ distinct positive integer speeds, split into a lower block $A$ and its $k$ fastest entries $B$, with a solution at $1/N$. For every full solution $t$, even after ignoring all of $B$, no time in the same laps of $A$ clears $A$ at any strictly larger radius. This excludes any fixed number of fastest choices for this method. It leaves open a choice from the entire race or a change of laps.

### Construction and proof

Take even $N$ and double selected even speeds $h=N-d>N/2$ in the initial list $1,\ldots,N-1$. Require that no integer in $[d,2d]$ be coprime to $h$.

* Suppose an original speed $h$ fails at a full solution. Write $ht=j+e$ with $|e|<1/N$. The doubled speed forces $|e|\ge1/(2N)$. Reflect time if needed so $e>0$. A common divisor $g>1$ of $j,h$ would make the retained speed $h/g$ fail.
* Choose $w$ in $[d,N)$ with $jw\equiv-1\pmod h$. It is odd, so it was retained. Its distance to a particular integer is $(1-we)/h$, which must be at least $1/N$. Thus $we\le d/N$ and $w\le2d$, contradicting the coprimality condition.
* All original speeds therefore clear. The $N$ points $0,t,\ldots,(N-1)t$ are mutually separated by at least $1/N$, so they form the regular polygon. The Lean proof derives the two opposite contacts by Dirichlet approximation and the same inverse argument. The speeds at the two contacts are units modulo even $N$, hence odd and unchanged.
* To construct $k$ holes, start with $N=4$ and no offsets. Repeat $k$ times the operation of adjoining the old $N$ as an offset and replacing $N$ by $N+(2N)!$. For every retained offset $d$, the integer $(2d)!$ divides $N-d$. This enforces the coprimality condition. All inserted speeds lie strictly between $N$ and $2N$, so $1/N$ works.

This construction uses the arithmetic of tight modifications studied by [Goddyn and Wong, Theorem 3.1](https://www.sfu.ca/~goddyn/Papers/063tight_lonely_runner.pdf), [Zhang](https://arxiv.org/abs/2608.13599) and [Alvarez](https://github.com/Gusanidas/lonely-runner-classification). The proof here focuses on what happens to the laps after deletions.

## Projected clear times

The same examples defeat a separate sufficient condition for any fixed number of fastest choices. Projecting the remaining runners’ clear times onto the deleted speed’s circle yields length strictly below $2/N$ for each doubled speed. For the next speed, $N-1$, the length is exactly $2/N$. See the [proof and tests](SHADOWS.md) and [Shadow.lean](Shadow.lean).

## A constructive deletion order

[Weights.lean](Weights.lean) proves a positive result for the same examples and a wider class. A **compatible chain** keeps the same lap numbers through successive deletions, attaining the bound $1/(s+1)$ whenever $s$ speeds remain. The times can change.

**Theorem** (`chain_of_bands`). Suppose $V$ consists of $T$ distinct speeds, includes $T$, and every entry is either in $[1,T]$ or an even integer in $[T+4,2T]$. Then $V$ admits a compatible chain. The complete family of fastest-deletion obstructions above satisfies these conditions, as proved by `chain_of_admissible`.

Assign label $L_v=0$ and weight $w_v=v$ in the lower range. In the upper range take $L_v=1$ and $w_v=\lfloor(v-T)/2\rfloor$. **Delete a minimum weight at each step.** When $s$ speeds remain use

$$t_s=\frac{s}{(s+1)T}.$$

In particular the first time is $1/(T+1)$, and the singleton at the end is at a half integer.

Here is the general sufficient condition (`chain_of_weights`). The scale $T$ is a positive integer. The speeds may be arbitrary positive reals. Take nonnegative integer labels and natural number weights such that

$$T L_v+w_v(L_v+1)\le v\le T(L_v+1).$$

If at least $s$ weights satisfy $s w_v\ge T$ for each possible size $s$, deleting minimum weights retains $s$ qualifying entries at stage $s$. The two speed inequalities then give

$$L_v+\frac1{s+1}\le t_s v\le L_v+1-\frac1{s+1}.$$

To check the count for the two ranges, $T$ itself suffices for $s=1$. For $s\ge 2$ map each failing lower entry into slot $2w_v-1$ and each failing upper entry into slot $2w_v-2$. These are positive, distinct by parity across the two ranges and distinct within each range by the weights. Since $(s-2)(w_v-1)\ge0$ and $s w_v<T$, every such slot is at most $T-s$. This proves the count.

In the obstruction family, $N-1$ is odd and unchanged. A doubled speed $2h$ must exceed $N+2$. Otherwise parity and $2h>N$ would give $2h=N+2$, making $h-1$ a number in $[N-h,2(N-h)]$ coprime to $h$. Thus $T=N-1$ gives exactly the two ranges needed here.

### Different multipliers for different speeds

The theorem `chain_of_multipliers` applies to a related family that can have much higher maximum speed. Start with $1,\ldots,T$, keep $T$ fixed, and replace each $i$ by $c_i i$ with a positive integer multiplier $c_i$. For each change require

$$2c_i(T+1-i)\le T.$$

Then the resulting indexed speeds admit a compatible chain. This condition on the product also appears in the near-consecutive classification of [Alvarez](https://github.com/Gusanidas/lonely-runner-classification). For the chain construction there is no additional coprimality condition or restriction on the number of changes. The proof does not require that the resulting entries be distinct.

Use label $c_i-1$. Keep weight $i$ for unchanged speeds and give a modified speed weight $T+2-i$. The product assumption is exactly the lower speed inequality for each changed entry. For the count use slots $2i-1$ for unchanged indices and $2(T+1-i)$ for changed indices. The same inequality as above places every failing slot in $[1,T-s]$ for $s\ge 2$. The fixed speed $T$ guarantees the final singleton.

### When one deletion suffices

Suppose that at time $t$ the $N-1$ moving runners occupy all nonzero points of the $N$-point grid. The Lean theorem `chain_grid_iff` in [Grid.lean](Grid.lean) shows that every feasible first deletion extends to a complete compatible chain. Delete the other extreme next. From then until the singleton, the original time works again. The [proof and two-way test](GRID.md) also give an explicit family with arbitrarily large speeds and a failure at prescribed laps for speeds $1,3,10$.

## Exact tests

[Restoration.lean](Restoration.lean) proves two reductions. For any nonempty set of remaining positive speeds and a stronger radius $R$, a starting time can be chosen at a left endpoint $(j+R)/v$. At a fixed start $s$, test $s$ and the two times $(\operatorname{round}(sx)\pm r)/x$ for the restored speed, where $0<r<R$ is the target. If restoration fails, two remaining speeds $a,b$ (possibly equal) and integers $i,j$ satisfy

$$R(a+b)\le aj-bi < r(a+b+2ab/x).$$

This follows by taking a runner blocking each boundary and eliminating the common time. The pair test can rule out a failure using arithmetic alone. For $R=1/m$ and $r=1/(m+1)$ it implies the familiar sufficient condition $x\ge m\max W$ for restoring $x$ to a smaller race $W$ with a strong witness.

[Chains.lean](Chains.lean) deals with repeated deletions. Fix lap integers $L_v$. At size $m$ the feasible intervals have a common point exactly when

$$(a+b)/(m+1)\le a(L_b+1)-bL_a$$

for every ordered pair $a,b$. This is the usual comparison of every lower endpoint with every upper endpoint. The theorem `lonely_iff_fits` connects the existence of such labels to the chosen-runner statement. The existence of a compatible chain is sufficient for the conjecture. Its universal existence is unproved.

The exchange theorem `Chain.exchange` restricts the next deletion to either endpoint of a hardest pair, meaning a pair whose condition at every size implies all others at that size. In a successful order, move the first deletion of a member of that pair to the front. Up to its original position the pair used to be present, so every pair can meet each of the intervening bounds.

## Checks

With Lean and Lake installed, run the following in this directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 search/crosscheck.py
python3 search/words.py
python3 search/winding.py
python3 search/greedy_case.py
python3 search/check_shadows.py
python3 search/check_squares.py
python3 search/triples.py
python3 search/check_peaks.py
python3 search/check_grid.py
python3 search/check_anchor.py
python3 search/greedy_anchor.py
```

Lean and Mathlib are pinned to 4.33.1. The declarations in [Audit.lean](Audit.lean) use only `propext`, `Classical.choice` and `Quot.sound`. The finite search results are separate computational evidence. See [the search notes](search/README.md) and [data](data) for exact ranges, algorithms and reproduction commands.

The remaining gap is the existence of feasible lap integers for every number of runners and every admissible speed assignment. A finite height limit or a counterexample to the fastest-deletion rule cannot decide that assertion.

# When one deletion decides the entire order

Suppose $N-1$ positive speeds have phases $1/N,2/N,\ldots,(N-1)/N$ in some order at a time $t$, with $N\ge3$. Index the speeds by these phases, so

$$tv_j=L_j+j/N,\qquad 1\le j<N.$$

Keep the lap numbers $L_j$ throughout. At a stage with $k$ speeds the required distance from an integer is $1/(k+1)$. The time can vary between stages.

**Theorem** ([Grid.lean](Grid.lean), `chain_grid_iff`). A compatible deletion order exists if and only if a single deletion leaves a feasible race at radius $1/(N-1)$ in the given laps. Every feasible first deletion can be completed.

The grid assumption already gives the original lonely time. The theorem concerns the stronger requirement of a nested sequence of races.

## Why the later stages work

The first deletion must remove index $1$ or $N-1$. Otherwise the lower bound for index 1 requires increasing the time, and the upper bound for index $N-1$ requires decreasing it. After that first step, delete the other extreme. Continue in the order

$$N-2,\ 2,\ N-3,\ 3,\ \ldots$$

until the list is exhausted, skipping any repeats. At the singleton stage use the midpoint of its lap.

For $2\le k\le N-3$ go back to the original time $t$. To check this, assign ranks $w_j=\min(2j,2(N-j)-1)$. The two extremes had ranks 1 and 2. Every index now surviving has rank at least $N-k$. Write $d=\min(j,N-j)$. Then $d\ge2$ and $N\le k+2d$. Since $(k-1)(d-1)\ge1$, we have

$$N\le k+2d\le(k+1)d.$$

Thus $d/N\ge1/(k+1)$, as required. Lean proves this argument in `chain_after_one` and uses it in `chain_grid_iff`.

## A two-way numerical test

After deleting $N-1$, the earliest possible time for index 1 is

$$t_+=t+\frac1{N(N-1)v_1}.$$

All remaining lower bounds hold there, so it suffices to test the upper bounds there. In the opposite direction delete 1 and use $t_-=t-1/(N(N-1)v_{N-1})$. Substitution in the two sets of inequalities gives the following equivalent test. At least one of these rows must hold in full.

| First deletion | Inequalities |
|---|---|
| $N-1$ | $v_j\le ((N-1)(N-j)-N)v_1$ for every $1\le j\le N-2$ |
| $1$ | $v_j\le ((N-1)j-N)v_{N-1}$ for every $2\le j\le N-1$ |

In particular, the first row holds if every remaining speed is at most $(N-2)v_1$. The Lean theorem `chain_of_grid` proves this sufficient case directly. It also allows a positive lower bound $A\le v_1$ in place of $v_1$ in this sufficient condition. The exact two-row formulas here are algebraic consequences of the first-deletion criterion.

For example, let the integer speeds represent all the nonzero residues modulo $N$ once each, and let their maximum $H$ be coprime to $N$. Take $p$ inverse to $H$ modulo $N$. At $t=p/N$ the indices are permuted and $v_1=H$, so the sufficient case applies with no bound on $H$.

## A failure for a prescribed grid

At $t=1/4$ take speeds $1,3,10$. They occupy all three nonzero grid positions. To reach radius $1/3$ in the same laps, their individual intervals of allowable times are

$$[1/3,2/3],\quad [1/9,2/9],\quad [7/30,4/15].$$

These are pairwise disjoint. Thus the first deletion can fail even with perfect spacing. This example concerns the given laps only. It has a different successful chain, as the [independent check](search/check_grid.py) verifies. That script also compares the two-row test with unrestricted recursive deletion on a finite family.

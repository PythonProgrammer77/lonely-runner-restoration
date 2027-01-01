# From real races to a finite collection of distance graphs

[Reduction.lean](Reduction.lean) proves `RunnerReduction.real_iff_finite_graphs`. For each nonnegative integer $n$, the following statements are equivalent.

* Every race with at most $n+1$ runners, distinct signed real speeds and any chosen observer has a nonnegative lonely time at the closed threshold.
* For every $m\le n$ and every set $V$ of $m$ positive integers at most $H_m=\binom{m+1}{2}^{m-1}$, the [binary-word coloring test](COLORING.md) passes on vertices $0,\ldots,2H_m-1$. The empty set needs no test.

The threshold for an $m$-speed integer set is $1/(m+1)$. The bound is enormous. For instance $H_3=36$, $H_4=1000$ and $H_5=50625$. The tables in this repository use different, much smaller, limits on maximum speed.

The reduction of real speeds to integers and the existence of bounds of this size are known. See the [Lonely Runner survey](https://arxiv.org/abs/2409.20160) and [Malikiosis, Santos and Schymura](https://arxiv.org/abs/2411.06903). For a related integer merging argument see [this Left to Solve lemma](https://github.com/lefttosolve2/open-math-agents/blob/740e0fefb593226ef0d8f83b4e152b128aeb33e4/reductions/LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R2.H3.R1.H2.R1.lean#L2206-L2353). The [Left to Solve notes](https://lefttosolve.com/p/LonelyRunnerConjecture.lonely_runner_conjecture) also include an earlier reduction by techsin (2714296) with a stronger bound on the sum, using translated rays. The proof here uses a single simultaneous approximation of the real speeds and a rounding step. It bounds the **maximum** speed in the integer test.

## Proof

The direction from real races to the tests follows by adding the stationary observer to $V$ and using the floor coloring. In the other direction, first recover the integer times from the words. In the original race subtract the observer's speed, take absolute values, and remove duplicates. This gives a set $S$ of positive reals. A time at radius $1/(|S|+1)$ suffices, since the original race may have more than $|S|+1$ runners. Negating the time preserves all distances.

Induct on $m=|S|$. The empty case is vacuous. Write $M=\max S$ and $B=m(m+1)/2$. Consider the $B^{m-1}+1$ points

$$\left(\{j x/M\}\right)_{x\in S\setminus\{M\}},\qquad 0\le j\le B^{m-1}.$$

Partition each coordinate into $B$ half-open intervals of equal length. Two points belong to the same box. Subtract their indices to get $1\le q\le B^{m-1}$ and set $u=q/M$. Subtracting the corresponding integer parts gives integers $z_x$ such that

$$e_x=ux-z_x,\qquad |e_x|<1/B,\qquad e_M=0.$$

If all the errors vanish, the scaled set $uS$ consists of distinct positive integers at most $q$. The integer test gives the desired time after rescaling.

Otherwise choose $a,b$ minimizing and maximizing $e_x/x$, respectively. Their ratios differ because one of the errors is zero. Put $A=e_b-e_a$, $C=a-b$, and

$$g(x)=Ax+Ce_x=bx(e_b/b-e_x/x)+ax(e_x/x-e_a/a).$$

Every $g(x)$ is positive, since the two summands are nonnegative and at least one is positive. Moreover $g(a)=g(b)$, so the image has at most $m-1$ elements. Induction supplies $t$ such that every $t g(x)$ is at least $1/m$ from an integer.

Choose the nearest integer $k$ to $tC$ and use the original time $s=tA+ku$. Now

$$t g(x)=sx-k z_x+(tC-k)e_x.$$

The term $k z_x$ is an integer. The absolute error in the last term is strictly less than

$$\frac{1}{2B}=\frac{1}{m}-\frac{1}{m+1}.$$

Thus $s$ gives **strictly** more than $1/(m+1)$ in this branch. The bound is independent of the size of $t$. Equality is possible in the exact integer branch and is retained throughout.

## A complete small case

[Certificate.lean](Certificate.lean) implements a sufficient finite test for any speed count. Given a list of samples $p/q$, it chooses the largest remaining speed $v$, filters the list to samples at which this speed clears, and recurses on smaller speeds. For the residue $r=pv\bmod q$, the test is

$$q>0,\qquad q\le Nr,\qquad Nr+q\le Nq.$$

A leaf succeeds if any sample survives. The Lean theorem `certificate` proves that successful coverage gives a time for each speed set of the specified size and height. Failure could just mean that the list omitted the needed times.

For four runners the reduction requires the triples from $1,\ldots,36$. The [sample generator](search/triples.py) repeatedly chooses a rational time covering the largest number of currently uncovered triples. It produced a list of 20 samples. The Lean kernel checks all 7,140 triples with this list using `decide +kernel`. No Python result is assumed in the proof.

The theorem `four_runners` combines this certificate, the smaller cases and the reduction. It proves the full real-speed statement for all counts at most four. This familiar special case serves as an end-to-end check of the method. There is no certificate here covering all counts.

## Unresolved step

For each fixed $n$ this leaves only finitely many coloring instances. The size limit still depends on $n$. A proof needs the test to pass for every $n$, or a counterexample needs a verified failing instance.

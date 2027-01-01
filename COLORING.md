# Distance-graph coloring and the lonely runner problem

A proper coloring assigns different colors to the endpoints of every edge. A [standard connection with distance graphs](https://arxiv.org/abs/2409.20160) is to join integers whose difference in absolute value is a speed. A lonely time gives a coloring by multiplying a vertex by the time, reducing modulo one and dividing the circle into equal arcs. Ordinary proper coloring alone loses information about this multiplication. The two equivalences below specify extra order conditions and prove the reverse implications.

## Real speeds

Fix an observer $r$ among $N$ runners. Let $v_i=|u_i-u_r|$ for $i\ne r$ and take $H$ at least as large as every such distance. On $[0,2H]$, join $x$ to $x+v_i$ whenever both are in the interval.

**Theorem** ([Graph.lean](Graph.lean), `lonely_iff_ordered_coloring`). A nonnegative lonely time for this observer exists if and only if this graph has a proper coloring given by an integer function $F$ modulo $N$, with the following order condition. The function is nondecreasing, and some $\varepsilon>0$ satisfies

$$0\le F(y)-F(x)\le 1\quad\text{whenever}\quad 0\le y-x\le\varepsilon.$$

The Lean function is defined on the whole line. Edge constraints are restricted to the indicated interval. One can extend an ordered lift from that interval by constants.

**From a time to a coloring.** Use $F(x)=\lfloor Ntx\rfloor$. It satisfies the order condition, for example with $\varepsilon=1/(Nt+1)$. If the colors of $x$ and $x+v$ agree, their lifted difference is $kN$ for some integer $k$. The two floor errors give $|Ntv-kN|<1$, contradicting the required separation.

**From a coloring to a time.** For every speed $v$, write $D_v(x)=F(x+v)-F(x)$. A small positive shift of $x$ changes $D_v$ by at most one. The integer $D_v$ cannot be divisible by $N$, by properness. Subdividing a shift into small steps therefore gives a single integer $L_v$ satisfying

$$A_v=NL_v+1\le D_v(x)\le N(L_v+1)-1=B_v$$

over the entire range of starts.

Take two speeds $a,b$. We claim $A_a/a\le B_b/b$. Otherwise choose $p$ strictly between the two ratios. On $[0,a+b]$ step from $x$ to $x+a$ if $x\le b$, and to $x-b$ otherwise. Each step increases $F(x)-px$ by at least

$$\min(A_a-pa,pb-B_b)>0.$$

The interval is invariant and the potential is bounded there, an impossibility after sufficiently many steps. This works for irrational ratios too.

Thus the intervals $[A_v/v,B_v/v]$ meet pairwise, so they have a common point. Dividing that point by $N$ gives a time with the required distances. Its absolute value works as well. The single-runner case is vacuous.

## Integer speeds and a binary word

For a nonempty set $V$ of positive integer speeds, write $N=|V|+1$ and take an integer $H\ge\max V$. Use vertices $0,1,\ldots,2H-1$ and edges at distances in $V$.

**Theorem** ([Words.lean](Words.lean), `time_iff_binary` and `time_iff_smooth`). The following conditions are equivalent.

1. Some time clears all speeds at radius $1/N$.
2. There is a proper coloring modulo $N$ with an integer lift $F$ whose successive increments are in $\{b,b+1\}$ for some integer $b$.
3. There is a proper coloring modulo $N$ with an integer lift such that $|D_v(i+1)-D_v(i)|\le1$ wherever both windows of length $v\in V$ are defined.

Condition 2 is a binary word problem. Choose $b$ and $2H-1$ bits. For every block of length $v\in V$, the number of ones plus $bv$ must avoid multiples of $N$. The base can be considered modulo $N$.

The same floor construction proves 1 implies 2. Subtracting consecutive windows proves 2 implies 3. For 3 implies 1 the integer bands above still apply. A finite identity replaces the rotation argument,

$$\sum_{i=0}^{b-1}D_a(i)=\sum_{i=0}^{a-1}D_b(i).$$

Both sums telescope to the sum of the first $a+b$ values of $F$ minus the sums of the first $a$ and first $b$ values. Their comparison gives $bA_a\le aB_b$.

## A test using only color descents

Take positive integer speeds with greatest common divisor one, and color the same $2H$ vertices properly using colors $0,\dots,N-1$. Define the integer

$$Z_{ab}=\sum_{i=0}^{b-1}[C(i)>C(i+a)]-\sum_{i=0}^{a-1}[C(i)>C(i+b)].$$

**Theorem** ([Winding.lean](Winding.lean), `time_iff_consistent`). A lonely time exists if and only if there is a proper coloring satisfying

$$aZ_{bc}-bZ_{ac}+cZ_{ab}=0$$

for all triples of speeds. These are aggregate conditions. They put no local bound on how quickly colors change.

To see why, let $d_v(i)$ be the representative of $C(i+v)-C(i)$ in $1,\ldots,N-1$. By the rectangle identity,

$$NZ_{ab}=\sum_{i=0}^{b-1}d_a(i)-\sum_{i=0}^{a-1}d_b(i).$$

In particular, $Z$ depends only on the colors modulo $N$. Lean allows arbitrary integer representatives and uses the difference of sums of floor quotients in the opposite order. For representatives between $0$ and $N-1$, each quotient is the negative of the descent indicator.

A floor coloring obtained from a lonely time has $d_v(i)=D_v(i)-NL_v$ for the lap labels from the window argument. Substitution gives $Z_{ab}=aL_b-bL_a$, so the triple equations follow.

Conversely choose Bézout coefficients $p_c$ satisfying $\sum_{c\in V}p_c c=1$. This is the hypothesis `Primitive V` in the code. Set

$$L_b=\sum_{c\in V}p_c Z_{cb}.$$

By the triple equations, $aL_b-bL_a=Z_{ab}$. The two sums of positive residues give $NZ_{ab}\ge b-(N-1)a$. Combining the two identities yields $N(a(L_b+1)-bL_a)\ge a+b$. These are exactly the lap inequalities. Any common divisor can be removed from all speeds before using this criterion by rescaling time.

For example, assigning the smallest available color at each successive integer for $V=\{1,4,5\}$ gives an eventual period of $3,2,3,0,1,0,1,2$. None of the 8 shifts and 24 label permutations satisfies the triple equation. The floor coloring at time $1/3$ does. [The verification](search/winding.py) tests all 192 cases.

## What remains

These equivalences leave open how to construct a suitable coloring for arbitrary inputs. For example, trying every base and always appending the smaller allowed step when possible can get stuck. On $V=\{1,4,16\}$ with four colors, bases $0,1,2,3$ give only $3,15,15,3$ steps, respectively, before both choices fail. The time $1/3$ works and yields a valid word. See [the small check](search/words.py).

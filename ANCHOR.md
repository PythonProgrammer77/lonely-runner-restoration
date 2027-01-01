# Checking squares along a single speed

Choose a nonempty finite set $V$ of positive integer speeds, an integer $H\ge\max V$, a positive number of colors $N$ and a distinguished speed $c\in V$. No coprimality assumption is needed.

**Theorem** ([Anchor.lean](Anchor.lean), `time_iff_anchor`). A time with $\|tv\|\ge 1/N$ for all $v\in V$ exists if and only if the following coloring exists on the $2H+c-1$ vertices $0,\ldots,2H+c-2$.

1. Use colors $0,\ldots,N-1$ and color the distance graph properly at every length in $V$.
2. For each $v\in V$ and $0\le i\le H-2$, compare the two paths from $i$ to $i+c+v$ with edge lengths $c,v$ in opposite orders. The sums of the positive color increments modulo $N$ must be equal **as integers**. These are the [square equations](SQUARES.md), restricted to one choice of the first edge length.
3. For the winding counts defined below, require one integer $p$ satisfying $Z_{cv}(0)+vp\equiv0\pmod c$ simultaneously for all $v\in V$. It suffices to try $0\le p<c$.

For $c=1$ only the first two conditions remain, on $2H$ vertices (`time_iff_unit`). For other choices of $c$, the proof uses the third condition to recover integral lap numbers. As usual the lonely runner instance is $N=|V|+1$.

## Proof

Let $C$ be a coloring, write $Q_v(i)=\lfloor(C(i+v)-C(i))/N\rfloor$, and put

$$Z_{ab}(k)=\sum_{i=0}^{a-1} Q_b(i+k)-\sum_{i=0}^{b-1} Q_a(i+k).$$

Using other integer representatives of the colors leaves these differences unchanged by telescoping. For representatives in the specified range, $Q_v(i)$ is minus the indicator of a drop in color along the edge.

Given a time, use $C(i)=\lfloor Nti\rfloor$ modulo $N$. In the unreduced representatives, the integer quotient on every edge of length $v$ is $L_v=\lfloor tv\rfloor$, and no edge has increment zero modulo $N$. Thus all squares commute and $Z_{cv}(0)=cL_v-vL_c$. Take $p=L_c$.

Conversely, each checked square says $Z_{cv}(i+1)=Z_{cv}(i)$. In particular $Z_{cv}$ is constant on shifts $0,\ldots,H-1$. For $a,b\in V$ we have

$$\sum_{k=0}^{c-1} Z_{ab}(k)=aZ_{cb}(0)-bZ_{ca}(0).$$

To verify this, replace the two products on the right with sums over $a$ and $b$ consecutive shifts, respectively. Expand all terms. The two double sums of $Q_c$ cancel upon exchanging the summation indices. The remaining two sums are the left side. Individual $Z_{ab}(k)$ may vary.

For each shift $k$ the [residue identity](COLORING.md#a-test-using-only-color-descents) gives

$$a+b\le N(Z_{ab}(k)+a).$$

The shifted block of $2H$ vertices needed here ends at most at $2H+c-2$. Set $L_v=(Z_{cv}(0)+vp)/c$, an integer by condition 3. Summing the inequalities over all $c$ shifts, substituting the double-sum identity and cancelling $c$ gives

$$a+b\le N\big(a(L_b+1)-bL_a\big).$$

These are the pairwise comparisons of the lower and upper endpoints of the intervals $[(L_v+1/N)/v,(L_v+1-1/N)/v]$. Their intersection provides a time.

## Two checks of the hypotheses

* For $V=\{1,2,4\}$, $N=4$, $c=1$, the colors $0,1,2,0,1,2,0,3$ pass the test. On the square of lengths 2 and 4 starting at 1 the path sums are 6 and 2. The untested square can genuinely fail. Time $1/3$ clears the speeds.
* For $V=\{1,3,4,5\}$, $N=4$, $c=4$, repeat $0,1,0,1,2,3,2,3$. The coloring is proper and every square involving 4 commutes because adding 4 to the vertex adds 2 to the color modulo 4. Yet $Z_{41}(0)=-1$ and $Z_{43}(0)=0$ would require both $p\equiv 1$ and $3p\equiv0$ modulo 4. There is no time at radius $1/4$. By reflection speed 1 restricts the time to $[1/4,1/2]$. Speed 3 leaves only $1/4$ and $[5/12,1/2]$. Speed 4 cuts this down to $[5/12,7/16]$, where speed 5 fails. This example has four speeds and four colors. The conjecture asks for five colors here.

[Check the examples](search/check_anchor.py). The outstanding problem is to construct a coloring meeting all three conditions for arbitrary $V$ and $N=|V|+1$.

## Why a greedy construction can stop early

Start with color 0. Choose the anchor $c$, a base $b$ modulo $N$ and a residue $p$ modulo $c$. At each vertex try colors in cyclic order starting from the last color plus $b$. Accept the first color preserving properness, the required completed squares and every congruence as soon as its two sums are known. One can also leave $p$ unspecified and keep all common residues still possible.

For $V=\{2,9,10,11\}$ and $N=5$ both versions stop with at most 20 vertices over every choice of parameters. The shortest required length is 23. Time $2/15$ gives phases $4/15,3/15,5/15,7/15$, so its floor coloring succeeds for every anchor. [Reproduce the test](search/greedy_anchor.py).

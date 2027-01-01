# A local coloring test and an extension theorem

Take a finite set $V$ of positive integers with greatest common divisor one, and let $H\ge\max V$. Choose any positive integer $N$ as the number of colors. Use the vertices $0,\ldots,3H-1$ with edges at distances in $V$. The colors are read in cyclic order modulo $N$.

For a proper coloring $C$ and speed $a$, write $d_a(i)$ for the representative of $C(i+a)-C(i)$ in $1,\ldots,N-1$. Compare the two paths from $i$ to $i+a+b$ that use the two edge lengths $a,b$ in different orders. Require

$$d_a(i)+d_b(i+a)=d_b(i)+d_a(i+b)$$

as integers for every such square. Equality modulo $N$ is automatic.

**Theorem** ([Squares.lean](Squares.lean), `time_iff_squares`). This graph has a proper coloring satisfying the square equations if and only if there is a time $t$ with $\|tv\|\ge 1/N$ for every $v\in V$. The lonely runner problem takes $N=|V|+1$.

**Corollary** (`third_iff_colored`). For $N=3$, ordinary proper three-coloring of this finite graph is equivalent to a time with clearance $1/3$, regardless of the size of $V$. Each two-edge sum is 2, 3 or 4. Two such sums agreeing modulo 3 must be equal. With four colors they can differ, as on a square colored $0,1,2,3$ in order around its boundary.

## From squares to lap numbers

Write $F$ for any choice of integer color representatives. Define

$$Q_a(i)=\left\lfloor\frac{F(i+a)-F(i)}{N}\right\rfloor.$$

The square equations hold for $d$ exactly when they hold for $Q$, since the unmodified differences telescope on both paths. This is the form used in Lean. A coloring arising from $F(i)=\lfloor Nti\rfloor$ at a lonely time has $Q_a(i)=\lfloor ta\rfloor$ at every start. This proves the forward construction.

For the converse define the shifted winding count

$$Z_{ab}(k)=\sum_{i=0}^{a-1}Q_b(i+k)-\sum_{i=0}^{b-1}Q_a(i+k).$$

Its change from $k$ to $k+1$ is exactly the difference of the two path sums of $Q$ at $k$. Thus it stays constant wherever the required squares fit. For $a,b,c\in V$, sum $Z_{ab}(k)$ over $0\le k<c$ and add the two cyclic permutations. Every double sum occurs twice with opposite signs after exchanging the order of summation. The largest required index is at most $a+b+c-1\le3H-1$. This gives

$$cZ_{ab}(0)+aZ_{bc}(0)+bZ_{ca}(0)=0.$$

The [aggregate winding argument](COLORING.md#a-test-using-only-color-descents) recovers integer lap numbers and a time from these identities. Normalizing all speeds by their common divisor before forming the graph allows the same test for any nonempty integer speed set.

## Extending any valid prefix

**Theorem** ([Extension.lean](Extension.lean), `extend`). Any proper coloring of vertices $0,\ldots,J-1$ satisfying the square equations can be extended to vertex $J$ without changing earlier colors, provided $J\ge3H$. This part needs no coprimality assumption.

For a nonempty set of speeds, let $k_a$ be the desired quotient of the edge from $J-a$ to $J$. The square based at $i=J-a-b$ requires

$$k_a-k_b=\Delta_{ab},\qquad \Delta_{ab}=Q_a(i)-Q_b(i).$$

For any three lengths $a,b,c$, the earlier squares at $J-a-b-c$ give $\Delta_{ac}-\Delta_{bc}=\Delta_{ab}$ by addition. Fix one $c$ and take $k_a=\Delta_{ac}$. All required differences are now satisfied.

Put $B_a=F(J-a)+Nk_a$. The new integer color $Y$ must satisfy

$$B_a+1\le Y\le B_a+N-1.$$

For $i=J-a-b$, one has $B_a-B_b=d_b(i)-d_a(i)\le N-2$. Consequently $Y=1+\max_a B_a$ works for every incoming edge. The equations for the quotients ensure all new squares are valid.

## The remaining difficulty

An extension theorem after length $3H$ leaves the construction of the initial prefix open. For $V=\{1,3,4\}$, choosing the smallest label that preserves properness and all completed squares gives $0,1,0,1,2$ and cannot color vertex 5. A floor coloring at time $3/7$ succeeds. For $V=\{1,5,8,9\}$, choose a base $b$ and always minimize the allowed difference from the previous color minus $b$ modulo 5. The five bases yield only 9, 9, 10, 13 and 13 vertices, respectively, short of the required 27. Time $2/7$ works. [Check both examples](search/check_squares.py).

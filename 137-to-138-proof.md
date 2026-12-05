# Extending 137 lines at order 12

**Theorem.** Let $P$ have 157 points, and let $\mathcal B$ consist of 137 distinct 13-element subsets of $P$. Suppose any two members of $\mathcal B$ meet in exactly one point. Then there is a 13-element subset of $P$ meeting every member of $\mathcal B$ in exactly one point.

This is a mathematical proof with finite integer checks, building on the [Lean-checked 138-to-139 argument](https://github.com/lefttosolve2/open-math-agents/blob/1c0dc481caf15fcb6713e694ecd98154685bf387/proofs/Erdos723.erdos_723.variants.eq_12.R1.H1.R1.H1.R1.H1.R1.H2.lean). The extension proved here is not yet checked in Lean. Together with the [already verified subsequent extensions](https://wiki.lefttosolve.com/api/frontier/Erdos723.erdos_723.variants.eq_12), constructing the 137 blocks would suffice for the original existence question.

## 1. Deficiencies and the residual Gram matrix

Let $B$ be the $137\times157$ incidence matrix, $r=B^{\mathsf T}\mathbf1$, $d=13\mathbf1-r$, and $\delta=20$. The 13-point blocks through any point intersect only there, so $0\le r_p\le13$. Set $G=12I+J-B^{\mathsf T}B$. For distinct points, $G_{pq}=1$ exactly when no block contains both, and $G_{pp}=d_p$. Call such uncovered pairs edges.

If a point has deficiency 1, take it together with its 12 uncovered neighbors. Any block through the point meets this set there, and any other block meets the 12 blocks through the point in 12 distinct covered points. Its 13th point lies in the new set. We may therefore assume no deficiency is 1.

From $BB^{\mathsf T}=12I+J$ one gets
\[
G^2=12G+dd^{\mathsf T},\qquad G\mathbf1=13d,\qquad
GB^{\mathsf T}=d\mathbf1^{\mathsf T},\qquad Gd=(12+\delta)d.
\]
For example, writing $A=B^{\mathsf T}B$ gives $A^2=12A+rr^{\mathsf T}$ and $A\mathbf1=13r$; substituting gives the first identity. The last identity follows from $d=13\mathbf1-B^{\mathsf T}\mathbf1$. The trace of $G$ is $13\delta$. On $d^\perp$, the eigenvalues are 0 and 12, whereas on $d$ the eigenvalue is $12+\delta$. Thus $G$ is positive semidefinite of rank $\delta$.

Choose vectors $u_p$ that span a real Euclidean space $W$ of dimension $\delta$ with Gram matrix $G$. Set $v=\frac1{13}\sum_p u_p$. The identities imply
\[
u_p\cdot v=d_p,\quad \|v\|^2=\delta,\quad
\sum_{p\in L}u_p=v\ \ (L\in\mathcal B),\quad
\sum_p u_pu_p^{\mathsf T}=12I_W+vv^{\mathsf T}.
\]
For the final identity, taking inner products with every pair of spanning vectors reduces it to $G^2=12G+dd^{\mathsf T}$.

In particular, if $e$ is a unit vector with $e\cdot v=1$ and $u_p\cdot e$ integral for all $p$, put $c_p=u_p\cdot e$. Then $\sum_p c_p=\sum_p c_p^2=13$ and $\sum_{p\in L}c_p=1$. Since an integer satisfies $c(c-1)\ge0$, every $c_p$ is 0 or 1. The support is the desired block.

## 2. Exact finite bounds

The first and second deficiency moments are $\sum d_p=13\delta$ and $\sum d_p(d_p-2)=\delta(\delta-14)$, since $Gd=(12+\delta)d$ and $G\mathbf1=13d$. A point of deficiency $j$ has $12j$ neighbors and the sum of $d_q-2$ over those neighbors is $j(\delta-12-j)$. It follows that $d_p\le8$. For a neighbor of deficiency $k\ge3$, its own neighbor budget also implies $k(8-k)\ge j-2$.

Write $R$ for the set of deficiency-2 points, and give $R$ the uncovered-edge adjacency. Every point with $d_p\ge3$ has $d_p(d_p-2)\ge d_p$. Hence the deficiency mass off $R$ is at most 120, leaving $2|R|\ge260-120=140$. A root has 24 neighbors and excess budget 12. Each neighbor off $R$ uses at least one unit of that budget, giving root degree at least 12. The exact enumeration in [deficit20-profiles.cjs](experiments/deficit20-profiles.cjs) supplies the finer bounds used in the connectivity certificate.

**Connectivity.** Distinct nonadjacent roots have four common neighbors and adjacent roots have twelve, from the off-diagonal entries of $G^2$. If the root graph disconnects, take a smallest component of size $s$ and put $t=|R|-s$. For minimum degree $k$, each component has size at least
\[
1+k+\left\lceil\frac{\max(0,k(k-13))}{4}\right\rceil.
\]
Indeed, for a vertex with degree at least $k$, each of its neighbors has at least $k-13$ further neighbors outside its closed neighborhood when this number is positive. Each outside vertex meets the original neighbor set in at most four vertices.

For a point $h$ of higher deficiency let $a_h,b_h$ count its root neighbors in the two parts of the cut, and $w_h=d_h-2$. Then
\[
\sum_h a_hb_h=4st,\qquad
\sum_h w_ha_h=12s,\qquad \sum_h w_hb_h=12t.
\]
The first equation follows because none of the four common neighbors of a cross pair is a root. The last two follow by summing the excess-neighbor budget of a root. The scripts bound the left side of the first equation above by maximizing $a_hb_h-\lambda w_ha_h-\mu w_hb_h$ per deficiency class and then adding back the two moment terms. For 101 profiles the single-multiplier bound works at both endpoints of the interval for $s$, and hence throughout by concavity of the difference from $4st$. For the remaining seven, [deficit-cut-dual.cjs](experiments/deficit-cut-dual.cjs) checks all 190 possible cut sizes using integer multipliers after clearing denominators. All are excluded.

**Half-integral exclusion.** This will be used whenever there are $m$ orthonormal coordinates $e_i$ with $e_i\cdot v=1$, all roots have their full norm in those coordinates, and every point has either integral values in all those coordinates or values in $\mathbb Z+\tfrac12$ in all of them. The set $H$ of the latter points is disjoint from $R$, and $|H|m\le4(13m-2|R|)$ by the frame identity. Every old block contains an even number of $H$ points by summing a coordinate on that block. If the minimum deficiency of $H$ is $j$, its pencil therefore gives $|H|\ge14-j$, while $4j\ge m$ and $|H|\le\sum_{i\ge j} n_i$, where $n_i$ is the count of deficiency-$i$ points. Distinct root supports give $2|R|\le m(m-1)$, hence $m\ge13$ and $j\ge4$. If $j\ge5$, the contribution of $H$ to the excess is at least $(14-j)j(j-2)>120$ for each $5\le j\le8$. Thus $j=4$, $m\le16$, and $|H|\ge10$. Each point of $H$ contributes at least 4 to the difference between the excess and the deficiency mass off $R$, because $d_p(d_p-2)-d_p=d_p(d_p-3)\ge4$ there. All other terms in this difference are nonnegative. The mass off $R$ is at most $120-40=80$, so $2|R|\ge180$. Now $10m\le4(13m-180)$ forces $m\ge18$, a contradiction. [Lean bounds and half-integral exclusion](lean/Deficit20Profiles.lean)

## 3. The root graph is a line graph

The lattice generated by $\{u_p:p\in R\}$ is integral and positive definite. It is discrete, since in coordinates relative to a basis of independent generators its vectors have integer inner products against that basis. Its squared-norm-2 vectors form a simply laced root system: reflection in one of them is an isometry preserving the lattice. The system is irreducible by the connectivity just proved. If its rank is $m_0$, the polynomials $(u_p\cdot x)^2-u_p\cdot x$ for $p\in R$ are linearly independent by evaluation on the roots. Thus $|R|\le m_0(m_0+3)/2$, and $m_0\ge11$.

By the [ADE classification](https://sites.math.washington.edu/~julia/notes/Lie_Algebras_UW2023.pdf#page=53), the lattice is of type $A$ or $D$, so the roots have two coordinates equal to $\pm1$ in the standard models. We use the standard realization of type $A_m$ by $e_i-e_j$ in the sum-zero subspace of $\mathbb R^{m+1}$ and type $D_m$ by $\pm e_i\pm e_j$ in $\mathbb R^m$. Distinct roots cannot have the same two-coordinate support. Otherwise their dot product is zero and their signs agree at one coordinate and disagree at the other. Any neighbor of either is then a neighbor of both, since an intersection only in the disagreeing coordinate would give a negative dot product with one of them. This would give at least 12 common neighbors in $R$, contradicting the bound four. At a coordinate shared by two different supports the signs agree. After changing coordinate signs, every root is $e_i+e_j$. The supports are the edges of a connected simple graph on the active coordinates. Denote the number of these coordinates by $m$.

If this graph is nonbipartite, its edge sums span the full coordinate space. Transfer its orthonormal basis to $W$. From $(e_i+e_j)\cdot v=2$, connectivity and an odd cycle give $e_i\cdot v=1$ for every $i$. Every point has integral sums on the edges, hence integral coordinates or half-integral coordinates throughout, again by connectivity and an odd cycle. The half-integral exclusion applies, and §1 gives the new block.

## 4. Sizes of bipartite coordinate graphs

Let the part sizes be $a,b$, with $a\le b$ and $m=a+b$. The span of the edge sums is the hyperplane perpendicular to the sign vector $s$, which has entries $+1$ and $-1$ on the two parts. This follows because an orthogonal vector has opposite values on every edge of a connected bipartite graph. Hence $m\le21$. If $m=21$, the edge span already has dimension 20 and $v$ is the orthogonal projection of $\mathbf1_{21}$ onto that span, by its inner products with the edge sums. Its squared norm would be $21-(a-b)^2/21=20$, which would require $(a-b)^2=21$.

The inequalities checked in [deficit20-bipartite.cjs](experiments/deficit20-bipartite.cjs) eliminate $m\le18$. In detail, every coordinate has graph degree at most 13 by the squared-norm budget of its projection in the edge model whenever a unit coordinate realization with $e_i\cdot v=1$ is chosen. Such a realization for every $m\le20$ exists by the isometry in §5, whose proof is independent of the lower bound on $m$. Degree-square bounds and $\sum_p d_p(d_p-2)=120$ leave four cases at $m\le18$. One has an edge between two full-degree vertices, violating the upper bound for sums of endpoint degrees. The others are $K_{8,10}$, $K_{9,9}$, and $K_{9,9}$ missing one edge. Every two vertices on the same side in each of these graphs have a common neighbor. Hence the coordinates on each side differ by integers of magnitude at most 1, since all edge sums are 0 or 1 for a higher-deficiency point. Enumerating the counts of the two possible levels on both sides gives no allowed number of root neighbors for a deficiency-3 point in these three cases.

The surviving size pairs $(a,b)$ are $(7,12),(8,11),(9,10),(7,13),(8,12),(9,11),(10,10)$.

## 5. The rational reflection

Choose an isometry of the edge model into $W$. If $m<20$, adjoin $20-m$ coordinates. This isometry extends to an isometry from $\mathbb R^{20}$ onto $W$ taking $\mathbf1_{20}$ to $v$. Indeed, their projections onto the edge spans match because all inner products with edge vectors are 2, and both vectors have squared norm 20. Their orthogonal components therefore have the same length. Accordingly all 20 coordinate axes now have inner product 1 with $v$, and every point has coordinate sum and squared norm $d_p$.

First suppose $m=20$ and $a\ne b$. Integer edge sums yield $x_p=A_p+\tau_p s$ for an integral vector $A_p$. The coordinate sum shows $(a-b)\tau_p$ is integral. If $k$ is the reduced denominator of $\tau_p$, its squared norm gives $k^2\mid 20c^2+2k c (A_p\cdot s)$ for a numerator $c$ coprime to $k$. Thus $k$ divides both 20 and $a-b$. For the surviving unequal sizes this gives $k\in\{1,2,4\}$, and $k=4$ is excluded modulo 8 in the same divisibility, because $c$ would be odd. These coordinates are again integral or half-integral, so §2 and §1 finish.

It remains to treat $m=20$ balanced and $m=19$. In the balanced case take $t=s$. At $m=19$, take $t=(s,-(a-b))$, with last coordinate indexed by the newly adjoined dimension. The coordinate sum forces each point to have the form $x_p=A_p+\tau_p t$ also in this case, with all entries of $A_p$ integral. In both cases $t$ has all odd entries, is perpendicular to every root and to $\mathbf1_{20}$, and $M=t\cdot t$ is 20, 28 or 44.

Set $T_p=t\cdot A_p$ and $\epsilon_p=t\cdot x_p$. For every pair of points, the Gram entry is integral. Expanding gives
\[
\epsilon_p\epsilon_q-T_pT_q
 = M(x_p\cdot x_q-A_p\cdot A_q)\in M\mathbb Z.
\]
In particular $\epsilon_p^2$ is a nonnegative integer. Because all products are integral, there is a common squarefree positive integer $D$ with $\epsilon_p=z_p\sqrt D$, $z_p\in\mathbb Z$. To see this, use a nonzero $\epsilon_{p_0}$ and write its absolute value as $k\sqrt D$. Every other $\epsilon_p/\sqrt D$ is rational by the product with $\epsilon_{p_0}$, and squarefreeness makes it integral since $\epsilon_p^2$ is integral. A nonzero $\epsilon_{p_0}$ exists by the frame identity. Also
\[
D\sum_p z_p^2=12M,\qquad \sum_{p\in L}z_p=0,\qquad \sum_p z_p=0,
\]
since $t\perp\mathbf1_{20}$.

Here is a common bound for these integer kernel vectors. If such a vector has maximum absolute entry $h>0$, then the sum of the absolute negative entries equals the sum of the positive ones and is at least $5h$. Indeed, every one of at least five old blocks through a maximum-absolute-value point needs opposing mass at least $h$, and the blocks meet only at that point. This gives squared norm at least $10h$. If the squared norm is at most 16, all nonzero entries must consequently be $\pm1$. At norm 16 each support point then has at most eight old lines, hence deficiency at least 5. There can be at most eight points with such deficiency, by the excess budget 120, so norm 16 is impossible. Likewise, a norm at most 10 forces exactly ten $\pm1$ entries, all of deficiency at least 8; the excess budget allows at most two.

For $M=28$ or 44, some $d_p$ is odd. Otherwise every higher deficiency is at least 4, and its contribution $d_p(d_p-2)$ is at least $2d_p$. This would leave deficiency mass at least 200 on the roots and hence at least 100 edges, beyond the bipartite maximum on 19 vertices. Since all $t_i$ are odd and $\sum A_{p,i}=d_p$, this odd $d_p$ gives odd $T_p$. The congruence $\epsilon_p^2\equiv T_p^2\pmod 4$ forces $D\equiv1\pmod4$. The squarefree divisors of $12M$ of this form are $1,21$ for 28 and $1,33$ for 44. The alternatives to 1 give squared norm 16 for $z$, already excluded.

For $M=20$, the squarefree divisors are $1,2,3,5,6,10,15,30$. If $D=2$ or 3, the congruence modulo 5 forces all $z_p$ divisible by 5, incompatible with $D\sum z_p^2=240$. If $D=6,10,30$, the congruence modulo 4 forces every $z_p$ even. The vector $z/2$ has squared norm at most 10, again impossible. $D=15$ gives norm 16 and is excluded. If $D=5$, choose the integer representatives so $|T_p|\le10$, by replacing $A_p$ with $A_p+kt$ and adjusting $\tau_p$. Then $5\mid T_p$ and $T_p\equiv z_p\pmod2$. The vector $t$ has ten entries of each sign in both cases with $M=20$, and
\[
\|A_p\|^2\ge\max(d_p,|T_p|),\qquad
5z_p^2=T_p^2+20(d_p-\|A_p\|^2).
\]
The first inequality follows by taking the absolute values of the two side sums of $A_p$. If $T_p=0$ then $z_p=0$. If $|T_p|=5$, a nonzero $z_p$ requires $d_p\ge5$ and $|z_p|=1$. If $|T_p|=10$, a nonzero $z_p$ is even and $d_p\le8$ implies $|z_p|\le2$ and $d_p\ge6$. Thus at most eight points contribute, each at most four, contradicting the required norm 48.

Therefore $D=1$ for all three values of $M$. Write $M=4\ell$ with $\ell$ prime. The congruences for each pair of points imply that $\epsilon_p\equiv T_p\pmod\ell$ for all $p$ after at most a single global sign change of $\epsilon$. If some $T_{p_0}$ is nonzero modulo $\ell$, choose the sign at that point and cancel in the congruences with $p_0$. Otherwise all $\epsilon_p$ are already zero modulo $\ell$. Realize that sign change, if needed, by the orthogonal reflection across $t^\perp$. It fixes all roots and $\mathbf1_{20}$. The congruences of squares modulo 4 also give $\epsilon_p\equiv T_p\pmod2$. Thus the shift $(\epsilon_p-T_p)/M$ in the reflected coordinates is integral or half-integral. Since every entry of $t$ is odd, each point again has all coordinates integral or all half-integral. Apply §2 and then §1. This completes the proof.

Lean 4.33.1 checks the finite residues, the common sign, the passage to integral or half-integral coordinates and the extraction of a new block from an integral column. [Reflection lemmas](lean/Deficit20Reflection.lean) · [Coordinate and extension lemmas](lean/Deficit20Coordinates.lean)

## Replaying the finite checks

From the repository's experiments directory, run:

    node deficit20-profiles.cjs deficit-profiles
    node deficit-cut-dual.cjs deficit-profiles-20.json deficit20-cut-dual.json
    node deficit20-bipartite.cjs deficit-profiles-20.json
    node deficit20-reflection.cjs

The first command covers the 44-profile control and all 108 profiles at deficit 20. The second checks the 190 additional cut sizes. The third verifies the exclusions at small bipartite coordinate counts and the list of remaining sizes used in §5.

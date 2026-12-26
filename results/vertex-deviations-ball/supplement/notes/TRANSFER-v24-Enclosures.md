# TRANSFER T24 · Relative enclosures for all vertex counts and small-volume tails

26 December 2026. Take N iid volume-uniform sites in the solid three-ball, or in a compact convex body K in three dimensions. In the latter case assume
\[
          \beta B\subseteq K\subseteq R_0B,\qquad
                      0<\beta\le1\le R_0
\]
for fixed rational bounds, B the unit ball at zero. Use exact membership of rational points and rational intervals of requested absolute precision for \(v=|K|\), each with polynomial bit cost in the input length and the bit precision or query length. Include the description length of K in the parameter L below. For the ball, membership uses squares and \(\pi/4=\arctan(1/2)+\arctan(1/3)\) gives the volume oracle by the alternating power series with its remainder. The bounds are deterministic.

## 1. Statement

Let \(V_N\) and \(U_N\) be the number of vertices and hull volume fraction. Given \(4\le k\le N\), a rational \(0<u\le1\) of bit length at most L, and integer \(b\ge1\), one can compute a positive rational interval \([l,h]\) with \(h/l\le1+2^{-b}\) for
\[
                              \Pr(V_N=k,\ U_N\le u)                    \tag{1}
\]
in
\[
             \exp\big(O(\sqrt k\,(\log(2N)+b))\big)
                                       \operatorname{poly}(L+1)       \tag{2}
\]
bit operations. This includes \(u=1\). The same holds for \(V_N\le k\) in (1). For \(V_N\ge k\) replace k in the square root in (2) by
\[
                \min\{N,\ \max(k,\lceil2^{18}\sqrt N\rceil)+b+10\}.   \tag{3}
\]
All three intervals include the absolute normalization of the event. In particular for the three-ball at \(N=2k\), and uniformly on compact ratio bands for \(N/k\ge1\), the choice \(b=\lceil(\log_2(2k))^2\rceil\) gives relative equivalents with bit cost \(\exp(O(\sqrt k\log^2(2k)))\) for \(u=1\). The conditional volume moment from adding \(N-k\) interior sites can be evaluated by dividing (1) at \(u=1\) by \(\binom Nk\) and the all-vertex probability at k, with two guard bits for each evaluation. There is no unknown asymptotic coefficient in the procedure.

This uses the finite T21 (5)–(8), T22 (1),(3) and §2, the general-position margin and common-grid volume histogram of T23, and T12 §1 for the tail. We adapt the representative construction from T4 §2 and the recursive envelope idea of LIFT T159 (T6)–(T9) for a tetrahedron with a fixed face. We do not apply a tetrahedral probability bound here. The present recursion changes the remaining volume power at each deletion. The convex body, volume ceiling and all counts are handled by the same two-variable array. The earlier T4 formula used the angular regularity of successful lists. This version works even when no such regularity is known.

## 2. First reduction and effective small thresholds

For a labelled list X let \(W(X)=|\operatorname{conv} X|\) be its absolute volume and \(\mathcal V\) require all sites to be distinct vertices. Use raw product volume
\[
       J_{j,m}=\int_{K^j}{\bf1}_{\mathcal V,\,W(X)\le T}W(X)^m\,dX,
       \qquad T=uv,\quad 4\le j,\quad 0\le m,\quad j+m\le N            \tag{4}
\]
at integers. The probability in (1) equals \(\binom Nk v^{-N}J_{k,N-k}\) by vertex labels. The integrals are positive. All constants in bounds may depend on the displayed inner and outer bounds.

The cost of very small u can be removed first. In the normalization of T21, for every anchored shape C its slice density obeys
\[
         |\rho_{C,K}(t)-\rho_{C,K}(0)|\le C_1\sqrt t,\qquad
                           \rho_{C,K}(0)\ge c_1>0 .                    \tag{5}
\]
Indeed use T21 (8) and the small box in T22 §2. These constants have effective dimension-only bounds by T22 §5 and T21 §3. For clarity, one can bound the translation symmetric difference there for a displacement of size \(\tau\) by summing \(2d\) lost layers of thickness \(\sqrt d\,\tau\) projected onto a fixed enclosing box, and also by twice the box volume. The minimum of the two bounds is at most their geometric mean. For \(t\) versus zero use \(\tau=C_0t/\Delta\), with \(C_0\) the outer radius bound for C. This gives a coefficient of \(\sqrt t\) bounded by a fixed-box integral of \(\Delta^{-3/2}\) in Q times bounded coordinate factors. The radial powers in T21 §3 for d=3 are \(1/2,-1/2\), with elementary integrals. In the lower box use the upper bound on \(\Delta\) for the reciprocal lower bound. No numerical affine normalization of K is required, since the event and the volume fractions are invariant.

Here are optional explicit bounds for (5). In the standardized simplex box \([-1,1]^3\) the simplex has volume \(1/6\) and contains the ball of radius \(1/8\) at its centroid. By the integration bounds in T22 §5 the covariance eigenvalues lie in \([2^{-19},2^4]\) and the centroid distance to supporting planes is at least \(2^{-13}\). Consequently the normalized C and K lie between \(2^{-32}B\) and \(2^{32}B\) by the linear normalization in T21 (5). At zero in T21 (7) take the entries of Q within \(2^{-78}\) of the entries of \(2^{-72}[e_1,e_2]\), and the two y and three translation entries each within \(2^{-78}\) of zero. These matrices and translations fit, with \(\Delta\le1\), giving \(c_1=2^{-900}\) from this box alone. In the upper calculation \(\|A\|\le2^{64}\), \(|b|\le2^{32}\). The translation symmetric difference is bounded by the geometric mean of \(2(2^{33})^3\) and \(6\sqrt3(2^{33})^2\,2^{32}t/\Delta\). The integral elsewhere of \(\Delta^{-3/2}\) is at most \(2^{340}\), using the two radial integrals up to \(2^{64}\), three interval lengths \(2^{65}\) for the other entries in the column coordinates and y, sphere and circle areas and both signs. Thus \(C_1=2^{500}\) suffices. These rough bounds permit the fixed choice \(c_2=2^{-3000}\) below.

For \(0<u\le t_b\) the quantity in (1) divided by \(u^{N-3}\) is between \(1\pm C_1\sqrt{t_b}/c_1\) times a positive constant independent of u. This follows by integrating (5) against \(t^{N-4}\) in the exact formula (6)–(7) of T21. Choose a fixed rational \(0<c_2\le1\) with \(C_1\sqrt{c_2}/c_1\le2^{-8}\), and \(t_b=c_2 2^{-2b}\). For u below \(t_b\), evaluate at \(t_b\), multiply by \((u/t_b)^{N-3}\), and use the ratio of the two error factors from (5) in both directions. The same works for sums over counts, since the exponent \(N-3\) is common. Thus it suffices to work on \(u\ge t_b\) at the expense of a relative interval ratio \(1+O(2^{-b-8})\). Large bit lengths for very small u enter only the rational arithmetic and comparisons.

Under the normalized integrand of (4), the second estimate of T22 (3) gives \(E W\ge c u\) for every \(j\ge4,\ m\ge0\), by taking the threshold to be a sufficiently small fixed multiple of u. Combined with (1) there this yields
\[
     J_{j,m-1}\le(C/u)J_{j,m}\quad(m\ge1),\qquad
     J_{j-1,m}\le C N^A J_{j,m}/u\quad(j\ge5),                        \tag{6}
\]
where A is the exponent of T22 in dimension three. We also have \(J_{4,0}\ge c u\) by T22 (5) and monotonicity using fixed \(H_4^*>0\).

## 3. Finite sums and a recursive upper bound

Take mesh \(h=2^{-q}\) with q sufficiently large for the fixed box bounds. Here h is a grid length, separate from the interval endpoint in §1. Use half-open cubes centered on \(h\mathbb Z^3\) with a fixed convention and all centers in \([-(R_0+1),R_0+1]^3\). Assign each cube one rational representative in its interior, distinct and in general position together over all cubes. For instance process centers in sorted order and add \(h^2(t,t^2,t^3)\) at the first positive multiple t of \(1/L_0\) up to one avoiding affine spans of one, two or three earlier representatives. With M cubes, \(L_0=100(M+1)^3\) suffices since a proper plane excludes at most three parameters. All coordinates have a common denominator at most \((1/h)^{O(1)}\) up to a fixed factor. This is the general-position step of T4. Every list in the cubes differs from its representatives by at most \(2h\) per point. Volumes differ by at most \(C_3 h\) by the coordinate-box layer estimate of T22 §3, and margins \(\Delta_i\) by at most \(4h\) by convex combinations. Choose \(C_3\) rational using that box estimate. Compute a rational \(T_h\in[T,T+h]\) by volume approximation. Choose a fixed rational \(c_4\ge4/\beta\) and \(c_4h<1/2\).

Use two kinds of passing j-subsets of representatives. Both must be in convex position with all Euclidean margins at least \(8h\). Write \(\widehat W\) for representative volume. The additional tests are
\[
 \begin{array}{c|c|c}
       &\text{cube centers belong to}&\text{volume test}\\ \hline
 + &(1+c_4h)K&\widehat W\le T_h+C_3 h\\
 - &(1-c_4h)K&\widehat W\le T_h-(C_3+1)h .
 \end{array}
\]
Set
\[
 \begin{split}
 R_{j,m}&=j!h^{3j}\sum_+(\widehat W+C_3 h)^m,\\
 L_{j,m}&=j!h^{3j}\sum_-(\widehat W-C_3 h)_+^m ,
 \end{split}                                                         \tag{7}
\]
with zero to the zeroth power one. Use T23 on each candidate set to obtain the exact volume histogram with the specified margin. Thus even the shifted powers require only rational arithmetic. Every list in a minus product belongs to \(K^j\) since \(c_4\beta\ge4\), is successful by the margin test, and has \(W\le T\). Distinct ordered products are disjoint up to null sets. Hence \(L_{j,m}\le J_{j,m}\).

For the upper bounds let \(D_{3,0}=(2R_0)^9,\ D_{3,m}=0\) for \(m>0\). For \(j\ge4\) compute
\[
     D_{j,m}= R_{j,m} + j C_5 h
                 \sum_{i=0}^m \binom mi (C_5 h)^i D_{j-1,m-i}.         \tag{8}
\]
Choose \(C_5\) rational to bound, in units of h, the volume added to a hull in K by \([-16h,16h]^3\), for example \(96(2R_0+32)^2\) by coordinate addition. This covers lower-dimensional hulls as well.

Every contributing X in (4) whose representative list passes the plus tests is accounted for in the upper sum. Every other contributing X has a margin at most \(16h\). Indeed the center and volume tests are automatic, and margins larger than \(16h\) imply distinct cubes and the required representative margins. Deleting a small-margin site gives a successful \((j-1)\)-list with hull P of volume \(W_-\le T\). The removed site is in
\[
                (P+[-16h,16h]^3)\setminus P,\qquad
                      W(X)\le W_-+C_5 h .
\]
Summing over the removed label and expanding \((W_-+C_5h)^m\) proves \(J_{j,m}\le D_{j,m}\) by induction. At \(j=4\), the retained hull is a triangle off null sets, so \(W_-=0\) and only the zeroth remaining power contributes, bounded by the initial box volume. We have rigorous upper and lower bounds before any assertion about mesh size.
## 4. Width and termination

Assume \(h\le c u/N^{A+1}\) with a sufficiently small c. The constants controlling this assumption need not be provided to the procedure. We claim uniformly throughout the array
\[
             L_{j,m}\ge(1-C N^{A+1}h/u)J_{j,m},
       \qquad D_{j,m}\le(1+C N^{A+1}h/u)J_{j,m}.                       \tag{9}
\]
For the lower bound contract all sites in (4) by \(\alpha=1-C_6 h/u\) about zero. Choose \(C_6\) large in terms of \(c_4,C_3,\beta,v\), using the lower bound on v. Then every contracted list with original margins above \(40h\) has passing minus representatives. Indeed the contraction leaves room for the center test by \(\beta B\subseteq K\), and \((1-\alpha^3)T\ge(2C_3+1)h\) suffices for the volume test. Take \(\alpha\ge1/2\) by choosing c small. The exceptional lists cost \(O(N^{A+1}h/u)\) in relative weight by T22 (3). On the retained contracted lists the weight in (7) is at least
\[
             (\alpha^3 W)^m-2m C_3h(\alpha^3 W)^{m-1}
\]
for \(m\ge1\), by the tangent inequality, and is one for \(m=0\). Integrate over the contracted lists, allowing the entire original integral in the error term, and use (6) and \(\alpha^{3(j+m)}=1-O(Nh/u)\). This proves the lower estimate.

For the other direction all actual lists X in a plus product are successful. Their sites lie in \((1+C_7h)K\) and \(W(X)\le T+(2C_3+1)h\). The representative upper weight is bounded by \((W(X)+2C_3h)^m\). Divide the sites by \(\lambda=1+C_8h/u\) to obtain lists in (4), taking \(C_8\) sufficiently large for both conditions. By disjointness and (6),
\[
 R_{j,m}\le \lambda^{3(j+m)}
           \sum_{i=0}^m\binom mi(2 C_3h)^i J_{j,m-i}
     \le e^{C Nh/u} J_{j,m}.
\]
Suppose \(D_{j-1,l}\le2J_{j-1,l}\) throughout the preceding row for \(j\ge5\). The second term of (8) divided by \(J_{j,m}\) is then at most
\[
                  C N^{A+1}(h/u)(1+C h/u)^m
\]
by (6). At \(j=4\) this same term divided by \(J_{4,m}\) is at most \(C(h/u)(C h/u)^m\) by \(J_{4,0}\ge c u\) and (6). Taking the initial c small closes the factor-two induction and proves (9). The induction uses only a coarse factor on the preceding row because its cost is multiplied by h.

Refine by halving h until \(L_{j,m}>0\) and \(D_{j,m}\le(1+2^{-b-5})L_{j,m}\) on the rows needed. This takes at most \(O(\log(2N)+b)\) steps by (9) and the threshold reduction. One can use the full array through j equal to the largest count under consideration and \(j+m\le N\), for the same cost bound. Use a rational enclosure of \(v^{-N}\) with relative interval ratio at most \(1+2^{-b-5}\), possible with \(O(b+\log(2N))\) guard precision since v is bounded above and below. Multiply by the binomial coefficient and combine the endpoints as in §2. The small-threshold adjustment has interval ratio at most
\(((1+2^{-b-8})/(1-2^{-b-8}))^2\).
Together these bounds leave room within \(1+2^{-b}\) also for the tail adjustment below. All stopping tests use actual rationals.

The candidate count and denominator in (7) are at most \(\exp(O(\log(2N)+b))\). T23 therefore yields (2) for the finite sums. The histogram lengths and all further arithmetic have the same or smaller cost. In detail the base coordinate denominator gives one common denominator for the determinant volumes of all tetrahedra, up to 6. Powers in (7) are at most N and the cube factor has exponent at most \(3N\). The fixed rational constants can also be cleared, and (8) adds at most polynomially many further denominator factors along its O(N) depth. For a fixed mesh a common denominator of polynomial bit length in \(N+b\) therefore suffices. The integer counts have bit lengths bounded by polynomial expressions in \(N+b\), using at most \(M^j\) ordered lists. Rational volume and threshold computations introduce polynomial cost in the input length. There is no iteration over a number of scales depending on \(1/u\) before the small-threshold reduction.

## 5. Upper tail truncation

For clarity we give a numerical truncation rule, with conservative constants. Put \(p_j=\Pr(V_N=j,\ U_N\le u)\). For \(j\ge 2^{18}\sqrt N,\ j\le N\),
\[
                             p_j\le\tfrac12 p_{j-1}.                  \tag{10}
\]
Use the proof of T12 §1 on a successful j-list. Normalize its hull H by a largest simplex sent to the centered regular tetrahedron of inradius one. Its circumradius is three and every barycentric coordinate has absolute value at most one by replacement, so \(B\subset H\subset12B\). On the sphere of radius 13 take a maximal chord-separated net of spacing \(s=256/\sqrt j\le1\). Caps of chord radius \(s/2\) have area \(\pi s^2/4\). Thus at most \(2704/s^2\) net points suffice, selecting at most \(10816/s^2<j/4\) vertices by T12 projection and Carathéodory. Their hull contains \((1-\delta)H\), \(\delta=s^2/4=2^{14}/j\), by the projection inequality in T12 (4). In particular \(\delta\le1/4\).

For unselected vertices the total volume lost in the separate deletions is at most \(4\cdot3\delta |H|\) by T12 multiplicity. For at least \(j/2\) choices the relative loss is at most \(48\delta/j\le 2^{20}/j^2\). The insertion shell of T12 (5) for any such retained hull \(H'\) is contained in the enlargement by \(\delta(1-\delta)^{-1}(H'-H')\) with \(H'\) removed. Normalizing \(H'\) by its own simplex gives \(H'-H'\subset24 H'\) in the new coordinates. Its shell therefore has volume at most
\[
                    ((1+32\delta)^3-1)|H'|\le (2^{30}/j)|H'|.
\]
All these comparisons are affine invariant. Deletion retains the volume ceiling. As in T12 §2 the shell mass contributes the extra factor of retained hull volume fraction to reach the weight with one additional interior label. The exchangeability loss is at most two and the volume-power loss at most \(\exp(2^{21} N/j^2)\). Including the binomial ratio gives
\[
                   p_j\le 2^{31}(N/j^2)\exp(2^{21} N/j^2)p_{j-1},
\]
which proves (10).

Sum (1) from k through (3). If truncated before N, the omitted part is no more than the last included term by (10), and this last term is at most \(2^{-b-10}\) times a term of the included sum. Multiply the upper endpoint by \(1+2^{-b-10}\). For the lower count tail sum through k directly. This proves all claims. The running time assertions are upper bounds for mathematical algorithms. The constants and finite arrays make no practical speed assertion.

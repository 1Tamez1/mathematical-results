# TRANSFER T4 · A finite local equivalent for proportional vertex counts in the solid three-ball

26 December 2026. All logs except explicitly subscripted ones are natural. Let \(V_N\) be the number of hull vertices of N iid volume-uniform points in the solid unit ball in dimension three. Put \(v=4\pi/3\), \(m=N-k\). The formula below uses two polynomial variables on the angular cells of a cube. Its local factors are nonnegative rationals. A linear feasibility test on neighbors certifies global exposure, and the volume is allocated in local tetrahedra. The error concerns the probability itself, including its normalization.

## 1. Statement

Use the integers and rational mesh
\[
 p=\lceil\log_2 k\rceil,\quad B=2^{\lceil\sqrt p\rceil},\quad
 L=\lceil\sqrt k\rceil,\quad S=B/L,\quad
 H=k^{-(4p+20)},\qquad \gamma=k^{-(3p+10)}.
\]
Use k at least four, and arbitrary defaults for the formula if \(S\ge 1/100\). Define the nonnegative rational \(A_{k,m}\) by §§2–3. With the actual integer k and m, put
\[
                         T_{k,m}=\binom{k+m}k\,k!\,H^{3k}v^{-k-m}A_{k,m}.
\]
For every fixed \(C>0\), uniformly for \(0\le m\le Ck\) as k tends to infinity,
\[
 \boxed{
 \begin{split}
 \Pr(V_{k+m}=k)&=T_{k,m}(1+O_C(e^{-(\log k)^2})),\\
 \Pr(V_{k+m}\ge k)&=\left(\sum_{j=k}^{k+m} T_{j,k+m-j}\right)
                                      (1+O_C(e^{-(\log k)^2})),\\
 E[U_k^m\mid V_k=k]&=\frac{A_{k,m}}{v^m A_{k,0}}
                                      (1+O_C(e^{-(\log k)^2})).
 \end{split}}                                                          \tag{1}
\]
Here \(U_k\) is the hull volume fraction for the k-point sample. Each displayed approximant can be evaluated deterministically to relative error \(O(e^{-(\log k)^2})\) in
\[
                             \exp(k^{1/2+o(1)})
                                                                         \tag{2}
\]
bit operations. This is an asymptotic complexity statement with implicit onset. In particular at \(N=2k\) one uses \(\binom{2k}k k!H^{3k}v^{-2k}A_{k,k}\). No all-vertex probability or undetermined limiting coefficient occurs in the input. The formula does not by itself identify a leading proportional term of the log conditional moment in elementary powers of k.

The premise is TRANSFER T3 (1)–(3) with the accompanying face and count bounds including its prescribed volume-power law. For context the unweighted CELL 607 §§1–3,6 uses local angular cells and a strip computation for a grand model of heights and Poisson marks. CELL 608 (1) then uses a saddle search to estimate the all-vertex probability. We retain the cube partition and strip computation idea. Our states store only representatives of possible vertices. We extract two integer parameters directly from finite polynomials. The converse, perturbation and relative comparison for a prescribed mass are proved below.

## 2. Alphabet and tests

Tile space by half-open cubes of side H centered on \(H\mathbb Z^3\), with any fixed half-open convention. Retain the cubes whose centers c satisfy \(3/5\le |c|\le 1+2H\). Give each retained cube a single rational representative y within \(2H^2\) of c. Use the following deterministic rule so that representatives together with the origin have every subset of at most four points affinely independent. Start with the origin, process centers in lexicographic order, and use
\[
                 y=c+H^2(t,t^2,t^3),\quad t=j/M,\quad
                    M=k^{40p+220},\quad j=1,\ldots,M
\]
at the first j avoiding the affine spans of every subset of one, two or three previously inserted points. Each proper span is contained in a plane, meeting the curve in at most three points by the cubic polynomial test. There are \(O(H^{-3})\) centers and \(O(H^{-9})\) spans per step, so the rule succeeds for all sufficiently large k. Representatives lie in their assigned cubes, with radius at least \(1/2\) and at most \(1+3H\). All statements below use sufficiently large k.

Partition each face of \([-1,1]^3\) into an \(L\times L\) array of squares. Project radially to the unit sphere. Assign shared boundaries to the first cell in a fixed ordering, for instance the coordinate face ordering followed by row and column. Write \(q_i\) for the radial image of the center of the square of cell i. Give each representative the cell of its direction. A state at i is a subset of at most \(B^2\) representatives in that cell, possibly empty. In the following tests use the chosen representatives, denoted by \(y_j\) with unit directions \(u_j\), \(g_j=1/|y_j|\). Indices j of representatives use the original lexicographic order.

Require all of the following.

1. For each i, some chosen direction is within chord \(S/2000\) of \(q_i\).
2. At each chosen j form the closed set of covectors
\[
 \mathcal S_j=\{P:P\cdot y_j=1,\quad P\cdot y_l\le1
                  \text{ for all } l\ne j,\ |u_j-u_l|\le2S\}.
\]
Require it to be bounded, and require existence of a P with the same equality and all those inequalities strengthened to \(P\cdot y_l\le1-\gamma\).
3. For each pair \(j\ne l\) with \(|u_j-u_l|\le2S\), require for **every** \(P\in\mathcal S_j,\ Q\in\mathcal S_l\)
\[
                     |(P-u_j)-(Q-u_l)|\le 10^{-7} S.                  \tag{3}
\]

All tests have bounded range in units of S, including the test on whole sets of covectors. Rejection means zero weight.

## 3. Local volumes and the finite polynomial

For each chosen j and unordered pair of chosen representatives with both indices above j and both directions within \(2S\) of \(u_j\), compute the unique covector P taking value one on these three points. It exists by the choice of representatives and the origin. If \(P\in\mathcal S_j\), assign
\[
                           |\det(y_j,y_l,y_h)|/6
\]
to the cell of j, using l,h for the other two indices. Sum all allocations in cell i to give \(W_i\), and let \(a_i\) be the number of chosen representatives there. With indeterminates X and Z, define
\[
       A_{k,m}=m!\,[X^k Z^m]\sum_{\text{passing states}}
                \prod_i \left( X^{a_i}\sum_{d=0}^{m}\frac{(Z W_i)^d}{d!}\right).
                                                                         \tag{4}
\]
All tests and allocations in (4) are made on finite neighborhoods. A representative and its cell membership are fixed before the choice of states.

## 4. Every accepted list has the claimed hull

The entire sphere is within chord \(S/1000\) of chosen directions, by test 1 and the \(O(1/L)\) diameter of each cell. The latter follows since normalization on the boundary of the cube is Lipschitz with constant at most two. The hull of representatives therefore contains a ball of radius \(1/3\) centered at zero, by its supporting values. We show that each \(P\in\mathcal S_j\) also satisfies
\[
        g_l-P\cdot u_l\ge 0.4 |u_j-u_l|^2
                         \qquad(|u_j-u_l|>2S).                        \tag{5}
\]
For nearby consecutive sites a,b at distance d choose any corresponding supports and write \(v_i=P_i-u_i\). Then
\[
                   g_b-g_a\ge v_a\cdot(u_b-u_a)-d^2/2,
\]
by local feasibility. For a distant pair j,l of chord D, divide the shorter great-circle path into \(J=\lceil 50\,\mathrm{length}/S\rceil\le101D/S\) parts. Choose a site within \(S/1000\) of each internal division point, using j and l at the ends. Each step has length at most \(0.022S\), and the sum of step lengths is at most \(3D\). Use one support for each involved site, with \(P_j=P\). By (3), each \(v_i\) on this chain differs from \(v_j\) by at most \(101\cdot10^{-7}D\). Sum the preceding inequality, obtaining
\[
       g_l-g_j\ge v_j\cdot(u_l-u_j)
               -3D(0.011 S+101\cdot10^{-7}D).
\]
Since \(u_j\cdot(u_l-u_j)=-D^2/2\), this proves (5).

Thus each local support is global, and each strict witness in test 2 has gap at least \(\gamma\) on all other representatives for large k, using \(|y_l|\ge1/2\) in (5). Every site is a vertex. The global witness norms are at most three by the inscribed ball. Each facet is triangular, and a supporting covector normalized to one at its vertices exists since the origin is interior. By (5) all its pairs have direction distances at most \(2S\). Conversely every triple assigned in §3 is an actual facet by (5) and general position. Each is counted once. Coning to the origin shows that \(\sum_i W_i\) is exactly the ordinary hull volume. The multinomial expansion in (4) consequently gives the sum of its m-th power over accepted unordered choices of k cubes.
## 5. Stable inclusion of typical weighted lists

Let
\[
  I_{k,m}=\int_{(\mathbb B)^k}{\bf1}_{C_k}\,
                 |\operatorname{conv}(X_1,\ldots,X_k)|^m\prod_j dX_j,
\]
where \(\mathbb B\) is the solid unit ball, \(C_k\) is convex position, the differentials are ordinary volume and vertical bars denote ordinary volume of a body. Normalize this integrand to probability on lists. It is the prescribed law of T3 with volume-power weight. Except for probability \(O_C(e^{-(\log k)^2})\), the hull contains \((1-o(1))\mathbb B\), the estimates of T3 hold with accuracy \(\delta=1/\log k\) at mesh \(s_0=(\log k)^{C_0}/\sqrt k=o(S)\), and the minimum pair direction distance is at least \(k^{-(p+3)}\). Indeed take failure power 4 and apply (3) of T3, using \(k^3 k^{-2(p+3)}=O(e^{-(\log k)^2})\). Every ray is within \(s_0\) of some vertex direction by the face bound. Call these lists good.

Set \(\tau=k^{-(p+2)}\). On each ray of direction u replace the radius r by
\[
                   r'=\frac{r}{1-\tau+\tau r}.
\]
This stays in the ball, increases the radius weakly and is injective with three-dimensional Jacobian \((1-\tau)/(1-\tau+\tau r)^4\ge1-\tau\). It preserves all directions and takes the reciprocal radii to \(g'_j=(1-\tau)g_j+\tau\), using temporarily \(g_j,u_j\) for the original list. The transformed hull contains the old one since its supporting values are at least the old ones, which are positive. Take any old support with \(P_j\cdot u_j=g_j\) at each site. Then \(P'_j=(1-\tau)P_j+\tau u_j\) has equality at the transformed point and
\[
            g'_l-P'_j\cdot u_l\ge \tau |u_l-u_j|^2/2\quad(l\ne j).
\]
The right hand side is at least \(k^{-(3p+8)}/2\) by the separation. This step gives a gap even for a list whose original exposure margins were arbitrarily small.

Round each transformed point to the representative of its cube, writing \(\widehat y_j,\widehat u_j,\widehat g_j\). The cube was retained by the shell, and distinct sites have distinct cubes by separation. The changes from the transformed points in positions, directions and reciprocal radii are \(O(H)\) since all radii are above \(1/2\). The old supports have norm at most two. Normalize \(P'_j\) by its value on \(\widehat y_j\), changing it by \(O(H)\), to obtain \(P''_j\). This still gives margin at least \(\gamma\) on all other representatives since \(H=o(\gamma)\). Thus the strict part of test 2 holds. The perturbed directions are a \(2s_0\)-net, giving test 1. Each cell has less than \(B^2\) representatives since its original directions lie in a disk of radius \(s_0\) for large k, with at most \(C_1 k s_0^2\) sites by T3.

To check the whole local sets in tests 2 and 3, fix any \(P\in\mathcal S_j\) on this rounded list. If unequal, \(P-P''_j\) has unit direction w tangent at \(\widehat u_j\). Take a rounded direction within \(2s_0\) of
\(\cos(10s_0)\widehat u_j+\sin(10s_0)w\).
It has index l different from j, chord at most \(12s_0\) from \(\widehat u_j\), and \(w\cdot\widehat u_l\ge7s_0\). Local feasibility and T3 (1) at the original sites give
\[
 7s_0 |P-P''_j|\le \widehat g_l-P''_j\cdot\widehat u_l
       \le C_2(s_0^2+H).
\]
Indeed the corresponding old gap is \(O(s_0^2)\), and the transformed gap is its convex combination with the half squared chord, followed by \(O(H)\) perturbation. Thus the local set is bounded and every member is within \(O(s_0)\) of \(P''_j\). For any pair in test 3,
\[
 |(P''_j-\widehat u_j)-(P''_l-\widehat u_l)|
 \le (1-\tau)\delta(2S+O(H)+s_0)+O(H)=o(S)
\]
by T3 (1). This proves test 3 for all choices. The transformed good lists are therefore covered by the accepted cubes.

## 6. Relative comparison

In any ordered product of k different accepted cubes, every list has all k sites exposed. Indeed the witnesses of norm at most three at the representatives have gap \(\gamma\), while changing each argument anywhere in its cube costs \(O(H)\). The new hull contains a ball of radius \(1/4\). Its volume is the representative volume times \(1+O(H)\), because the support functions differ by \(O(H)\) and are bounded below by \(1/4\), yielding two homothetic inclusions. This comparison also holds for the transformed good lists in §5. Cubes in an accepted product lie inside \((1+4H)\mathbb B\), allowing small protrusions past the original ball.

By (4) and §4 the sum of the representative volumes to the m-th power times the ordered cube volumes is \(k!H^{3k} A_{k,m}\). Integrating first on the image of the good lists of §5, and then bounding the full ordered products by the integral over the enlarged ball, gives
\[
 \begin{split}
 e^{-O(mH)}(1-\tau)^k (1-O_C(e^{-(\log k)^2})) I_{k,m}
    &\le k!H^{3k} A_{k,m}\\
    &\le e^{O(mH)} (1+4H)^{3(k+m)} I_{k,m}.
 \end{split}
\]
The lower bound uses the product Jacobian and the increase of hull volume. The upper bound uses homogeneity in all k sites and the m-th volume power. The ordered products are disjoint up to null sets. Since \(k\tau+(k+m)H=O_C(e^{-(\log k)^2})\), this proves the required relative comparison without any estimate dividing an absolute quadrature error by a rare probability.

Choosing k labels to be the vertices gives \(\Pr(V_{k+m}=k)=\binom{k+m}k v^{-k-m}I_{k,m}\). The conditional volume moment is \(I_{k,m}/(v^m I_{k,0})\). These identities and summation of the nonnegative estimates at counts \(j\ge k\), using \(0\le k+m-j\le Cj\), prove (1).

## 7. Evaluation cost

There are \(O(H^{-3})=\exp(O(\log^2 k))\) cube labels. Even direct construction of the representatives, testing all previous triples at each trial, fits this last cost bound with a changed constant. Coordinates have a common denominator of bit length \(O(\log^2 k)\) by the displayed curve rule. Each cell has at most \(\exp(O(B^2\log^2 k))\) possible states.

All single-cell factors, including assigned tests, use cells lying within \(O(S)\) in unit chord of that cell, since a test on two sets needs two neighbor steps and the cell diameters are \(O(1/L)\). There are \(O(B^2)\) such cells. In detail the inverse projection \(x\mapsto x/\|x\|_\infty\) on unit directions is Lipschitz with constant at most five, using \(\|x\|_\infty\ge1/\sqrt3\). On each face only \(O(B)\) rows and columns are within this range. Thus each local choice examines \(O(B^4)\) representatives. Tests of \(\mathcal S_j\) are rational half-plane calculations in the plane \(P\cdot y_j=1\). Feasibility and boundedness can be checked by elimination in fixed dimension, for the latter testing also for nonzero recession directions normalized to have one coordinate equal to \(1\) or \(-1\). In bounded nonempty sets the maximum in (3) need only be tested on vertex pairs by convexity. Vertices are obtained by solving linear systems, since strict feasibility gives relative interior. Direction and norm comparisons reduce to signs of expressions in a bounded number of square roots of rationals per comparison. For example reduce one square root at a time by writing a polynomial expression as \(a+b\sqrt c\), \(c>0\), determining the signs of a and b and comparing \(a^2\) to \(b^2 c\) for opposite signs. Reciprocals of individual roots can first be rationalized. The cost is polynomial in the bit size since the number of roots is bounded. All local calculations including determinants and polynomial factors thus have polynomial bit cost.

Fix all states in strips of width \(C_3 B\) cells on the boundaries of the six faces by outer enumeration, rounding width up and taking \(C_3\) sufficiently large. No factor involves free cells on different faces by the inverse projection bound. On a given face the free rows of a factor span at most \(C_3 B\) rows. Sweep each face in row order, multiplying a factor when its last free row enters and summing out a row as soon as no remaining factor uses it. Factors with only fixed inputs are taken once. This uses \(O(LB)\) cells at once including the outer enumeration and row transitions. Keep coefficients only through degree k in X and m in Z, which is exact since all degrees are nonnegative. The number of local operations, up to polynomial factors, is at most \(\exp(O(L B^3\log^2 k))\).

All \(W_i\) have a common denominator \(D_0\) of bit length \(O(\log^2 k)\), by the determinant formula. For each cell clear denominators by \(D_0^m m!\), restoring their product at the end. Local integer coefficients have polynomial bit length as \(m\le Ck\). The logarithms of the number of assignments and the number of monomial choices are polynomial, and at most \(6L^2\) factors are multiplied in a term. All intermediate sums consequently have polynomial bit length. This proves (2) for the rational part, and the same bound permits all counts in the tail. The common factor involving \(v\) can be kept symbolically or obtained to relative precision \(e^{-3(\log k)^2}\) in polynomial bit cost, for instance by the geometric series for the arctangents in \(\pi/4=\arctan(1/2)+\arctan(1/3)\). Raising to \(O_C(k)\) powers stays within the stated relative error. No practical running time at moderate counts is implied.

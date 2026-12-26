# TRANSFER T28 · A volume ceiling and the law of the whole sample

26 December 2026. Take N iid volume-uniform sites in the solid three-ball \(B\), labelled list X, vertex count V and hull volume fraction U. Use
\[
  \ell=-\log u,\quad 0<u<1,\quad x_t=t^{2/3}\ell,\quad
  D=12\pi c_3,\quad d_*=D/e,\quad r=\sqrt{d_*N},\quad c=27h_*^3/2 ,
\]
with the labelled constants of CELL P688. Write
\[
 C_j(u)=\Pr(V=j,\ U\le u),\qquad C(u)=\Pr(U\le u).
\]
Primes denote u derivatives at fixed N. The law at a fixed volume value always uses the continuous density version specified in §2.

## 1. Statements

For a count event \(\mathcal A\), let \(C_{\mathcal A}(u)=\Pr(\mathcal A,\ U\le u)\). Suppose \(C_{\mathcal A}'(u)>0\). Make the following independent draws.
* Take the entire labelled sample at \(U=u\) subject to \(\mathcal A\).
* Take a mean-one exponential E.

Multiply every position of the sampled list by \(e^{-E/(3N)}\). Its total variation distance from the actual list given \(\mathcal A,\ U\le u\) equals
\[
             \boxed{\quad 1-\frac{u C_{\mathcal A}'(u)}
                                        {N C_{\mathcal A}(u)} .\quad}  \tag{1}
\]
Total variation is the supremum over events. One can keep \(E\) in the comparison by using \(N\log(u/U)\) on the actual side. Even a measurable family of affine maps of B into B, indexed by E with absolute determinants \(e^{-E/N}\), may replace the indicated multiplication. Formula (1) is exact also in dimension \(d\ge2,\ N\ge d+1\) for any compact convex body with interior, using such maps into the body and exponent \(1/(dN)\) for scaling about an interior point.

In the solid three-ball, for arbitrary fixed \(c_0,\delta>0\), uniformly as \(j\to\infty\),
\[
 \boxed{
 \begin{split}
 &x_j\ge c_0,\quad N\ge j^{5/3+\delta}
     &&\Longrightarrow\quad
      0\le 1-\frac{u C_j'(u)}{N C_j(u)}\le O(j^{-\gamma}),\\
 &x_r\ge c_0
     &&\Longrightarrow\quad
      0\le 1-\frac{u C'(u)}{N C(u)}\le O(r^{-\gamma})
                                    \qquad(N\to\infty),
 \end{split}}                                                         \tag{2}
\]
for some \(\gamma>0\). In the second line the same conclusion holds under any nonempty restriction on the count in \(b_0 r\le V\le b_1 r\) for fixed \(0<b_0<b_1\). Thus the exponential approximation includes the complete list after rescaling, with the density conditional sample as the independent reference before contraction. There is no lower cutoff on u.

In the corresponding two ranges of (2), for every fixed \(J>0\),
\[
 \boxed{
 \begin{split}
 \log C_j(u)
   &=(N-3)\log u-\log N+\log\binom Nj
              +j\log(D/j)-\frac{c}{j\ell^2}
                      +O_J\big(j^{1/3}(\log j)^{-J}\big),\\
 \log C(u)
   &=(N-3)\log u-\log N+2r-\frac{c}{r\ell^2}
                      +O_J\big(r^{1/3}(\log r)^{-J}\big).
 \end{split}}                                                         \tag{3}
\]
The same formulas apply to \(u C_j'(u)/N,\ u C'(u)/N\). These are logarithmic estimates. The term \(-3\log u\) in the first factor matters for arbitrarily small u.

For an application take \(x_r\ge c_0\) and a positive sequence with
\(r^{2/3}(\log r)^{-L}\le b=o(r)\) for some fixed \(L>0\).
Under either \(U\le u\) or conditioning by density at u, \((V-r)/b\) has a large deviation principle of speed \(b^2/r\) with rate \(y^2\) on the real line. The proof does not give a normal limit at all fixed volume ceilings. For \(x_r\) between a positive constant and fixed logarithmic powers the sharper T26 result applies.

Use the counting and radius observation of T1 §2, T21 (1),(6)–(8), T20R (1), T18 (1),(6), P688 (2), and T27 (1) at \(p=2\). The placement argument in T21 identifies an exact density at each count. Its absolute error alone can exceed the placement density at a ceiling approaching one. T27 allows a deformation directly on the successful lists in that range.

## 2. Exact contraction

Use the T21 normalized coordinates in dimension d, also conjugating the affine maps by any change of coordinates. In (6)–(7) there put \(t=|\det A|=U\). Retain the uniform choice of the j vertex labels and of the anchor indices, the ordered vertex positions specified by the shape data, and the remaining labels as independent uniform sites of the hull. At every \(t\in(0,1)\) this gives a finite measure \(\mu_t\) on lists with \(\mathcal A\), of mass \(C_{\mathcal A}'(t)\), by using \(dt\) as the volume variable. These measures disintegrate the event and are weakly continuous. Indeed for any bounded continuous test use fixed shape data, draw the additional sites in the normalized hull before the placement, and use continuity of the affine image. For each fixed t the boundary of the fitting test is null in b, since the finite set of vertices must fit and the boundary of the body has Lebesgue measure zero. Boundedness of fitting pairs and integrability of \(1/\Delta\) in T21 (8) justify dominated convergence. The same proof gives weak continuity upon restriction to all sites in any fixed nonsingular affine subcopy of the body.

For any fixed affine map L into the body with absolute determinant z in \((0,1]\), change variables by applying L to every site. Counts are unchanged and volume fractions multiply by z. In normalized volume coordinates this gives the identity of measures
\[
      {\bf1}_{X\in(LK)^N}\,\mu_{zt}(dX)
                         =z^{N-1}(L^{\times N})_\#\mu_t(dX),           \tag{4}
\]
where K is the sampling body. The factor \(z^N\) is the list Jacobian and the density divides by z. Weak continuity makes (4) valid at every t in the interval, for each such L. The kernel from the explicit disintegration is measurable, so we may apply the identity pointwise at \(t=u,\ z=e^{-E/N}\) and the chosen map \(L_E\).

The random variable z has density \(N z^{N-1}\) on \((0,1)\). Integrating (4) and changing to \(v=zu\), the actual law given \(\mathcal A,\ U\le u\), restricted to the event
\[
                 X\in (L_{N\log(u/U)}K)^N ,
\]
equals the contracted reference law times \(u C_{\mathcal A}'(u)/(N C_{\mathcal A}(u))\). The complement is disjoint from the reference law and E is recovered from the output. This proves (1). For a homothety in B the event is exactly \(\max_i |X_i|^3\le U/u\), as also seen from the common maximum in T1. In particular a frozen list at exact volume u without contraction would have total variation distance one.
## 3. Monotonicity and the log scale

For the solid three-ball put
\[
      A_j(v)=H_j^* E_{\nu_j^*}\rho_{C,B}(v),\qquad
                  C_j'(v)=\binom Nj v^{N-4}A_j(v),                    \tag{5}
\]
by T21 (6)–(8). The function \(A_j\) is nonincreasing. Indeed fix the two first columns, the parallel part of the last column, the sign and the parallel part of b in T21 (7). For the ith vertex of C, feasibility requires its fixed parallel image to be in the unit disk, and then
\[
                       |b_\perp+v\alpha_i|\le d_i
\]
for a scalar \(\alpha_i\) and fixed \(d_i\ge0\). The intersection length of these intervals is
\((\min_{i,k}(d_i+d_k-v|\alpha_i-\alpha_k|))_+\).
Integrating proves monotonicity.

For every fixed \(J>0\), uniformly at \(x_j\ge c_0\),
\[
 \log A_j(u)=j\log(D/j)-\frac{c}{j\ell^2}
                      +O_J\big(j^{1/3}(\log j)^{-J}\big).               \tag{6}
\]
First take \(c_0\le x_j\le(\log j)^L\) with L arbitrarily large but fixed. Set \(a=(3h_*/x_j)^3-1,\ R=j^{1/3}\). By (5) at \(N=j\) and the definition of the power-tilted density of \(W=-j\log U_j\) in T18 (6),
\[
  A_j(u)=j P_j L_j(ja) e^{(j(1+a)-3)\ell} f_{j,a}(j\ell).
\]
Here \(j\ell=R g'(a)\), with \(g(a)=(9h_*/2)((1+a)^{2/3}-1)\). The density in T18 (6) is bounded above and below by \(R^{-1/2}\) times fixed logarithmic powers allowing their reciprocals, since the argument is exactly centered. All parameter bounds fit by enlarging the inverse logarithmic range in T18. Its (1) and P688 (2) give (6), in this range even with error \(O_\epsilon(j^\epsilon)\) for any fixed \(\epsilon>0\), by the identity
\[
       -(9h_*/2)R(1+a)^{2/3}+(1+a)j\ell=-c/(j\ell^2).
\]
For \(x_j>(\log j)^L\), the lower bound follows from monotonicity at the last threshold. The upper bound follows from \(A_j\le C H_j^*\) by T21 (8) and T20R (1). Both the desired correction and the one at the last threshold cost at most \(c R(\log j)^{-2L}\). Take \(2L>J\). In particular \(A_j(u)/H_j^*\ge\exp(-C R)\) throughout the range. This gives positivity and the first line of (3) for the scaled density for every \(N\ge j\).

## 4. A variation at the volume ceiling

It remains to show that the ceiling and density agree in the precision of (2). For any j use the exact labelled integral of T1 §2 over successful j-site lists with physical hull H of volume fraction \(v_H\le u\), weighting by \(v_H^{N-j}\) and multiplying by \(\binom Nj\). For \(1-u=d\ge j^{-\beta}\) with \(\beta>0\) sufficiently small this follows from T21 (1), including its relative bracket since \(\rho_B(u)\ge c d^{11}\) there. The common density and ceiling bracket values give the ratio up to \(O(j^{-\eta+11\beta}+1/N)\) for the \(\eta>0\) of T21. Choose \(\beta<\eta/22\).

Suppose now \(d<j^{-\beta}\), \(x_j\ge c_0\), hence \(d\ge c_1j^{-2/3}\) for large j. We may assume \(N\ge j^{5/3+\delta}\). Under \(V=j,\ U\le u\), except with probability smaller than any negative power of j, both
\[
        1-2d\le U\le1-d,\qquad
        \sum_{F\in\mathscr F(H)} |F|_2 d(F)^2\le C j^{-1}(\log j)^{C_2} \tag{7}
\]
hold. Indeed by monotonicity a lower bound for \(C_j(u)\) is
\(\binom Nj A_j(u) u^{N-3}/(N-3)\). For \(U<1-2d\), use \(C H_j^*\) instead of \(A_j\) in the upper bound. The ratio is at most \(C\exp(C R-(N-3)d)\) by (6). For failure of the area bound apply T27 (1), say with exceptional probability \(\exp(-R\log^2 j)\) in the intrinsic data law. All fitting maps for each such shape have uniformly bounded norm by T21 §3. Hence the same upper bound for the full integration to u carries this extra probability factor, using T21 (8) for each fixed shape. Dividing by the lower bound proves (7).

On successful lists with the origin in the interior of H, write \(G\) for the gauge of H and move each site of radius r on its ray to radius
\[
                    r'=\frac{r}{1-\lambda+\lambda r},\qquad
                                             0<\lambda<1/2.
\]
Write \(H'\) and \(G'\) for the new hull and gauge. The map is injective with list Jacobian at least \((1-\lambda)^j\), since the individual Jacobian is \((1-\lambda)/(1-\lambda+\lambda r)^4\). Positive radial scaling keeps the origin in the interior. The moved sites remain vertices. They lie on the unit level of \((1-\lambda)G+\lambda|\cdot|\) and are distinct boundary points of its strictly convex unit body by the triangle inequality with strictness off same rays. Consequently
\[
  (1-\lambda)G(x)+\lambda\le G'(x)\le G(x)
                    \quad(|x|=1),\qquad
  v_H\le v_{H'}\le v_H+\lambda(1-v_H).                                \tag{8}
\]
For the upper gauge bound the old sites lie in the new hull. For the upper volume bound integrate the convexity inequality for \(z^{-3}\) on \(z>0\) over unit sphere probability.

On the good event (7), \(H\supset (1-C\sqrt d)B\) by the volume of a ball cap of height s, equal to \(\pi s^2(1-s/3)\). We claim additionally
\[
        v_{H'}-v_H\ge
          \lambda\big[(1-C\sqrt d)(1-v_H)-Cj^{-1}(\log j)^{C_2}\big].  \tag{9}
\]
For a unit x whose ray hits F express \(x/G(x)\) as a convex combination of the sites \(r_i x_i\) on F with weights \(p_i\), \(|x_i|=1\). Setting \(w_i=G(x)p_i r_i\) gives \(\sum w_i x_i=x,\ \sum w_i/r_i=G(x)\). Hence
\[
 0\le\sum_i w_i-1=\sum_i w_i(1-x_i\cdot x)\le C d(F)^2,
 \qquad G'(x)\le (1-\lambda)G(x)+\lambda\sum_i w_i .
\]
Use that radial projection on the given annulus is uniformly Lipschitz and the weights have bounded sum. Convexity at \(G(x)\) gives a gain in inverse cubes at least \(3G(x)^{-4}\lambda(G(x)-1-C d(F)^2)\). The coefficient \(3G^{-4}(G-1)\) is at least \((1-C\sqrt d)(1-G^{-3})\). Integrate, using that the sphere area of the projected facet is at most a constant times \(|F|_2\). This proves (9).

If \(v_H\le u\) then \(v_{H'}\le u+\lambda d\). All original lists without the origin in the interior have volume fraction at most \(1/2\) by separation. Leave these lists fixed. The two images are disjoint by the interior property. With \(m=N-j\), (7)–(9) and the Jacobian give
\[
 d C_j'(u)\ \ge\ C_j(u)\left[
    -j+\frac{m d}{u}
          \left(1-C\sqrt d-\frac{C(\log j)^{C_2}}{j d}\right)
                  (1-o(j^{-2}))\right].                               \tag{10}
\]
Indeed use the two images as a lower integral for \(C_j(u+\lambda d)\). Relative to the original weight, \(v_{H'}^m/v_H^m\) is at least one everywhere, and on (7) is at least one plus m times the lower bound (9) divided by u. Multiply by \((1-\lambda)^j\), subtract \(C_j(u)\), divide by \(\lambda\) and let \(\lambda\downarrow0\) at fixed N and u. All good lists satisfy \(0\in\operatorname{int}H\). Thus the first line of (2) follows by (1), since \(j/(N d)=O(j^{-\delta})\) and \(1/(jd)=O(j^{-1/3})\).
## 5. The ordinary count and deviations

Let \(x_r\ge c_0\). On any fixed compact interval \(b_0\le j/r\le b_1\) in \((0,\infty)\), the preceding results apply with a possibly smaller constant in the threshold and any fixed \(\delta\in(0,1/3)\) eventually. This also proves (2) under any count restriction there, by summation. For the unrestricted sum we can retain, for instance, \(1/2\le j/r\le 2\). Indeed at all counts both \(C_j(u)\) and \(u C_j'(u)/N\) are bounded above by
\[
            C\binom Nj H_j^*\, u^{N-3}/(N-3)
\]
by T21 (6)–(8). The count factor is at most \(C_\zeta\exp(2j(1-\log(j/r))+\zeta j)\) for any fixed \(\zeta>0\), by T20R (1) and the elementary factorial bound as in T26 §3. Choose \(\zeta\) small. Outside the retained interval its log is at most \(2r-c_2r\) for large r. In contrast at the integer nearest r, (6) and Stirling give log \(2r+O(r^{1/3})\) for the corresponding factor, after removing \(u^{N-3}/N\). This proves the claimed restriction at exponentially small relative cost, uniformly even when \(-\log u\) is arbitrarily large. Thus the second line of (2) follows.

For either mass on the retained interval, its logarithm minus the common term \((N-3)\log u-\log N\) is
\[
  2j(1-\log(j/r))-\frac{c}{j\ell^2}
                      +O_J\big(r^{1/3}(\log r)^{-J}\big),               \tag{11}
\]
by (6), the first line of (2) and Stirling, absorbing \(O(\log r)\). The second derivative of the first term is at most \(-1/r\). The absolute derivative of the second term is at most \(C r^{-2/3}\). Thus the maximum of the two terms together differs from their value at r by \(O(r^{-1/3})\) by completing the square and testing a nearest integer. The cost of the sum is \(O(\log N)\) in logarithms, which is absorbed. This finishes (3).

For \(j=r+by\) with bounded y the difference in the two displayed terms of (11) from their values at r is
\[
                 -b^2 y^2/r +O(b^3/r^2+b r^{-2/3}).
\]
Here \(b\ge r^{2/3}(\log r)^{-L}\) and \(b=o(r)\), so the explicit errors and the error in (11) for \(J>2L+1\) are \(o(b^2/r)\). The same quadratic upper bound from the second derivative gives exponential tightness on this scale in the retained interval, and its exterior already has an exponential loss in r. Since \(\log N=o(b^2/r)\), summing the pointwise upper estimates gives the closed-set upper bound. Testing the nearest integer to \(r+by\) for y in an open set gives the open-set lower bound. This proves the stated principle for both versions.

The three-dimensional estimates use the solid ball for the signed-pressure inputs and the spherical deformation. The general dimensional statement is confined to the exact identity (1). For fixed u below one the conditional count deviations above do not localize its probabilities on the \(r^{1/2}\) scale.

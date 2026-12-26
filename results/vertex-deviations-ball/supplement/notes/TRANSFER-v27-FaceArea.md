# TRANSFER T27 · Area of large faces in the intrinsic volume law at every count

26 December 2026. In dimension three use the intrinsic probability \(\nu_m^*\) of CELL I180 (6) on maximal-simplex data for m vertices. Let C be its normalized convex hull of volume \(v=4\pi/3\), centroid zero and scalar covariance. For a polytope H write \(\mathscr F(H)\) for its facets. Denote the two-dimensional area of F by \(|F|_2\) and its Euclidean diameter by \(d(F)\).

## 1. Statement

For any fixed \(A>0\), there is a fixed B such that at **every** large integer m, outside a set of \(\nu_m^*\)-probability at most \(\exp(-m^{1/3}(\log m)^A)\),
\[
 \boxed{
 \begin{split}
 \max_{F\in\mathscr F(C)}d(F)&\le m^{-1/3}(\log m)^B,\\
 \sum_{F\in\mathscr F(C):\, d(F)>m^{-1/2}(\log m)^B}|F|_2
                      &\le m^{-2/3}(\log m)^B,\\
 \sum_{F\in\mathscr F(C)} |F|_2 d(F)^p
                      &\le m^{-p/2}(\log m)^{4B+2}\qquad(0\le p\le4).
 \end{split}}                                                         \tag{1}
\]
The bounds hold simultaneously for all images \(H=b+TC\) under invertible linear maps T with norm bounded by any specified fixed constant, enlarging B. In particular they hold for all placements in the unit ball since C contains a fixed centered ball. No lower bound on \(|\det T|\) is needed.

This is a coarse maximum bound with a stronger area bound. The latter is designed for changes of hull volume, where an interpolation error proportional to the squared diameter must be averaged over the surface. The method is to combine the signed variation of CELL V184 at many separated chart centers and use T20R (1) once for all their changes of count. The selected-count assertion of V184 (2) alone gives no such inference at a prescribed m.

Use CELL I180 (6),(10)–(12), V184 §§2–4 including the signed construction for (6)–(10), V123 §§2–4, H124 §§2–3, the deterministic argument of TRANSFER T3 §2, and T20R (1). We give the changes to the estimates and prove compatibility of the simultaneous replacements.

## 2. Mass comparison and chart parameters

As in I180 take normalized list volume on \(\mathcal L_m\), the successful lists with volume fraction, centroid and determinant-normalized covariance within \(m^{-2}\) of one, zero and the identity as in (10) there. Write K for this list hull. The intrinsic data have law \(\nu_m^*\) and \(K=b+TC\) with T within \(O(m^{-2})\) of an orthogonal matrix. It suffices to prove (1) for K. The further image assertion follows because an invertible affine map carries facets bijectively and multiplies diameters and areas from above by at most \(\|T\|\) and \(\|T\|^2\).

Use the same notation as V184 for list masses at activity \(w m^2\) per unit physical volume and count factorials, \(w=e/(vD),\ D=12\pi c_3\) labelled. Let Z be the mass of \(\mathcal L_m\), and \(Z_j(d)\) that of successful lists of length j in \(2B_3\) of volume at most \(v(1+d)\), \(0\le d\le1\), writing \(B_3\) for the unit ball. We now have
\[
           Z_j(d)/Z\le \exp\{C(m^{1/3}+md)\}\qquad (0\le j\le 3m/2).  \tag{2}
\]
Use the proof of V184 (5) prior to its use of a maximizing count. The log ratio for \(j\ge4\) is at most
\[
  2j(1-\log(j/m))-2m+S_j^*-S_m^*+O(\log m+md),
       \qquad S_j^*=\log H_j^*-j\log(D/j).
\]
Here the first two terms together are nonpositive and T20R (1) applies to both remaining intrinsic terms, absorbing bounded counts by enlarging C. The counts at most three have only polynomial numerator, while Z has log \(2m+O(m^{1/3})\). This proves (2).

Choose \(\tau>0\) small and fixed as in V184 §3 and require \((1-m^{-2\tau}) B_3\subset K\subset(1+m^{-2\tau}) B_3\). Failure costs at most \(\exp(-c m^{1-4\tau})\) by I180 (12) and (10)–(11). Use an \(m^{-1}\)-net of \(O(m^2)\) unit directions with one orthonormal frame each and dyadic scales
\[
 r_i=2^{-i}m^{-\tau/2},\qquad 0\le i\le I,\qquad
 s\le r_I<2s,\qquad s=m^{-1/2}(\log m)^M .
\]
Put
\[
 a=(\log m)^{-8},\qquad
 T_0=m^{1/3}(\log m)^{A+40},\qquad
 h=r^2,\quad N=mr^2,\quad q=\lceil T_0/N\rceil
\]
at a given scale r. Take M sufficiently large after the fixed powers of V123 and V184. Then \(N\ge a^{-p},\ h+m^{-2\tau}=o(a^p)\) for their sufficiently large fixed p. Also \(qN\ge T_0\), \(qN\le T_0+N=o(m)\). In particular
\[
        m^{1/3}+\log m+m q h^2=O(qN a^4),                              \tag{3}
\]
since \(m q h^2=qN h\). Logarithms of all local record counts in the cited constructions, including \(O(\log m)\) for frame and scale choices, are \(o(Na^4)\) by the choice of M.

In each chart use \(G=G_K,\ g(y)=(G(ry,1)-1)/h,\ Q_h(y)=(|(ry,1)|-1)/h\) and \(B_r=g-Q_h\). Call a chart bad if V184 (6) holds and the signed estimates (7) there fail with its fixed sufficiently large constants. The deterministic calculation in V184 §§3–4 shows that at every such chart there is a deletion region U and an upper area record \(b_0\) with the following properties.
* U consists of sites of positive last coordinate with rescaled bases in the deletion squares in \(D_4\), where \(D_j\) is the planar disk of radius j. The possible deleted lists have total mass at most \(\exp(N(c_0 b_0+C a^4))\), \(c_0=1/(2\pi)\), \(0\le b_0\le C\). At doubled activity use \(\sqrt2 c_0\) instead. These are upper bounds for the union with fixed records, and need no restriction coming from other patches.
* Given the original list, after deleting in U there is a family of insertions in U of total mass at least \(\exp(N(c_0 b_0+2a^3))\), of counts at most \(CN\). Each replacement leaves a successful list in \(2B_3\). Even adjoining the new sites to the original K increases its volume by at most \(C h^2\), and cannot extend K on rays outside the patch \(D_3\).

For precision about these inputs, (6) of V184 means \(\sup_{D_8}|B_r-l|\le a\) for an affine l. It supplies both the sheared graph bounds and the slope bounds in V123 (5)–(6), with the shell on both sides. The signed implication follows from the test bound immediately before V184 (10) is used for mass counting, via V123 (13) and both signs. Its contrapositive gives a test with gain \(>C'a^3\) for the required \(C'\), and hence the indicated second bullet by V184 (9) and V123 (10). V184 §3 allows central insertions above the old physical surface. Its comparison against supports outside \(D_3\) and its radial estimate on that disk give the stated volume bound. Up to this point the estimates use the shell, \(N\ge a^{-p}\), \(h,m^{-2\tau}\le a^p\), polynomial bounds in \(1/a\) absorbed by p and the record bounds. The small selected-count slope in V184 first enters the mass comparison for completed lists, which is replaced below by (2)–(3).

## 3. Simultaneous changes

Take q bad charts of the same radius r, with centers at pairwise chord distance at least \(40r\). Their disks up through \(D_8\) are disjoint in direction. In each choose a record and use the single-chart insertion family just described. All choices from the product of those families give successful simultaneous replacements. We verify this step.

Let \(K_i\) denote a hull after just the ith replacement. It contains zero in its interior and its radial function equals that of K outside the ith \(D_5\). For the removal part use the midpoint argument of T3 §2. Along a segment of bases of a single supported face, g is affine. On \(D_8\) the Hessian of \(Q_h\) is at least \(I/2\) for large m. From any base in \(D_6\), a segment of length one of this kind is impossible by the midpoint gap and the affine approximation of \(B_r\). Any such segment therefore has length at most \(C\sqrt a\), including segments to other contact bases. Contacts with nonpositive last coordinate would give arbitrarily long segments of bases by section of the contact cone, impossible as in T3. Thus faces meeting a removed site are contained radially inside \(D_5\). The boundary on other rays survives deletion, still giving support bounded below in every direction via the shell and the \(O(r)\) angular size of the deleted disk. The addition part uses the second bullet, since even adjoining the inserted sites to K does not extend it outside \(D_3\).

Form a positive homogeneous function by using the gauge of \(K_i\) within each corresponding \(D_6\) cone, and the gauge of K elsewhere, with value zero at zero. It is continuous and locally convex away from zero because there is an intervening region of agreement. Its restriction to every segment avoiding zero is convex by local convexity on an interval. This last assertion follows, for instance, by dividing a compact interval into a sufficiently fine equal mesh on which successive slopes are nondecreasing and taking a limit. On lines through zero convexity follows from homogeneity and positivity. Thus the unit sublevel set is a convex body, agreeing locally along its boundary with the indicated bodies. Its volume is at most \(|K|+C q h^2\) by integrating on rays.

All simultaneously retained or inserted sites are extreme in this body. Near each such site the body is given by the corresponding single replacement or by the original K, in which it is extreme. Any nontrivial segment with that site in its relative interior would give such a segment locally. Thus the hull of the simultaneous list is successful, lies in \(2B_3\) and has volume at most \(v(1+m^{-2}+C q h^2)\). This uses no independence assertion about choices conditional on the original list. The product of the available insertion families gives a lower bound for the measure of compatible completions.

## 4. Bounding the number of bad charts

Fix q such centers and the records in them. Call \(l\) the total number removed. The factorial measures on the q disjoint U regions and their complement multiply, including the choices of labels. By the upper bullet the removed-list mass is bounded by
\[
           \exp\left(N c_0\sum_{i=1}^q b_i+C q N a^4\right),
\]
with \(b_i\) the corresponding upper records. For \(l\le C_1 qN\), retain as a necessary condition on the exterior list that it has simultaneous completions of mass at least
\[
            \exp\left(N c_0\sum_{i=1}^q b_i+2 q N a^3\right)
\]
of total inserted count at most \(CqN\), successful in \(2B_3\) with the preceding volume bound. This is a measurable test by integration with fixed regions and count and volume limits. It uses no record of the perturbation chosen from the test class. The integral of those completion masses against the exterior lists is bounded by
\[
 \sum_{0\le i\le CqN} Z_{m-l+i}(m^{-2}+C qh^2)
                                  \le Z\exp(C' qN a^4)
\]
by (2)–(3). A completed list determines the sites in all recorded regions, so there is no further multiplicity. The count range fits (2) by \(qN=o(m)\). Division by the test threshold and multiplication by the removed-list bound gives an exponential saving in \(qNa^3\).

If \(l>C_1 qN\) the retained list by heredity contributes at most \(Z_{m-l}(m^{-2})\). Use doubled activity for each removed list and extract \(2^{-l}\). By (2)–(3) and bounded \(b_i\), taking \(C_1\) sufficiently large gives an exponential saving in \(qN\). The same argument permits an upper record supplied by any witness of a failed test, because only the finite records, removed-list bounds and measurable tests enter the union bound.

Counting frames, choices of l and all records costs \(\exp(o(qNa^4))\) by §2. Therefore except with probability at most \(\exp(-c T_0 a^3)\) on the shell there is no such separated q-tuple at any scale, including the \(O(\log m)\) scales in the bound. Here the probability estimate is for intersection with the shell. In particular at every scale with \(N\ge T_0\) there is no bad chart. When \(N<T_0\), the net centers of all bad charts at that scale lie within \(40r\) of at most \(q-1\) centers, by maximal packing.
## 5. From local charts to area

At any fixed net center the signed first-failure argument of V184 §4 works through the last consecutive scale free from a bad chart at that center. In particular at every scale in this initial sequence we have \(\sup_{D_8}|B_r-l|\le a\) for some affine l. We recall why truncating the sequence and changing a are harmless. At fixed initial indices the shell gives \(O(4^i m^{-\tau})=o(a)\). At a putative first failure of the affine bound, the preceding charts satisfy all the estimates (7) of V184. Under the dilation \(B_{r_i}(y)=4^k B_{r_{i-k}}(2^{-k}y)\) they give local compactness after subtracting one affine function and dividing by a. Specifically mollification error divided by a is \(O(a^{199})\), and the controlled Laplacian has the \(L^2\) plus \(O(a)\) in \(L^1\) decomposition of H124 (7), with the latter term polynomially bounded in \(1/a\). Its planar log potential tends to zero as in H124 §2. The signed test error after division is \(O(a^{1/4})\), so any limit is biharmonic, with quadratic growth by comparing successive affine approximations. It is a polynomial of degree at most two by H124 §2. Applying the test functions at the end of V184 §4 from the compactly supported kernel H of H124 (9), the pairings of second derivatives with H change by \(O(a^{1/4})\) per step after division, including the step into the putative failure. There are only \(O(\log m)\) steps and \((\log m)a^{1/4}\to0\). Thus the limiting Hessian vanishes, contradicting first failure on \(D_8\). This sequential contradiction is uniform over the chosen centers and stopping scales.

For a direction x choose a nearest net center. If the preceding argument has reached scale r there, the ray of x has chart base in \(D_1\) since \(m^{-1}/r=o(1)\). Every face meeting its boundary point has physical diameter at most \(Cr\) by the midpoint argument of §3 and the uniform Lipschitz bound on the radial map \(x\mapsto x/G_K(x)\). This bound follows from the uniform inner and outer balls. At every center the argument reaches a scale in
\[
             [(T_0/m)^{1/2},\, 2(T_0/m)^{1/2})
\]
for large m. This proves the first diameter bound with logarithmic powers.

If at a nearest center the argument cannot be continued to \(r_I\), at some scale with \(N<T_0\) the center was bad. Such x are covered, scale by scale, by \(q-1\) chord disks of radius \(41r\). Their combined spherical area summed over scales is at most
\[
                C\sum_{N<T_0}(q-1)r^2
                         \le C(\log m)T_0/m.
\]
At every other direction the face diameter is at most \(C s\). The radial map is uniformly Lipschitz, so the total surface area of the larger facets is at most a constant times this spherical measure. Indeed their relative interiors have disjoint preimages under radial projection, and a Lipschitz map multiplies two-dimensional Hausdorff measure by at most the square of its Lipschitz constant. The same bound on the whole sphere gives uniformly bounded total area. This proves the second claim with logarithmic powers. For the last line the small facets contribute at most \(C(C s)^p\). The larger ones contribute, up to fixed logarithmic powers, \(m^{-2/3-p/3}\le m^{-p/2}\) for \(0\le p\le4\). Choose B large enough to absorb all powers and constants, using the same two diameter cutoffs before enlarging B. Finally \(T_0 a^3=m^{1/3}(\log m)^{A+16}\), so including the shell exception preserves the stated probability.

For a single chart at scales below \(m^{-1/3}\) the cost \(O(m^{1/3})\) in (2) could exceed the local saving. The simultaneous argument charges this cost once. It yields the area and moment estimates without asserting the near-spacing maximum diameter at all intrinsic counts.

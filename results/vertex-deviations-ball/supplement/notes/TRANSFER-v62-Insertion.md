# TRANSFER T62 · A reverse insertion estimate and the lower tail at a single integer

26 December 2026. A nearly volume-optimal inscribed polytope allows a large set of insertions that keep every old vertex and increase volume by the natural one-vertex scale. This yields a reverse bound for adjacent count probabilities and an exponentially accurate reduction of the lower tail to its last count.

## 1. Statements

Use the solid unit ball B in fixed dimension \(d\ge2\), with volume probability \(\mu_B\). Let \(m=d-1,\ p=1+2/m,\ \ell=j^{-1/m}\), and \(\Delta_j\) the least missing fraction over all hulls of at most j sites in B. There exist positive constants \(\epsilon,a,c\) and an integer \(j_0\), depending only on d, with the following property.

If K is a j-vertex polytope in B with \(j\ge j_0\) and
\[
                        1-\mu_B(K)\le\Delta_j+\epsilon\ell^2 ,
\]
then a set of directions v of spherical probability at least c works simultaneously for every \(1-a\ell^2\le s\le1\). Namely
\[
 \boxed{\quad \operatorname{conv}(K,sv)
   \text{ has }j+1\text{ vertices and }
    \mu_B(\operatorname{conv}(K,sv))-\mu_B(K)\ge c j^{-p} .\quad}        \tag{1}
\]
Thus the volume probability of suitable insertions is at least \(c'\ell^2\). The deterministic assertion has no random-position or simplicity hypothesis.

Take N iid positions, or a Poisson sample of mean N and position law \(\mu_B\), with V the vertex count, \(q_j=\Pr(V=j)\) and \(A_j=N/j^p\). There are dimension constants \(A_0,C,c>0\) such that, for \(j\ge j_0,\ A_j\ge A_0\),
\[
 \boxed{\quad
       c A_j e^{c A_j}\le q_{j+1}/q_j\le C A_j e^{C A_j},\qquad
       1\le\frac{\Pr(V\le j)}{q_j}\le 1+C e^{-c A_j}.
 \quad}                                                               \tag{2}
\]
In particular for \(j\to\infty,\ j=o(N^{1/p})\) the lower tail is equivalent to the local mass, and the conditional laws of any common observable given \(V\le j\) and given \(V=j\) differ in total variation by \(O(e^{-cA_j})\). Neither estimate gives an exact consecutive asymptotic.

Use T61 (2)–(6), the angular protection argument of T59 §4, and T12 (1) and §1 (5) with its shell volume estimate.

## 2. Few very close neighbors

Throughout \(\epsilon\le1\), and j may be taken sufficiently large after each fixed choice of constants. By T61 (4), the missing fraction \(\delta_K=1-\mu_B(K)\) is at most \(C\ell^2\). Thus K contains \(B/2\) by the fixed cap argument. Write its vertices \(r_i u_i\) with \(r_i>0\) and unit \(u_i\).

For every fixed \(\zeta>0\) there exist \(\tau>0\) and \(\epsilon_0>0\) such that when \(\epsilon\le\epsilon_0\), at most \(\zeta j\) vertices have another direction at chord distance less than \(\tau\ell\). To see this, take the vertices in order of decreasing radius and retain a vertex only if its direction has distance at least \(\tau\ell\) from all previously retained ones. For each discarded point a retained one of at least its radius is within \(\tau\ell\). Hence the hull of the retained points has missing fraction at most
\[
                         \Delta_j+(\epsilon+C\tau)\ell^2
\]
by T61 (5). For any fixed \(0<\lambda<1\), T61 (3) gives
\[
 \frac{\Delta_{\lfloor(1-\lambda)j\rfloor}-\Delta_j}{\ell^2}
                   \longrightarrow a_-\big((1-\lambda)^{-2/m}-1\big)>0 .
\]
Thus the number discarded is less than \(\lambda j\) on taking \(\tau,\epsilon_0\) small. Retained directions with a close neighbor must have a discarded neighbor. Each discarded direction is close to at most \(C_d\) retained ones by packing, with constant independent of \(\tau\). Taking \(\lambda\) small relative to \(\zeta\) proves the assertion. Call the vertices with a neighbor closer than \(\tau\ell\) crowded.

## 3. Two surrounding simplices

In a frame centered at a unit direction v use coordinates
\[
                  y=(\ell x,1-\ell^2 h).
\]
Here \(2h\ge |x|^2+\ell^2 h^2\), and Euclidean volume in these coordinates acquires the factor \(\ell^{m+2}=j^{-p}\). For a large fixed scale R seek sites of K with projected x near \(R u_i^*\), where the \(u_i^*\), \(0\le i\le m\), are a regular simplex centered at zero with unit circumradius. We require their projected convex hull to contain \(\{|x|\le c_d R\}\) and all their depths to be at most \(C_d R^2\).

Take a uniformly rotated frame, including v. The probability of failure of this condition is \(O_d(R^{-2})\) uniformly for \(j\) sufficiently large depending on R. For each unit direction
\[
                 n_i=(\ell R u_i^*,\sqrt{1-\ell^2 R^2})
\]
in this frame, choose a support vertex of K. If \(1-h_K(n_i)\le c_1 R^2\ell^2\), where \(h_K\) is the support function, the vertex is within \(\sqrt{2c_1}R\ell\) of \(n_i\) in Euclidean distance. Its x projection is as desired on taking \(c_1\) small. Its depth from v is at most \(C_d R^2\) in scaled coordinates by
\[
   1-v\cdot y\le 1-n_i\cdot y+|v-n_i|\sqrt{2(1-n_i\cdot y)}
                                      +|v-n_i|^2/2 .
\]
The support failure probability follows from Markov's inequality and
\(\int(1-h_K(n))\,d\sigma(n)\le\delta_K\)
for normalized spherical measure, since \(1-h_K(n)\le1-r_K(n)^d\) using the radial function. Each \(n_i\) is uniform by rotation, with no independence needed. The chosen sites also have depths at least \(c_d' R^2\) because \(|x|\ge R/2\).

For any insertion \(s v\), \(1-\ell^2\le s\le1\), that ties or beats these guards in a unit normal n, one has \(n_d>0\) and
\[
                    |\xi|=|n'/(\ell n_d)|\le C R .
\]
Indeed compare \(\ell n'\cdot x_i\) with \(\ell^2 n_d(h_i-h_{\rm new})\) at each guard. The projected simplex contains the stated disk and all the depth differences are positive. As in T59 §4, a point tying or beating all guards at this normal satisfies \(h-\xi\cdot x\le C'R^2\), hence \(h\le C''R^2\) by \(|x|\le\sqrt{2h}\). Any old vertex that could lose its strictly exposing normal must therefore have direction within \(L\ell\) of v, with \(L=C_d'''\,R\) fixed. Indeed its own old maximum ties or beats every guard while the insertion must at least match it.

Require also a second surrounding simplex as above at a fixed scale \(R'\) much larger than L, centered at the same v. Its projected hull contains \(\{|x|\le L+1\}\) and all its depths are bounded by a fixed constant M. The probability both requirements hold is at least \(7/8\) by choosing R and then \(R'\) large. These choices do not use \(\tau,\epsilon\). The second simplex supplies the following fact. For any direction w within \(L\ell\) of v there is a point of K at each projected x in the unit disk about the projection of w in the scaled coordinates, with
\[
                         1-w\cdot y\le M'\ell^2                       \tag{3}
\]
for a fixed \(M'\). Take the convex combinations of the second guards above that disk. They have depth at most M, and the change of pole to w in (3) costs at most a fixed multiple of \(\ell^2\) by the same dot product inequality. We can use the affine graph of the simplex over this disk.
## 4. A volume gain and the exceptional deep vertices

Suppose both surrounding conditions hold, \(|w-v|\le L\ell\) and \(h_K(w)\le1-b\ell^2\) for some fixed \(0<b\le1\). Adding a point \(z=s w\), \(1-b\ell^2/4\le s\le1\), gains volume at least \(c_b\ell^{m+2}\) in a region of Euclidean distance less than \(\rho\ell\) from w, for any fixed \(0<\rho\le1\), allowing the constant also to depend on \(\rho\). To verify this, take the disk in the affine graph of (3) and cone it to z. Its m-area is at least \(c\ell^m\) by projection. The plane of this graph has a normal within \(O(\ell)\) of v, after choosing positive vertical sign, because in the scaled coordinates its gradient is bounded on the unit disk by the fixed depth bound. The plane point over the projection of z lies in that disk for large j since \(|w-v|\le L\ell\) and \(1-s=O(\ell^2)\). It is below z in w coordinate by at least \(3b\ell^2/4\), so the perpendicular height from z is at least \(c b\ell^2\): the vertical difference is at least this w-coordinate difference and the unit plane normal has vertical component at least \(1/2\). Thus the cone volume is at least \(c b\ell^{m+2}\). Restrict to a fixed small homothetic fraction about z. By (3) the w-coordinate deficit throughout the restricted cone is at most \((b/4+\lambda M')\ell^2\) for fraction \(\lambda\). This is strictly below \(b\ell^2\) for \(\lambda\) small, so the cone is outside K. All points of the disk are within \(C\ell\) of w by (3), giving the requested distance bound by further decreasing \(\lambda\). The lost constant factor is only \(\lambda^d\), independent of j. This proves the gain, also in probability volume after normalization.

Choose \(c_0>0\) small so that the fraction of directions v within \(c_0\ell\) of any of the j directions is at most \(1/8\) by area. Choose \(\zeta\) so small that at most another \(1/8\) is excluded by the \(L\ell\) neighborhoods of all crowded vertices from §2. Use the resulting fixed \(\tau,\epsilon_0\). Fix \(a>0\) with
\[
                        a<\min(c_0^2,\tau^2,1)/16 .
\]
Consider uncrowded vertices with \(1-r_i\ge a\ell^2\) for which some frame satisfying both surrounding conditions has pole within \(L\ell\) of \(u_i\). For any such vertex,
\[
                     h_K(u_i)\le 1-a\ell^2 .
\]
Indeed the vertex itself is that deep, and every other direction has dot product at most \(1-\tau^2\ell^2/2\) with \(u_i\), with negative dot products harmless. Adding \(u_i\) to K thus gives a gain at least \(c_2\ell^{m+2}\) within distance \(\tau\ell/4\) of \(u_i\), using the preceding cone with \(b=a\) and decreasing \(\tau\) to at most one if needed. These regions are disjoint since the directions are uncrowded. All are contained in the hull of the j unit directions, which contains K. In fact the origin is a convex combination of the \(r_i u_i\), so by rescaling the weights it is a convex combination of the \(u_i\) as well. This hull has missing fraction at least \(\Delta_j\). Hence the number of these deep vertices is at most
\[
                 \frac{\epsilon\ell^2}{c_2\ell^{m+2}}
                                         =(\epsilon/c_2)j .
\]
For \(\epsilon\le\epsilon_0\) sufficiently small, excluding their \(L\ell\) neighborhoods costs at most another \(1/8\). The definition here can be made deterministically by admitting every vertex with such a witnessing simplex and pole, with no choice depending on a random position. For a fixed finite K this only selects a subset of its finite vertex set.

The surviving frame set has probability at least \(1/2\) by §3 and the exclusions. For a surviving v and any \(1-a\ell^2\le s\le1\), the point \(sv\) is strictly exposed in direction v by the \(c_0\ell\) exclusion. Apply the cone estimate at \(w=v,\ b=c_0^2/2\), taking \(c_0<1\). Every old vertex within angular chord \(L\ell\) has depth less than \(a\ell^2\) and is uncrowded. It therefore keeps strict exposure in its own direction, by the dot product comparisons with both the other old directions and v. No farther vertex can lose its strictly exposing normal by §3. These conditions prove (1). The set of directions with the stated simultaneous conclusions may equivalently be bounded below using the measurable sufficient conditions just used on frames. In particular for the volume insertion bound it suffices to integrate the pointwise success indicator over frames and radii. All strict exposure tests are finite convex hull tests.

## 5. Integrating an insertion

Use the j-list expectations in T61 (6). In those integrals restricted to all j sites being vertices, with the appropriate volume weight, the fraction satisfying the near-optimality assumption of §1 is at least \(1/2\) for \(A_j\ge A_0,\ j\ge j_0\), by T61 (2) at \(v=\epsilon\ell^2\), since \(N\ell^2=j A_j\). For each such list the measure of insertions in (1) is at least \(c\ell^2\). If its old and new volume fractions are \(u,u'\), the iid weight ratio obeys
\[
                  (u')^{N-j-1}/u^{N-j}
                       \ge (1+c j^{-p})^{N-j-1}\ge e^{c' A_j}
\]
by \(u\le1,\ u'-u\ge c j^{-p}\) and \(N-j-1\ge N/2\) on increasing thresholds. The Poisson weight ratio is at least \(e^{c A_j}\) directly. Integrate first in the new site and then in the j-list. The ratio of label factors in T61 (6) is \((N-j)/(j+1)\) or \(N/(j+1)\). This yields the lower bound in (2).

The upper bound follows from T12 (1) for iid input. For Poisson input repeat T12 §2 with the volume weight \(e^{-N(1-u)}\) at both counts. On a successful \((j+1)\)-list, at least half the deletions cost at most \(C j^{-p}\) in volume and the removed point belongs to the shell of T12 (5), of probability content at most \(C j^{1-p}\) by the following estimate there. Thus averaging these choices and integrating the removed site gives a factor \(\le C j^{1-p} e^{C A_j}\) in the ratio of list integrals. Multiplying by \(N/(j+1)\) proves the bound.

For completeness the missing finitely many lower ratios do not obstruct the tail. For fixed \(i\ge d+1\), \(\Delta_{i+1}<\Delta_i\), since one can insert outside any optimal finite hull. In the lower bound on \(q_{i+1}\) use a small positive-mass neighborhood of an optimum with all vertices and volume strictly above the i-site maximum. The corresponding upper bound on \(q_i\) uses that maximum. Formula (6) of T61 gives \(q_i/q_{i+1}\le e^{-c_i N}\) for large N in either model since label factors are polynomial for fixed i. In iid sampling the counts below \(d+1\) are impossible for large N. In the Poisson law the combined probability below \(d+1\) is \(e^{-N}\sum_{l=0}^d N^l/l!\), exponentially small relative to \(q_{d+1}\) by a positive-volume test simplex. Adjusting constants for the finite initial segment, the ratios downward from j to \(d+1\) are bounded by \(C e^{-c A_j}\), as \(A_i\ge A_j\) for \(i\le j\). Increase \(A_0\) to make this less than \(1/2\) and sum the geometric bound. This proves (2). The variation assertion follows by writing the conditional lower-tail law as a mixture with the law at j.

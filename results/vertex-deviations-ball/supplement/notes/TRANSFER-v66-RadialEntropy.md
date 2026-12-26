# TRANSFER T66 · The cost of reaching a volume optimum

26 December 2026. A bound on the number of deep vertices, with an exceptional subset integrated separately, gives a radial probability estimate for near-optimal inscribed polytopes. It forces the joint rate to be infinite on its lower volume-deficit boundary. In the disk, angular spacings also determine the next logarithmic term for small counts.

## 1. Statements

Fix \(d\ge2,\ m=d-1,\ p=1+2/m,\ \ell=k^{-1/m}\). In the unit Euclidean ball B use probability volume \(\mu\) and normalized spherical area for directions. Let \(\Delta_k\) be the minimum missing fraction for the hull of k points of B. Define
\[
  F_k(u)=\Pr\big(\text{all k sites are vertices},\
              1-U\le\Delta_k+u\ell^2\big)
\]
for a volume-uniform iid k-list, where U is the hull volume fraction. Let \(G_{k,r}(u)\) be the supremum, over r fixed distinct unit directions, of the probability of the same volume bound with these directions and \(k-r\) independent uniform sphere sites. In that case all k sites lie on the sphere and are almost surely vertices.

There are positive constants depending only on d such that for \(k\ge k_0,\ 0<u\le u_0\),
\[
 \boxed{
  \begin{split}
       (c\ell^2)^k u^{(1+m/2)k}
            &\le F_k(u)\le (C\ell^2 u)^k G_{k,r}(u),\\
       (c\ell^2)^k u^{k+(k-1)/2}
            &\le F_k(u)\le (C\ell^2)^k u^{k+(k-1)/2}
                                    \qquad(d=2).
  \end{split}}                                                        \tag{1}
\]
Here \(r=\lfloor C_0 u k\rfloor\le k/2\) for suitable \(C_0\) and sufficiently small \(u_0\). No uniform conditional bound on all k radii at fixed directions is asserted. In fact any k-vertex hull counted here with radii \(r_i\) satisfies
\[
           \#\{i:1-r_i\ge t\ell^2\}\le Ck\big(u+(u/t)^{1/p}\big)\qquad(t>0).      \tag{2}
\]
The center of B is interior for all these lists.

For N iid volume-uniform sites or a Poisson sample of mean N and the same location law, let \(V\) count hull vertices. Put
\[
    A=N/k^p,\qquad
    B_k=\begin{cases}(N-k)\log(1-\Delta_k)&\text{for iid input},\\
                 -N\Delta_k&\text{for Poisson input}.
          \end{cases}
\]
For \(A\ge A_0,\ k\ge k_0\), both \(q=\Pr(V=k)\) and \(q=\Pr(V\le k)\) satisfy
\[
 \begin{split}
         -\tfrac m2 k\log A-C k&\le \log q-B_k\le C k,\\
          \log q &= B_k-\tfrac{k-1}{2}\log A+O(k)
                                                  \qquad(d=2).
 \end{split}                                                          \tag{3}
\]
There is no upper restriction on A. In the disk \(\Delta_k=1-k\sin(2\pi/k)/(2\pi)\) here.

Use \(I,R,H,J,a_-\) from T60 (1)–(2) and T61 (3). Then for fixed d,
\[
 \begin{split}
  -C x &\le I(x)-a_-x^{1-p}
              \le \tfrac{mp}{2}x\log(1/x)+C x\qquad (x\downarrow0),\\
      \log(1/u)-C &\le H(a_-+u)
              \le (1+m/2)\log(1/u)+C\qquad(u\downarrow0).
 \end{split}                                                          \tag{4}
\]
In particular \(H(a_-)=+\infty\), hence \(J(x,a_- x^{1-p})=+\infty\) for every \(x>0\). For \(d=2\), the two upper estimates give equalities up to \(O(x)\) and \(O(1)\), respectively.

Use T12 (3),(5), T61 (3),(4),(6) and §5, T62 (1)–(2), T60 (1)–(6). These statements are at logarithmic precision and make no assertion about densities at a boundary.

## 2. Radial cost at fixed directions

The gap between successive optima obeys
\[
                 \Delta_{i-1}-\Delta_i\ge c i^{-p}                   \tag{5}
\]
for all sufficiently large i, by inserting into an optimum of size \(i-1\) using T62 (1). Such an optimum uses all its sites as vertices on the sphere by T61 §2. By T61 (4), \(\Delta_k\asymp\ell^2\). Thus every hull K under consideration contains \(B/2\) by the fixed cap argument for large k, taking \(u_0\le1\).

Write its vertices \(r_i v_i\) with unit directions \(v_i\). Triangulate the boundary with existing vertices, and partition K into cones from the origin to these triangles of dimension m. For a boundary simplex F let \(b_F\) be the probability volume of its cone. Replacing the vertices by the directions \(v_i\) increases its cone volume to \(b_F/\prod_{i\in F}r_i\), and preserves the set of radial directions in each cone. The new cones lie in the convex hull of all \(v_i\) since zero is a convex combination after adjusting the weights. This proves that the direction hull also meets the prescribed volume bound and that
\[
        \sum_F b_F \sum_{i\in F}(1-r_i)
          \le \sum_F b_F\left(\prod_{i\in F}r_i^{-1}-1\right)
          \le u\ell^2.                                                \tag{6}
\]
For the last inequality use optimality of \(1-\Delta_k\) as an upper bound on the volume of the direction hull. The new cones need not give its exact triangulation.

Let j be the number of radii in (2), and remove these j vertices. For \(j=0\) the claim holds. Otherwise the cones touching removed vertices have total volume at most \(u/t\), so their angular union E has probability at most \(2^d u/t\), by the inner ball. For j above a sufficiently large dimensional constant, add \(\lfloor j/2\rfloor\) unit vectors whose hull contains \((1-Cj^{-2/m})B\), by the net construction of T61 (4). The new hull contains zero, so outside E it contains the same radial segments as K. On E its loss in radial dth powers is at most \(C j^{-2/m}\). It has at most \(k-\lceil j/2\rceil\) vertices. By (5), even summing only up to the last half of the k indices if needed,
\[
             c j k^{-p} \le u\ell^2+C j^{-2/m} u/t .                 \tag{7}
\]
Here the first term is the original excess above \(\Delta_k\).

For bounded positive j first add only the origin, obtaining volume loss at most \(2^d u/t\). If \(u/t\) exceeds a small dimensional constant, (2) is immediate. Otherwise this hull still contains a ball around zero by the cap argument, so the origin is redundant and the same estimate (7) holds with a larger constant. In (7), either \(j\le C_0 u k\), or absorbing the first term gives \(j/k\le C(u/t)^{1/p}\). This proves (2).
Take \(r=\lfloor C_0 u k\rfloor\) and omit the r deepest vertices, choosing any tie rule. At every threshold at which even one of the others is counted we have \(j>C_0 u k\). Thus among the remaining indices the fraction relative to k at depth at least \(t\ell^2\) is at most \(\min(1,C(u/t)^{1/p})\). By the layer integral for log,
\[
           \sum_{i\text{ remaining}}\log(1+(1-r_i)/(u\ell^2))\le C k ,
\]
using \(\int_0^\infty\min(1,C z^{-1/p})\,dz/(1+z)<\infty\).
At any fixed directions the integral in the remaining radii subject to this log bound is at most
\[
 e^{C k}\left(\int_0^1 d\,w^{d-1}
         (1+(1-w)/(u\ell^2))^{-2}\,dw\right)^{k-r}
        \le e^{C' k} (u\ell^2)^{k-r}.
\]
Sum over at most \(2^k\) choices for the omitted labels. Their own sublist must be in convex position. Integrate their positions using T12 (3) at that sublist size, which costs at most \((C r^{-2/m})^r\) for \(r>0\). For any realization, their directions are distinct off a null set. The remaining directions must pass the spherical test in (6), so the additional factor \(G_{k,r}(u)\) applies before integration of the omitted sites. Use
\[
      (r^{-2/m}/(u\ell^2))^r
               = (k/r)^{2r/m}u^{-r}\le e^{C k}
\]
by \(r\le C_0 u k\), interpreting the factor as one at \(r=0\). This proves the upper bound in the first line of (1). Discarding the first term of (7) before this argument would leave an uncontrolled contribution from exceptionally deep sites.

## 3. Perturbing an optimizer

An optimal k-site hull \(K_*\) has directions separated by at least \(c\ell\). We include the proof. By T12 (5), remove one vertex at loss \(O(k^{-p})\). Write L for the resulting hull and \(b=\min h_L\) for its minimum support on the unit sphere. It contains \(bB\) with \(b\ge3/4\) for large k by the volume bound and the cap argument. Choose a minimizing unit normal n. Adding n gains volume at least \(c(1-b)^{1+m/2}\). In fact take the disk perpendicular to n in \(bB\) at level \(2b-1\), of radius at least \(c\sqrt{1-b}\), and cone it to n. Half the linear height on the apex side lies above the support of L, retaining a fraction \(2^{-d}\) of the cone volume. Optimality thus gives \(1-b\le C\ell^2\). In particular \(K_*\supset(1-C\ell^2)B\).

Suppose unit vertices v,w have distance \(z\le\ell\). Let \(L'\) be the hull after deleting v. In any unit normal n where the support decreases, \(|n-v|\le C\ell\). Consequently
\[
  0\le h_{K_*}(n)-h_{L'}(n)\le n\cdot(v-w)
                      \le z^2/2+C\ell z\le C'\ell z .
\]
This gives \(L'\supset(1-C''\ell^2)B\). For a ray where the radial function decreases take a support normal at the ray's intersection with \(\partial L'\). The support difference there is positive, the dot product of ray direction and normal is at least \(1-C''\ell^2\), and the radial decrease is at most twice the support difference. Therefore the affected ray directions are within \(C\ell\) of v. The total volume loss is at most \(C\ell^{m+1} z\), while (5) bounds it below by \(c\ell^{m+2}\). This proves separation.

Choose disjoint boxes at all optimal vertices. Take directions within \(\alpha\sqrt u\,\ell\) of the center direction and radii at least \(1-\alpha^2 u\ell^2\). By separation and a small fixed \(\alpha>0\) each choice gives strict exposure in each point's own direction. Each box has probability at least \(c u^{1+m/2}\ell^{m+2}\). Conditional on one independent site in each box, their expectations are the corresponding optimal vertices scaled by a common factor at least \(1-C\alpha^2 u\ell^2\), by rotational symmetry and the identity \(1-v\cdot w=|v-w|^2/2\) on the sphere.

Volume of a hull is convex in each individual site with all others fixed. Indeed for a full-dimensional hull of the other points its increase on adding a site is the sum over facets of their areas times the positive part of signed height, divided by d, by the visible pyramid decomposition. For dimension \(d-1\) use the absolute height, and for smaller dimension the volume stays zero. Successive Jensen inequalities by independence now give expected volume fraction at least \(1-\Delta_k-C'\alpha^2 u\ell^2\). The excess deficit over \(\Delta_k\) is nonnegative. At least half the conditional mass thus meets the required bound on choosing \(\alpha\) small. There are \(k!\) disjoint label assignments, proving the lower bound of (1).

For the disk use the regular k-gon from T61 §5. Rotate so that its first vertex has exactly the direction of the first label, which can be arbitrary. Restrict its radius as before and use the boxes on the other \(k-1\) labels with \((k-1)!\) assignments. Given the first direction all the choices remain independent, and the mean radii along the center directions are bounded below by the same factor as above. Their hull contains the optimum scaled by that factor. Indeed positive radial multiples of vertices whose hull surrounds zero still surround zero, and each required radial segment is present. This saves one factor \(\sqrt u\) in the angular probabilities and proves the sharper disk lower bound.

## 4. Angular cost for the disk

We show
\[
                  G_{k,r}(u)\le C^k u^{(k-\max(r,1))/2}.              \tag{8}
\]
If \(r=0\) fix the direction of the first label by rotation. Thus take \(r'=\max(r,1)\ge1\) directions fixed. The k circular gaps \(\theta_i\) sum to \(2\pi\) and are at most \(\pi/2\) for the volume event when k is large, by the cap argument. Put \(h=2\pi/k\). The tangent error for sine obeys
\[
       \sin h+\cos h(\theta-h)-\sin\theta
                               \ge c h(\theta-h)^2
                  \qquad(0\le \theta\le\pi/2).
\]
Use the integral Taylor remainder with \(\sin w\ge2w/\pi\) on this interval. In the first half of the segment from h to \(\theta\) the argument is at least \(h/2\). Sum and use the disk area formula and optimum. This yields
\[
                       \sum_i(\theta_i-h)^2\le C u/k .
\]
There are at most \(k^{k-r'}\) ways to place the remaining labels in circular order relative to the fixed directions, starting at one designated fixed label. Indeed assign distinct slots after the start to the free labels, and the remaining fixed directions have their prescribed order. On each order retain the gap immediately preceding each free label. These \(k-r'\) gaps have Jacobian one from the free angles, by triangularity in each run between fixed directions. Their volume is bounded by that of a Euclidean ball of radius \(C\sqrt{u/k}\) in dimension \(k-r'\ge k/2\), at most \((C'\sqrt u/k)^{k-r'}\) by the unit ball formula. This proves (8). Since \(r\le C_0uk\), the difference from \(u^{(k-1)/2}\) costs at most \(e^{C k}\). This proves (1).
## 5. From volume to exact counts

With \(u=(1-U-\Delta_k)/\ell^2\), the label factors in T61 (6) equal
\[
           (A/\ell^2)^k e^{O(k)}
\]
by Stirling and, in the iid case, \(N\ge2k\) for the stated thresholds. After removing \(e^{B_k}\), the weight is \(e^{-k A u}\) in the Poisson law and \((1-u\ell^2/(1-\Delta_k))^{N-k}\) for iid sampling. Thus the remaining weight is at most \(e^{-c k A u}\) throughout and at least \(e^{-Ck}\) on \(0\le u\le1/A\), when \(A_0\) is sufficiently large.

For clarity, whenever
\[
            F_k(u)\le(C\ell^2)^k u^{b_k},\qquad
                  c_1 k\le b_k\le C_1 k                              \tag{9}
\]
holds through \(u_0\), it extends to all \(u>0\) with an enlarged C, by T12 (3) at count k. Integrating the exponential majorant against this subprobability gives at most
\[
       (C\ell^2)^k \frac{\Gamma(1+b_k)}{(c k A)^{b_k}}
                          \le (C'\ell^2)^k A^{-b_k}
\]
by Fubini with the exponential tail integral and Stirling. A corresponding lower estimate with exponent \(b'_k\) follows by using a lower bound for \(F_k(1/A)\). Taking the exponents in (1), and \(G_{k,r}\le1\) for the general upper bound, proves (3) for the point mass. T62 (2) transfers it to the lower tail.

Finally fix small \(x>0\) and use Poisson \(N=(k/x)^p,\ A=x^{-p}\). Divide (3) by \(T=k/x\) and let k tend to infinity. T60 (5) at zero and T61 (3) give the I bounds in (4), including the matching disk formula. Equivalently, for large s,
\[
       a_-s+\log s-C
           \le R(s^{-1/p})
           \le a_-s+(1+m/2)\log s+C ,
\]
where the upper bound is attained within \(O(1)\) in the disk. Take the supremum after subtracting \((a_-+u)s\). The lower bound follows at \(s=1/u\), and the upper bound follows by optimizing over large s and using boundedness of R away from zero in its x argument by T60. This proves (4). The endpoint itself has infinite rate by the same lower estimate with \(u=0\). No asymptotic evaluation of a boundary density was used.

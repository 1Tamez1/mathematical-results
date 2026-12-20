# Note X2. Facet counts for selecting a stationary body and the optimal remaining area gain

## 1. Statements

Take a cube or regular simplex $`K`$ of inradius one centered at zero in dimension $`d=m+1\ge4`$, with unit facet normals $`E`$ and full symmetry group $`G`$. Write $`A(H)`$ for maximum generalized affine area $`\Omega`$ over all compact convex subsets of a convex body $`H`$, including thin sets with value zero. Let $`M`$ be stationary in $`K`$ as in Note [J1](J1-Stationary.md) (1). Put $`p=p_M,\ A_0=\Omega(M)`$. In the Note [J2](J2-Critical.md) chart use the fixed original wall, with
$$
 P(k)=P(k,0),\quad M(k)=\{P(k)\le1\},\quad
 \ell(P(k)-p)=k,\quad V(k)=\Omega(M(k)),\quad
                   W(t)=\max_{|k|\le t}(V(k)-A_0).
$$
Here $`k\in\mathbb R^{i+j}`$ with $`i`$ the positive index and $`j`$ the nullity on the full energy space. If $`i+j=0`$ put $`W=0`$. Use
$$
 \Phi(t)=
 \begin{cases}
  t^2&m=3,\\
  t^2/(1+\log^+(1/t))&m=4,\\
  t^{m/2}&m>4,
 \end{cases}
 \quad\Phi(0)=0,\qquad
 b_N=\inf\{A(H)-A_0:H\supseteq M,\ H\text{ a polytope with at most }N
                                      \text{ facets}\}.
$$
All gauges use degree-one homogeneity and the origin. No effectivity of the chart, constants or selecting lists is assumed.

**X1.** Some enclosing polytope has $`M`$ as its **unique global maximizer** if and only if both of the following hold.

* $`M`$ maximizes uniquely among all its own convex subsets.
* $`W(t)=O(\Phi(t))`$ as $`t\downarrow0`$.

When possible the selecting polytope can be chosen $`G`$-invariant, inside $`K`$ and arbitrarily close to $`M`$. Every intermediate wall by inclusion has the same unique optimizer. For $`m=3`$ the second test is automatic, and for $`m=4`$ it means $`i=0`$. For $`m>4`$ it only requires the Taylor polynomial of $`V`$ through degree $`\lceil m/2\rceil-1`$, in the sense that the same order test on this polynomial is equivalent. The first test is global.

**X2.** Suppose $`M`$ maximizes uniquely in itself. If the second test passes, $`b_N=0`$ for all sufficiently large $`N`$. Otherwise $`W(t)\sim c_*t^\nu`$ with $`c_*>0`$ and rational $`\nu\ge2`$. For all sufficiently large $`N`$ the following estimates hold, with positive constants independent of $`N`$.
$$
 \begin{array}{ll}
 m=4,\ \nu=2: &e^{-C N}\le b_N\le e^{-c N},\\[2pt]
 m>4,\ \nu<m/2: &c N^{-\nu/(m/2-\nu)}
                  \le b_N\le C N^{-\nu/(m/2-\nu)} .
 \end{array}                                                            \tag{1}
$$
The lower estimates hold without the self-maximality assumption. The upper estimates are realized as bounds by $`G`$-invariant polytopes inside $`K`$. In particular when $`i>0,\ m>4`$, the power of decay in this case is $`4/(m-4)`$.

Here are two quantitative results used in the proof. In all bounds $`c,C`$ can change from line to line.

**X3.** Suppose $`m\ge4,\ t>0`$ is sufficiently small, $`|l|,|k|\le t`$, and a polytope $`H\supseteq M(l)`$ has at most $`N`$ facets with $`N\Phi(t)\le c t^2`$, for a sufficiently small fixed $`c>0`$. Then
$$
                  A(H\cap K)\ \ge\ V(k)-C N\Phi(t).                      \tag{2}
$$
In particular if $`i>0`$, for every fixed $`C_0,C_1>0`$ there is $`c'>0`$ such that any polytope containing some $`M(l)`$, $`|l|\le C_0 t`$, with $`A(H\cap K)\le A_0+C_1t^2`$ must have at least $`c't^2/\Phi(t)`$ facets for small $`t`$. This last statement includes $`m=3`$ with the trivial constant count.

**X4.** For small $`\delta>0`$ choose a maximal $`\delta`$-separated set on the sphere and close it under $`G`$, obtaining a $`\delta`$-net $`Z_\delta`$ with bounded overlap of radius-$`\delta`$ balls and cardinality at most $`C\delta^{-m}`$. Put $`Y_z=\nabla_{\mathbb R^d}p(z)`$ and
$$
               H_\delta=K\cap\{X:Y_z\cdot X\le1,\ z\in Z_\delta\}.
$$
If $`M`$ maximizes uniquely in itself and a global optimizer in $`H_\delta`$ differs from $`M`$, its gauge $`q`$ and $`t=|\ell(q-p)|`$ satisfy, uniformly as $`\delta\downarrow0`$,
$$
        0<t=o(1),\qquad
        c\delta^{-m}\Phi(t)\le V(\ell(q-p))-J(q)\le W(t),\qquad
                         J(q)=\Omega(\{q\le1\}).                           \tag{3}
$$
The use of the original supporting planes of $`M`$ in these nets will also allow small changes of their offsets.

These tests do not exhibit a stationary body with positive index, failure of either test, or a tie. They concern arbitrary global competitors even when all walls chosen for the upper bounds have the original symmetries.

## 2. Analytic comparison and weighted estimates

Set $`a=m^2/2,\ \beta=1/(m+2),\ A_q=\nabla^2_S q+q I,\ F(A)=(\det A)^\beta`$. Use ordinary spherical area $`d\omega`$. Then $`J(q)=\int q^{-m}F((A_q)_{\rm ac})\,d\omega`$. By Note [J2](J2-Critical.md) J1–2 and §§3–4 and the expansion Note [M1](M1-Moving.md) (1) at the fixed wall, all $`P(k)`$ are feasible in $`K`$, invariant, and the contact rays are fixed by the stabilizers at $`n\in E`$. In the chart $`n+x,\ x\perp n,\ r=|x|`$ one has
$$
 \begin{split}
 P(k)_c&=1+C(k)r^a+r^{a+1/2} V_{k,n},\\
 |D_x^j(P(k)_c-P(l)_c)|&\le C|k-l|r^{a-j}\quad(0\le j\le2),\\
             D_x^2P(k)_c&\asymp r^{a-2} I .
 \end{split}                                                            \tag{4}
$$
Indeed the stabilizer acts irreducibly and the positive leading matrix is scalar. The remainders in cylinder coordinates are analytic in the parameters in Sobolev order greater than $`m/2+6`$, giving the estimates by embedding. Use $`r=1`$ and the corresponding smooth bounds, with positive definite Hessian in a local affine chart, on buffered compact free sets. The multipliers satisfy
$$
        DJ(P(k))[w]=\nabla V(k)\cdot\ell(w)-\sum_n c_n(k)w(n),\qquad
                         |\nabla V(k)|\le C|k|,                            \tag{5}
$$
with smooth densities in $`\ell`$ and $`c_n(k)>0`$. The formula applies to $`C^2`$ tests.

For any feasible $`q`$ near $`p`$ put $`k=\ell(q-p),\ w=q-P(k),\ D=V(k)-J(q)`$. The following estimates hold without assuming that $`p`$ is a maximizer:
$$
 \|w\|_{H^1}^2\le C D,\qquad
                 \Delta_S w=B\,d\omega+\mu,\quad
          \|B\|_2\le C\sqrt D,\qquad \|\mu\|_{\rm TV}\le C D.              \tag{6}
$$
The first is Note [J2](J2-Critical.md) (2). For the second, the tangent-gap estimate Note [U1](U1-StabilityAll.md) (6)–(7) applies to $`P(k)`$ by (4) and (5) with $`\ell(w)=0`$, before using any sign of the original Hessian. Thus for smooth $`q`$ with $`A_q>0`$,
$$
 \int F(A_{P(k)})\min(|X|^2,|X|)\le C(D+\|w\|_2^2)\le C'D,\qquad
                X=A_{P(k)}^{-1/2}A_w A_{P(k)}^{-1/2}.
$$
The pieces $`|X|\le1,\ |X|>1`$ give $`L^2,L^1`$ bounds on $`A_w`$ with weights $`r^{4-m-a},r^{2-m}`$ respectively by (4) and $`F(A_{P(k)})\asymp r^{a-m}`$. Both weights are bounded below. Take the trace and subtract $`mw`$. For rough gauges use the smooth approximations from above of Note [J2](J2-Critical.md) §5 with convergence of areas, matched parameters and uniform convergence. Weak compactness in $`L^2`$ and weak star compactness for measures give (6).

## 3. From finitely many inequalities to a sign estimate

We give details for subsequent use. Let $`w`$ satisfy (6), and let $`g`$ be $`C^2`$ with $`\|g\|_{C^2}\le C s`$. Suppose $`f=w+g`$ is Lipschitz with spherical Hessian bounded below by $`-C I`$ in distributions, and $`f(z)\ge-b`$ on $`Z_\delta`$, $`b\ge0`$. For $`0<r\le\delta`$ one has
$$
 \int f_-\,d\omega\le C\left[
 b+r^2+\delta(s+\sqrt D)
    +\delta^{m/2}L_m(r,\delta)\sqrt D+\delta^m r^{2-m}D\right],            \tag{7}
$$
where $`L_3=\delta^{1/2},\ L_4=(1+\log(\delta/r))^{1/2},\
L_m=r^{2-m/2}`$ for $`m>4`$.

In fact the mean on the radius-$`r`$ ball about a site is at least $`-b-Cr^2`$ by the lower Hessian bound. One may smooth by rotations first and integrate the two opposite radial geodesics, passing by uniform convergence. For $`g`$ the radius-$`r`$ and radius-$`\delta`$ means differ by at most $`C s\delta^2`$. For $`w`$ their difference is the pairing of $`\Delta_S w`$ against a continuous radial function supported in the radius-$`\delta`$ ball, of supremum norm $`O(r^{2-m})`$ and $`L^2`$ norm $`O(L_m)`$. To see this solve the radial Poisson equation with source the difference of the two normalized ball indicators, value zero outside. The radial derivative at distance $`u\le\delta`$ is bounded by
$`C(\sin u)^{1-m}\min(1,(u/r)^m)`$ by one integration and vanishes at $`\delta`$ by the zero total source. Hence the function is $`O((r+u)^{2-m})`$, giving both bounds. Pairing is justified by smoothing the function by rotations and using uniform convergence and convergence of its Laplacian in $`L^1`$. On each radius-$`\delta`$ ball the integral of the negative part is controlled by its volume times the negative part of the mean plus $`C\delta\int|\nabla f|`$ on the ball by Poincaré. Now sum, using bounded overlap for the total variations and Cauchy–Schwarz over the sites for the $`L^2`$ terms. This proves (7). When $`r=\delta`$ the two last terms in (7) can be omitted.

For X4 the walls contain $`M`$ and converge to $`M`$ by density of the sites and compactness. Indeed all planes $`Y_z\cdot X\le1`$ as $`z`$ runs through the sphere cut out $`M`$. By self-uniqueness, every global optimizer in $`H_\delta`$ tends to $`M`$. Use compactness, upper semicontinuity of affine area and the trial $`M`$. Write $`q,k,w,D`$ as in §2 and set $`t=|k|`$. If $`t=0`$, (6) and $`J(q)\ge A_0`$ imply $`q=p`$. Otherwise $`t\to0`$ and $`0\le D\le W(t)\le Ct^2`$ by analyticity and stationarity.

Apply (7) with $`g=P(k)-p,\ s=t,\ f=q-p,\ b=0`$. Indeed the facets imply $`q(z)\ge Y_z\cdot z=p(z)`$. The Hessian lower bound follows from convexity and uniform bounds. We have
$$
                        \int f_-\,d\omega\ge c t.                         \tag{8}
$$
By Note [X1](X1-Transverse.md) (2) at $`p`$, the two $`L^2`$ sign fractions are bounded below since $`q\ne p`$ and $`J(q)\ge J(p)`$. Also $`\|f\|_2\ge c t`$ by the moment densities, and $`\|f/t\|_{H^1}\le C`$ by (6). Compactness in $`L^2`$ proves (8) by contradiction.

Choose $`r=\min(\delta,\gamma\sqrt t)`$ for small fixed $`\gamma>0`$. In (7) the terms through $`\delta(s+\sqrt D)`$ can be made smaller than half the lower bound (8). Thus $`r<\delta`$. If the term containing $`\sqrt D`$ in the remaining pair is at least $`c't`$, then $`D\ge c''\delta^{-m}\Phi(t)`$ by the displayed choices of $`L_m`$ and $`\delta\le1`$. If the last term is at least $`c't`$, use $`tr^{m-2}\asymp t^{m/2}\ge\Phi(t)`$ for small $`t`$. This proves (3).

## 4. Correcting a finite set of planes

We first give an elementary construction for $`m\ge4`$. In a fixed bounded Euclidean coordinate region, let $`x_1,\ldots,x_n`$ lie in a fixed compact subset of its interior. Fix constants $`B,L>0`$. There is a nonnegative smooth function $`b`$ supported in the region with the following properties for small $`t>0`$ and $`n\Phi(t)\le c t^2`$:
$$
 \begin{split}
 b&\ge Bt\quad\text{on all }B(x_i,L\sqrt t),\\
 \|b\|_\infty&\le Ct,\quad \|\nabla b\|_\infty\le C\sqrt t,\quad
                       \|D^2 b\|_\infty\le\epsilon,\\
 t\|b\|_1+\|b\|_{H^2}^2&\le C n\Phi(t).                                   \tag{9}
 \end{split}
$$
Here $`\epsilon>0`$ is any prescribed small constant, the other constants can depend on it, and there is no separation requirement. Take $`b=0`$ for $`n=0`$.

Set $`R=A\sqrt t`$ with $`A`$ fixed large, and $`D_0`$ greater than four times one plus the diameter of the region. Use the positive symmetric kernel
$$
 G_R(x,y)=
 \begin{cases}
 \log(D_0/\sqrt{|x-y|^2+R^2})&m=4,\\
 (|x-y|^2+R^2)^{(4-m)/2}&m>4 .
 \end{cases}
$$
Minimize $`\lambda^T G_R\lambda`$ on the probability simplex on the list, with the matrix evaluated at the sites. If the minimum is $`S`$, then $`S\ge G_R(x_1,x_1)/n>0`$ by nonnegative entries. Taking the derivative toward each vertex gives $`G_R\lambda\ge S`$ at all sites, with equality at all sites of positive weight. No convexity assumption on this minimization is needed. Write $`a_i=\lambda_i/S,\ U(x)=\sum a_iG_R(x,x_i)`$. Then
$$
 \sum a_i=1/S\le C_A n\Phi(t)/t^2,\quad U(x_i)\ge1,\qquad
                       \sum_i a_iU(x_i)=\sum_i a_i.
$$
At a point $`x`$ choose a nearest site $`x_j`$ of positive weight. For every other site of positive weight $`|x_j-x_i|\le2|x-x_i|`$, hence $`G_R(x,x_i)\le C G_R(x_j,x_i)`$, with $`C`$ independent of $`A`$ for $`R<1`$. This proves $`\|U\|_\infty\le C`$. Similarly on $`|x-x_j|\le L\sqrt t`$ for any listed site $`j`$, $`U(x)\ge c_0 U(x_j)`$ if $`A\ge 2L+1`$, with $`c_0>0`$ independent of $`A`$. Direct differentiation gives $`|D^j U|\le C R^{-j} U`$ for $`j=1,2`$, and $`\|U\|_1\le C\sum a_i`$.

We record also $`\|U\|_{H^2}^2\le C\sum a_i`$. All pair integrals for orders $`0,1,2`$ are bounded in absolute value by
$$
 C\int (|x-x_i|+R)^{2-m}(|x-x_j|+R)^{2-m}\,dx
                           \le C' G_R(x_i,x_j)
$$
on this region. Indeed for separation $`h\ge R`$, integrate on either radius-$`h/2`$ ball using one distance at least $`h/2`$, obtaining $`O(h^{4-m})`$. On the remaining part with distance to the first point at most $`2h`$ both distances are at least $`h/2`$, and further out integrate the radial power $`u^{3-m}`$ from $`2h`$ up to a fixed bound. For $`h<R`$ the regularized distances are comparable and the same radial estimate starts at scale $`R`$, with the inner ball contributing $`O(R^{4-m})`$. This proves the claimed logarithm or power. Sum with weights $`a_i a_j`$. Multiplying $`U`$ by $`C_Bt`$ and a fixed nonnegative cutoff equal to one on a neighborhood of the sites, choose $`C_B`$ large for coverage and then $`A`$ large for the Hessian bound. This proves (9).

## 5. Plane correction at all contact scales

Translate (9) to the gauges in (4). A facet of $`H`$ can be moved inward to support $`M(l)`$ since $`H`$ contains it. The resulting constraint on the gauge is comparison from below with the linear tangent function to $`P(l)`$ at a radial site $`y`$. If this is a contact in $`E`$, the constraint is already satisfied throughout the chart family by feasibility in $`K`$.

Cover the remaining sites by a compact free core in finitely many buffered affine charts and dyadic annuli near the poles. In a pole chart sites with $`R_0/2\le |y|\le R_0`$ use the scaled variable $`x/R_0`$ and larger annulus $`1/4<|x|/R_0<2`$. Assign each site once, using core charts of scale $`R_0=1`$. Both the enlarged annuli and the core collection have bounded overlap. The following two observations give uniform constants.

* A violation by $`P(k)`$ is possible only within distance $`L R_0\sqrt t`$ of the radial site in this chart, and needs correction of height at most $`B t R_0^a`$. On the core this follows by strict support separation and positive Hessian. At a pole, on a sufficiently large fixed small chart the tangent gap of $`P(l)`$ is bounded below by
$$
                    c(|x|+|y|)^{a-2}|x-y|^2 .
$$
This follows by integrating the Hessian in (4) on the segment. After dividing by $`(|x|+|y|)^{a-2}`$ the weighted integral of the power along the segment has a positive minimum by compactness, including segments through zero. The change to $`P(k)`$ is at most $`Ct|x|^a`$, so any violation has $`|x-y|\le C\sqrt t\,|x|`$, as required. Outside the fixed chart the tangent gaps are uniformly positive for sites close enough to the pole, by the unique contact of the limiting tangent. For the other sites use the core with a buffer.
* On an enlarged annulus, after subtracting the common linear tangent at the pole, multiplying heights by $`R_0^{-a}`$ and distances by $`R_0^{-1}`$, (4) gives uniform $`C^2`$ bounds and uniformly positive definite Hessian. Uniformly small $`C^2`$ corrections there preserve convexity after returning to the original coordinates and summing, by bounded overlap. Use degree-one extensions of the resulting chart corrections, equal to zero outside their buffers.

For the $`n`$ assigned sites per chart add $`R_0^a b(x/R_0)`$ by (9), with fixed sufficiently small $`\epsilon`$. All constants are uniform. The finite sum $`w`$ of these changes is nonnegative, vanishes near the poles for each finite list, and $`q=P(k)+w`$ is a gauge satisfying all the planes and the original wall. It gives a full-dimensional body, since the gauges remain uniformly bounded and bounded below. In passing from chart to sphere all factors from the fixed charts are smooth and bounded, with bounded inverses on the chosen patches.

By (5) and the $`L^1`$ bound in (9),
$$
                |DJ(P(k))[w]|\le Ct\|w\|_1\le C N\Phi(t).
$$
The quadratic remainder in area is bounded by the same last quantity. In fact along the segment to $`q`$, relative Hessian changes in the chart are uniformly small. Taylor expansion in the positive scalar gauge and the normalized positive definite Hessian bounds the absolute pointwise remainder in the chart integrand by
$$
 C R_0^{a-m}\left(w^2+R_0^{4-2a}|D^2 w|^2\right).
$$
Here one can use the affine-chart area formula of Note [B1](B1-AnalyticAll.md) §2, or its degree-one spherical transformation. At overlaps bound the square by a constant times the sum of squares. A summand contributes at most $`C R_0^a n\Phi(t)`$ after scaling and using (9). The core has the same estimate with scale one. This proves (2). If $`i>0`$, choose a unit vector $`e`$ with $`D^2V(0)[e,e]>0`$ and use (2) at scale $`u=L_0t,\ k=u e`$. Choose $`L_0>C_0`$ large enough for $`V(k)-A_0\ge c_1 u^2>2 C_1t^2`$. A facet count below a sufficiently small constant times $`t^2/\Phi(t)`$ contradicts the asserted upper cost, since $`u^2/\Phi(u)\asymp t^2/\Phi(t)`$. This proves X3.

## 6. Deducing the criterion and rates

A wall selecting $`M`$ uniquely forces self-uniqueness by inclusion. Assuming self-uniqueness, if $`W=O(\Phi)`$, (3) excludes every different maximizer for sufficiently small $`\delta`$. This proves sufficiency and all assertions about symmetry, proximity and intermediate walls. The Taylor criterion follows by the analytic remainder $`O(|k|^{\lceil m/2\rceil})`$, and when $`m=4`$ the absence of a positive eigenvalue leaves $`W=O(t^3)`$.

For necessity with $`m\ge4`$, apply X3 with $`l=0`$ and $`k`$ maximizing on the parameter ball. For a fixed number of facets the hypothesis holds for small enough $`t`$, and $`A(H)=A_0`$ implies $`W(t)\le C N\Phi(t)`$. For $`m=3`$ the criterion already follows from the quadratic upper bound.

For completeness $`W`$ is either identically zero near zero or $`W(t)\sim c_*t^\nu`$ there with positive $`c_*`$, rational $`\nu\ge2`$. On a small closed time interval its graph is compact subanalytic. Indeed the feasible set of values is the projection of a relatively compact semianalytic set, and excluding strictly better values uses the complement theorem and compact bounds. Continuity follows from continuity of $`V`$. Apply Bierstone–Milman Theorem 0.1 to this graph. If positive values occur arbitrarily close to zero, lift such a sequence and pass to a limit upstairs by properness. The product of time and value pulls back to a nonzero analytic germ, so a coordinate line with nonzero leading term gives an analytic arc on the graph with positive time and value. The leading orders of the two coordinates on that line yield the claimed power and coefficient, since time is strictly increasing for small positive arguments. The analytic quadratic bound gives $`\nu\ge2`$.

Take $`\delta=C_0 N^{-1/m}`$ with $`C_0`$ large enough that $`H_\delta`$ has at most $`N`$ facets for large $`N`$. If the second test fails and $`m>4`$, (3) implies $`t\le C N^{-1/(m/2-\nu)}`$, giving the upper bound in (1). If $`m=4`$, (3) implies $`t\le C e^{-c N}`$. For the lower bounds use X3 at $`l=0`$ with the maximizing $`k`$ on the ball and take $`t=c_0 N^{-1/(m/2-\nu)}`$ with sufficiently small $`c_0>0`$ for $`m>4`$, or $`t=e^{-C_0 N}`$ with sufficiently large $`C_0`$ for $`m=4`$. This ensures both $`N\Phi(t)\le c t^2`$ and $`C N\Phi(t)\le W(t)/2`$ for the constants in (2). This proves (1).

## 7. Inputs and limits

* Note [X1](X1-Transverse.md), X2 at the base for (8).
* Note [J2](J2-Critical.md), analytic chart at all original stationary bodies and rough comparison.
* Note [M1](M1-Moving.md), fixed-contact specialization of (1)–(2) as transferred in Note [J2](J2-Critical.md).
* Note [U1](U1-StabilityAll.md), tangent gaps and approximation.
* Note [J1](J1-Stationary.md), original contact geometry.
* Note [V1](V1-SelectionAll.md), §§2–4 as antecedent for finite cuts at a maximizer. Its maximality hypothesis is not imposed here.
* Note [B1](B1-AnalyticAll.md), §2 for the local area formula.
* Note [M2](M2-Measurements.md), §5 for the graph method.
* [Bierstone and Milman, Semianalytic and subanalytic sets, Publ. Math. IHÉS 67 (1988)](https://www.numdam.org/item/10.1007/BF02699126.pdf). Definition 3.1, Theorems 3.10 and 0.1. The proof in §6 uses the closed compact graph and the proper map, as in the parameter branch method of Note [M2](M2-Measurements.md) §5.

At the boundary value $`\nu=m/2`$ in $`m>4`$ the test passes. In $`m=4`$ a quadratic gain fails it because of the logarithm. A count of planes without the self-uniqueness test cannot by itself guarantee selection of $`M`$. The kernel in §4 is only a comparison construction, with no assertion of a sharp leading constant in (1).

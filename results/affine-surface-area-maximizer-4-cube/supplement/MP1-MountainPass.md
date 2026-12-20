# Note MP1. A mountain-pass alternative for enclosed affine area

## 1. Statements

Put $`m=d-1\ge2,\ \beta=1/(m+2),\ \alpha=1-\beta,\ b=m\beta,\ k=db`$. Fix a compact convex body $`K`$ with interior in $`\mathbb R^d`$, and use the Hausdorff space $`{\cal X}`$ of nonempty compact convex subsets. We study
$$
       J(L)=\Omega(L)+\int_L f(x)\,dx,\qquad
       \Omega(L)=\int_{\partial L}\kappa_L^\beta\,dS ,
$$
using a.e. generalized curvature and zero value on thin sets. The real density $`f`$ is smooth on a neighborhood of $`K`$ and may vanish identically. All extrema and paths are relative to $`{\cal X}`$ unless specified otherwise. Say $`M`$ is stationary for $`J`$ in $`K`$ if it has interior and
$$
            \limsup_{L\to M,\ L\ne M}
                    \frac{J(L)-J(M)}{d_H(L,M)}\le0 .                          \tag{1}
$$
For $`f=0`$ these are exactly the stationary bodies of [AF3, F7](AF3-FlowStationarity.md), characterized by concave affine normal flow arrival time and pressure carried by the contact normals.

For $`X,Y\in{\cal X}`$ define
$$
           c(X,Y)=\sup_{\gamma:X\leadsto Y}\ \inf_{t\in[0,1]} J(\gamma(t))
$$
using continuous paths. We do not assume continuity of $`J`$.

**M1.** Suppose $`c=c(X,Y)>0`$ and $`J(X)>c`$. If either $`J(Y)>c`$, or $`J(Y)=c`$ and $`Y`$ is a local maximum, there exists a stationary body $`L`$ with $`J(L)=c`$ which is **not a local maximum**. It is approached by bodies $`Z`$ joinable to $`X`$ by paths with infimum strictly greater than $`c`$. In fact $`c`$ is also the largest $`s`$ such that $`X,Y`$ belong to a common compact connected subset of $`\{J\ge s\}`$, under the same positive-level assumption on $`c`$.

**M2.** For $`f=0`$ the stationary bodies form a compact family with continuous area and uniform positive inradius. Write $`A=\max_{\cal X}\Omega>0`$. We have the following consequences.

* If the maximizing family is disconnected, two maximizers give a body $`L`$ stationary in $`K`$ which is not a local maximum and satisfies
$$
                           2^{1-k}A<\Omega(L)<A .                            \tag{2}
$$
* If all stationary bodies in $`K`$ are local maxima, all are global maximizers, the maximizing family is connected, and any two bodies of area above a positive level $`s`$ can be joined with infimum above $`s`$.
* If all stationary bodies are strict local maxima there is a unique stationary body. In the preceding connectedness conclusion it suffices for uniqueness that the stationary family be totally disconnected.

**M3.** A stationary body for general $`J`$ contained in $`\operatorname{int}K`$ is smooth with positive Gauss curvature and solves
$$
       \alpha T(n)=-f(X(n)),\qquad
       X(n)=\nabla\bar h(n),\quad
       T=\operatorname{tr}\big(B^{-1}H((\det B)^{-\beta})\big),\quad
       B=H(h),\quad H(h)=\nabla_S^2 h+hI                                   \tag{3}
$$
where $`h=h_L`$ is the support, with homogeneous extension $`\bar h`$. If it is not a local maximum, then at any interior origin $`o`$ at least one nonzero $`u\in H^2(\mathbb S^m)`$ has
$$
\begin{split}
 0\le {\cal Q}_{J,p}(u)
   ={}&\int p^{-m}F(A_p)\!
       \left[\frac{m(m+1)u^2}{p^2}
               -\frac{2m\beta u}{p}\operatorname{tr}C
               +\beta^2(\operatorname{tr}C)^2-\beta\operatorname{tr}(C^2)\right]\,d\omega\\
      &+\int p^{-d-2}
            [(d+1) f(X)+\nabla f(X)\cdot(X-o)]\,u^2\,d\omega .               \tag{4}
\end{split}
$$
Here $`p`$ is the spherical gauge of $`L-o`$, $`A_p=H(p)>0,\ F(A)=(\det A)^\beta,\ C=A_p^{-1/2}H(u)A_p^{-1/2}`$. In (4) the boundary point is $`X=o+z/p(z)`$ in radial direction $`z`$. The formula denotes the continuous quadratic extension of the smooth second variation.

These give a local sufficient test for uniqueness and a necessary instability test for interior mountain passes. No universal stability or uniqueness is assumed.

## 2. Interpolating nearby bodies

We use compactness of $`{\cal X}`$ and upper semicontinuity of $`J`$. For affine area the latter follows at bodies with interior from the radial formula and mollification argument of [RD1, §2](RD1-RadialDeterminant.md). At thin limits the area tends to zero by the affine scaling law and a box bound as in [WD1, §2](WD1-WallDerivative.md). The volume integral is continuous including at thin limits. In particular every positive superlevel $`{\cal X}_s=\{J\ge s\}`$ is compact with uniform positive inradius.

Take two bodies $`M,N`$ in $`K`$ with a common interior origin, with fixed concentric inner and outer ball bounds. Form $`L_t`$ by interpolating their gauges linearly, $`p_t=(1-t)p+tq`$ on the unit sphere. These gauges dominate the gauge of $`K`$, so the continuous path stays in $`K`$. For $`a=d_H(M,N)`$ small we have
$$
             J(L_t)\ge(1-t)J(M)+tJ(N)-C t(1-t)a^2                            \tag{5}
$$
with uniform constants given the ball bounds and a $`C^1`$ bound for $`f`$. The whole path lies within $`C a`$ of each endpoint by uniform gauge comparison.

Indeed $`\|p-q\|_\infty\le C a`$, and with $`f_p=F(H(p)_{\rm ac})`$ and similarly for the other gauges we have
$$
 f_{p_t}\ge(1-t)f_p+t f_q+c t(1-t)(\sqrt{f_p}-\sqrt{f_q})^2
$$
a.e., taking density matrices before determinants. Use the midpoint estimate in AF3 §2 and concavity on each half of the segment. In the radial formula $`\Omega(L_t)=\int p_t^{-m}f_{p_t}\,d\omega`$, Taylor expansion about $`p_t`$ gives a loss relative to the weighted sum of endpoint areas bounded above, before using that positive gap, by
$$
 C t(1-t)\int [a^2(f_p+f_q)+a |f_p-f_q|]\,d\omega .
$$
Absorb the last term by the gap and $`C' t(1-t)a^2\int(f_p+f_q)`$ using Cauchy-Schwarz or Young's inequality. The integrals are uniformly bounded. For the volume term integrate $`z'\mapsto (z')^{d-1}f(o+z'z)`$ along each ray up to $`1/p_t(z)`$. This yields an integrand with bounded second derivative in $`p_t(z)`$ on these ranges, giving (5).

For any fixed $`s>0`$ the estimate is uniform for sufficiently close pairs in $`{\cal X}_s`$, allowing the origin to vary. Use a center of an inball of the first body and retain half its radius by Hausdorff proximity. The same applies in a neighborhood of any given body with interior, regardless of the nearby values of $`J`$.

## 3. A connected set at the mountain-pass value

For $`c>0`$, take a sequence of positive $`s_i\uparrow c`$, strictly below $`c`$. Each compact $`{\cal X}_{s_i}`$ has a connected component containing $`X,Y`$, since a sufficiently high path joins them. These components are compact and nested. Their intersection is connected, contains $`X,Y`$, and lies in $`{\cal X}_c`$. Conversely, any connected set in $`{\cal X}_s`$ with $`s>0`$ joins each pair of its members by arbitrarily fine finite chains inside the set. Indeed the equivalence classes for a given step bound are relatively open. Interpolating the steps by (5) with uniform constants shows $`c(X,Y)\ge s`$ if the set contains $`X,Y`$. This proves the claimed connected-set description.

Write $`C`$ for the connected intersection just constructed, and $`U`$ for the set of bodies joinable to $`X`$ with path infimum **strictly** above $`c`$. Its closure is contained in $`{\cal X}_c`$. The set $`C\cap\overline U`$ contains $`X`$ but excludes $`Y`$: for $`J(Y)>c`$, every sufficiently close member of $`U`$ could be joined to $`Y`$ with infimum strictly greater than $`c`$, by (5). Indeed the excess at $`Y`$ absorbs the quadratic cost even if that at the other endpoint is arbitrarily small. For a local maximum at level $`c`$, no sequence from $`U`$ approaches $`Y`$.

Take a relative boundary point $`L`$ of $`C\cap\overline U`$ in $`C`$. It belongs to $`\overline U`$. There cannot be arbitrarily close $`Z`$, allowing also $`Z=L`$, with
$$
                          J(Z)>c+4C_0 d_H(Z,L)^2                            \tag{6}
$$
where $`C_0>0`$ bounds the constant in (5) near $`L`$. Indeed fix one such nearby $`Z`$. For all $`W\in{\cal X}_c`$ sufficiently close to $`L`$ we have $`J(Z)>c+C_0d_H(Z,W)^2`$. Taking $`W\in U`$ shows $`Z\in U`$ by (5). For any such $`W\in{\cal X}_c`$, along the interpolation from $`Z`$ to $`W`$ every truncated path ending before $`W`$ has infimum above $`c`$, again by (5). Thus $`W\in\overline U`$, contradicting the relative boundary property. This argument also handles $`Z=L`$. It follows that $`J(L)=c`$ and (1) holds. The approximation from $`U`$ precludes a local maximum. This proves M1.

## 4. Consequences for unperturbed walls

Suppose $`f=0`$. For any stationary $`M`$, [AF4, §2](AF4-RegularContacts.md) gives
$$
                         c_\nu/\alpha-K/d\subseteq M
$$
where $`c_\nu`$ is its affine-area centroid. Thus the inradius is at least that of $`K`$ divided by $`d`$. In any convergent sequence use a common interior origin for the tail. Closedness of $`{\cal S}`$, continuity of area and weak continuity of pressure by AF3 F7–8, and uniform support convergence preserve the stationary contact test. This proves the first assertion of M2.

The Minkowski interpolation $`(1-t)X+tY`$ has area at least
$$
                      (1-t)^k\Omega(X)+t^k\Omega(Y).                         \tag{7}
$$
Indeed use the normal formula for area with the determinant of the radii density, determinant-root concavity and superadditivity of the scalar $`k`$-th power on nonnegative numbers. Here $`k>1`$. For two stationary bodies the two a.e. determinants are positive. Then this bound can be strictly improved on any compact interval inside $`(0,1)`$: the integral of
$`((1-t)D_X^{1/m}+tD_Y^{1/m})^k`$
is continuous by domination and strictly larger than the right side there.

If the maximizing family is disconnected choose two maximizers on opposite sides of a separation. By (7) and the strict improvement their path value exceeds $`2^{1-k}A`$, because the scalar lower bound attains its minimum only at $`1/2`$. It is below $`A`$ by the connected-set description. M1 gives (2).

If every stationary body is a local maximum, a nonglobal local maximum $`Y`$ with positive area and a global $`X`$ would yield a contradiction by M1 and (7), whether or not $`c(X,Y)=\Omega(Y)`$. Every stationary body has positive area by AF3. Disconnected maximizers were just excluded under the given hypothesis. If two bodies have areas above $`s>0`$ but $`c(X,Y)\le s`$, (7) gives $`c(X,Y)>0`$ and M1 yields the same contradiction. Finally strict local maximality of all stationary bodies makes all maximizers isolated. Together with connectedness this forces a singleton, as does total disconnectedness in the stated situation. This proves M2.

## 5. Smoothness and a necessary second-order condition

Suppose $`L`$ is stationary for $`J`$ and contained in $`\operatorname{int}K`$. We explain the extension of [AF1, §2](AF1-AffineFlow.md), whose statement uses a local maximum. In any radial chart of a gauge based inside $`L`$, the replacements $`p+s(v-p)`$ there with $`s>0`$ small and $`v`$ convex equal to $`p`$ outside a bounded chart ball give bodies at Hausdorff distance $`O(s)`$, still inside $`K`$. Thus (1) gives the same nonpositive upper first derivative as maximality. This is the sole optimality input in deriving AF1 (1). Its frozen-weight concave inequality with the signed $`L^m`$ source holds for all the same tests and at all interior origins. The remainder of AF1 §2 uses that inequality and source bound in the approximation, interior determinant estimates, localization and bootstrap, so gives smoothness with positive curvature. Varying the smooth support with both signs is now feasible and gives (3).

At an interior origin the smooth gauge $`p`$ has $`A_p>0`$. The first derivative of $`J`$ in every smooth gauge direction vanishes by (1). The volume integrand along a ray in §2 has first derivative $`-p^{-d-1}f(X)`$ in $`p`$, and differentiating once more gives the volume part of (4). The area part follows from the matrix determinant derivative. The coefficients are smooth with $`A_p`$ uniformly positive definite, so the resulting quadratic form extends continuously on $`H^2`$.

For completeness, even if higher values near $`L`$ are attained only by rough bodies, a nonnegative direction in (4) follows by the following argument from [SC1, (S11)–(S13)](SC1-Stationary.md). Let $`q_j\to p`$ uniformly be the spherical gauges of such bodies with $`J(q_j)>J(p)`$, using gauges for the functional's arguments. Set $`v_j=q_j-p,\ t_j=\|v_j\|_2,\ E_j=H(v_j)_{\rm ac},\ A=A_p,\ w(p)=p^{-m}`$. Use the nonnegative tangent remainder
$$
 R_A(E)=F(A)+DF(A):E-F(A+E)\ge c\min(|E|^2,|E|)
                         \quad(A+E\ge0).
$$
The lower bound follows uniformly from negative definite Hessian near $`A`$, strict tangent inequality elsewhere, and sublinear growth at infinity with $`DF(A)>0`$. In expanding the area difference, include the full Hessian measure of $`v_j`$ in the linear term. This is legitimate by smoothing and distributional integration against smooth coefficients. It leaves a nonnegative cost in the deficit from the singular measure of $`H(q_j)`$, with coefficient $`w(p) DF(A)>0`$. The total linear term vanishes including the volume contribution. The remaining area terms in the deficit besides this cost are
$$
 \int \left[w(q_j)R_A(E_j)
 -(w(q_j)-w(p))DF(A):E_j
 -(w(q_j)-w(p)-w'(p)v_j)F(A)\right]\,d\omega .
$$
The remaining volume term is bounded in absolute value by $`C t_j^2`$. For $`|E_j|\le1`$ use Young's inequality on the cross term, and for $`|E_j|>1`$ use $`\|v_j\|_\infty\to0`$. Hence
$$
    \int\min(|E_j|^2,|E_j|)\,d\omega+\|H(q_j)^\perp\|_{\rm TV}=O(t_j^2).
$$
For $`u_j=v_j/t_j`$, $`H(u_j)`$ is a bounded $`L^2`$ density on $`|E_j|\le1`$ plus an $`O(t_j)`$ measure in variation. Integrate its trace against $`u_j`$. The latter measure costs $`O(\|v_j\|_\infty)=o(1)`$, and the former term is bounded by Cauchy-Schwarz. This integration by parts is valid by uniform and $`H^1`$ approximation of the individual Lipschitz functions. It gives bounded $`H^1`$ norms, so on a subsequence $`u_j\to u`$ strongly in $`L^2`$ with $`\|u\|_2=1`$. The densities converge weakly along a subsequence to $`H(u)`$ by distributional convergence, so $`u\in H^2`$.

After division of the deficit by $`t_j^2`$, retain the nonnegative determinant remainder on $`|E_j|\le\sqrt{t_j}`$. Its lower limit is at least $`-\tfrac12\int w(p)F''(A)[H(u),H(u)]\,d\omega`$ by uniform Taylor expansion and weak lower semicontinuity. Restricting the $`L^2`$ densities to this smaller set does not change their weak limit because the removed set has vanishing measure. The cross term converges by strong against weak $`L^2`$, with cost $`O(\|v_j\|_\infty)`$ on $`|E_j|>1`$. The scalar weight and volume terms converge by Taylor expansion and strong $`L^2`$. Thus $`0\ge\liminf (J(p)-J(q_j))/t_j^2\ge-{\cal Q}_{J,p}(u)/2`$, proving M3.

## 6. Checks and limits

The gauge path estimate uses the curvature-density midpoint gain to absorb the weight error. Mere upper semicontinuity need not yield this path property. At a sphere of radius one, a constant density $`f=-k`$ gives (3) since $`T=m`$. The volume Hessian in (4) is then $`-k(d+1)\int u^2\,d\omega`$, as also follows by differentiating $`p^{-d}/d`$. The use of (1) in the regularity argument needs an inactive wall. M1 does not put its stationary body inside the wall's interior by itself. A connected family of global maximizers alone would not meet the disconnectedness hypothesis of (2).

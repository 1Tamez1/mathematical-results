# Note WD2. Pressure and finite volume moments for different enclosing walls

## 1. Statements

Put $`m=d-1\ge2,\ \beta=1/(m+2)`$. Use ordinary spherical area $`d\omega`$, and $`\Omega(L)=\int_{\partial L}\kappa_L^\beta\,dS`$ with a.e. generalized curvature on convex bodies, zero on thin compact convex sets. Let $`\mathcal S`$ consist of bodies with interior stationary in themselves in the sense of [AF3, F7](AF3-FlowStationarity.md), equivalently with concave affine normal flow arrival time. For $`M\in\mathcal S`$ write $`\lambda_M`$ for its nonnegative support pressure there, normalized as the derivative for variations of its support $`h_M`$. A body $`M\subseteq K`$ with interior is stationary in $`K`$ if
$$
  \limsup_{V\to M,\ V\subseteq K,\ V\ne M}
        \frac{\Omega(V)-\Omega(M)}{d_H(V,M)}\le0,
$$
equivalently $`M\in\mathcal S`$ with $`\lambda_M`$ carried by $`h_K=h_M`$. The limit uses the Hausdorff distance on nonempty compact convex sets. Write
$$
 \Theta_m(t)=
 \begin{cases}
 t^m & m>2,\\
 t^2/(1+\log^+(1/t))^2 & m=2
 \end{cases}
 \quad(t>0),\qquad \Theta_m(0)=0,\qquad
 \|\sigma\|_{-2}=\sup_{\|\phi\|_{C^2}\le1}|\sigma(\phi)|.
$$
For a degree $`N`$ let $`\mu(M)=(\int_M x^\gamma\,dx)_{|\gamma|\le N}`$, including volume. Write $`\Delta(M,V)=|M\triangle V|`$.

Fix $`0<r<R`$. Constants below depend only on $`m,r,R`$ unless otherwise specified. There is a finite degree $`N`$ with the following conclusions.

**W6.** If $`M\in\mathcal S`$ has inradius at least $`r`$ and $`M,V\subseteq R\mathbb B`$, then for every nonempty compact convex $`V`$,
$$
\begin{split}
 \Omega(V)-\Omega(M)-\lambda_M(h_V-h_M)
 &\le C|\mu(V)-\mu(M)|^2\\
 &\quad-c\big(\Delta(M,V)^2+\Theta_m(d_H(V,M))\big).
\end{split}                                                                \tag{1}
$$
If also $`V\in\mathcal S`$ with inradius at least $`r`$, one may include $`-c\|\lambda_V-\lambda_M\|_{-2}^2`$ on the right. No common wall or nesting is required. In both versions one can also include $`-D\|q-p\|_2^2`$ for sufficiently nearby bodies with spherical gauges $`q,p`$ of $`V,M`$ about any center of an $`r`$-ball in $`M`$, for any prescribed $`D>0`$, allowing the degree, constants and threshold to depend on $`D`$.

**W7.** Let $`K,K'\subseteq R\mathbb B`$ have inradii at least $`dr`$, and let $`M,V`$ be stationary in $`K,K'`$, respectively. Put
$$
   \delta=h_{K'}-h_K,\quad a=\|\delta\|_\infty,\quad
   \ell=\begin{cases}
      \min(\sqrt a,\|\delta\|_{C^2}) &\delta\in C^2,\\
      \sqrt a &\text{otherwise},
   \end{cases}
      \qquad t=|\mu(V)-\mu(M)|+\ell .
$$
Then
$$
\begin{split}
 \Delta(M,V)+\sqrt{\Theta_m(d_H(M,V))}+\|\lambda_V-\lambda_M\|_{-2}
            &\le C t,\\
 |\Omega(V)-\Omega(M)-\lambda_M(\delta)|
       +\lambda_M(h_{K'}-h_V)+\lambda_V(h_K-h_M)&\le C t^2 .                \tag{2}
\end{split}
$$
For nearby $`M,V`$ the gauges as in W6 satisfy $`\|q-p\|_2\le C t`$ as well.

**W8.** In a fixed wall the pressure on the whole stationary family is a Lipschitz function of the volume moments in the norm $`\|\cdot\|_{-2}`$. For unperturbed affine area one may take a dimension-only degree $`N_d`$ in this last statement with a wall-dependent constant. In particular with $`D_d=\binom{N_d+d}{d}`$ each pressure image, including the image restricted to global maximizers, is a Lipschitz image of a bounded subset of $`\mathbb R^{D_d}`$.

The moments are ordinary physical volume moments. The estimates give no converse from equal pressure to equal moments and no general uniqueness assertion.

## 2. A comparison without a common wall

We give details about the first-order term retained in [MP5, §§3–4](MP5-VolumeMoments.md) and [RD2, §§5–6](RD2-InverseDensity.md). Fix an $`r`$-ball center $`o`$ in $`M`$ and work temporarily with $`o`$ as zero. For $`d_H(M,V)`$ sufficiently small we have common ball bounds. Use the homogeneous gauges $`P,Q`$ with spherical restrictions $`p,q`$. Put $`H(p)=\nabla^2_Sp+pI,\ F_p=(\det H(p)_{\rm ac})^\beta`$, so $`\Omega(M)=\int p^{-m}F_p\,d\omega`$. For any smooth positively curved $`M_i\in\mathcal S`$ with uniform bounds as here, let $`p_i`$ be its spherical gauge. For smooth positively curved $`V`$ the first derivative at $`p_i`$ in direction $`v=q-p_i`$ satisfies
$$
   D\Omega_{p_i}[v]
      =-\int h_{M_i}(n)\big(Q(x_i(n))-1\big)\,d\lambda_{M_i}(n)
      \le \lambda_{M_i}(h_V-h_{M_i}),                                      \tag{3}
$$
with $`x_i(n)`$ its support point. Indeed the induced support velocity is the displayed integrand with its minus sign by radial differentiation. Since $`x_i/Q(x_i)\in V`$, the difference of the right side and the derivative is at least the integral of
$`h_{M_i}(Q(x_i)+1/Q(x_i)-2)\ge0`$.
The sign of $`q-p_i`$ is immaterial.

Set $`A_i=H(p_i)`$,
$$
     C_v=A_i^{-1/2}H(v)A_i^{-1/2},\qquad
     I_i(v)=\int F_{p_i}\min\big(\|C_v\|_{\rm F}^2,\|C_v\|_{\rm F}\big)\,d\omega .
$$
The lower affine mean curvature bound required in [MP3, M7–8](MP3-CompactDirections.md) is available with zero lower bound for these smooth bodies. In particular $`F_{p_i}\le C`$. By MP5 (8)–(9) before bounding the first derivative, and (3),
$$
 \Omega(V)-\Omega(M_i)-\lambda_{M_i}(h_V-h_{M_i})
                          \le C\|v\|_2^2-c I_i(v).                         \tag{4}
$$
Indeed the determinant tangent remainder controls both the integrand of $`I_i`$ and $`(\sqrt{F_q}-\sqrt{F_{p_i}})^2`$; the latter bound absorbs the mixed term from the varying power of the gauge, costing $`C\int F_{p_i}v^2\,d\omega`$. This only uses small $`\|v\|_\infty`$.

Take the fixed fractional exponent $`s=\beta/2`$, with seminorm $`[\,\cdot\,]_s`$ as in MP3 (4). The estimates MP5 (10) and RD2 (14) give
$$
       [v]_s^2+\Theta_m(d_H(M_i,V))\le C(\|v\|_2^2+I_i(v)).
$$
They concern the smooth gauge pair with the above ball, curvature and Lipschitz bounds, independently of any wall. In RD2 use the uniform Lipschitz bound on $`v/p_i`$ and comparability of its sup norm with the distance. Combine with (4). Now take $`M_i`$ to be the inward affine normal flow of $`M`$ at positive times tending to zero. The smooth positive-curvature property, $`T_i>0`$, convergence with areas and weak pressure convergence hold by [AF1, F2](AF1-AffineFlow.md) and AF3 F7–8. Here $`T_i`$ is the support affine mean curvature expression of MP3 (1). Thus
$$
 \Omega(V)-\Omega(M)-\lambda_M(h_V-h_M)
     \le C\|q-p\|_2^2-c\big([q-p]_s^2+\Theta_m(d_H(M,V))\big).              \tag{5}
$$
For arbitrary nearby $`V`$ use the inward smoothing of its gauge as in MP5 §3, preserving area in the limit. The supports converge uniformly and the fractional seminorm is lower semicontinuous. This proves (5) with no smoothness assumption. Pressure evaluations on support differences are independent of the translation by $`o`$.

Apply MP5 §4 to (5). Explicitly the partition and polynomial approximation there give, for each fixed $`\eta>0`$ and some finite degree with constant $`C_\eta`$,
$$
  \|q-p\|_2^2\le\eta\big([q-p]_s^2+\|q-p\|_2^2\big)
                                  +C_\eta|\mu(V)-\mu(M)|^2.
$$
Only radial integration on a common annulus and polynomial approximation of angular cell averages on that annulus are used, so this holds for the present pairs uniformly in $`o`$. Also $`\Delta(M,V)\le C\|q-p\|_2`$. Add the desired gauge norm and a multiple of the squared volume difference to the left of (5), and then use small enough $`\eta`$ for absorption. This proves (1) with the extra gauge term. For distant pairs, compactness and polynomial separation as in MP5 §5 give a positive uniform lower bound on the separation by some finite list of moments. All terms to be bounded are uniformly bounded, including pressure masses by AF3 F7 and the ball bounds. Increasing the degree and constant handles these pairs as well.

## 3. Controlling the difference of pressures

Assume $`V\in\mathcal S`$ also with inradius at least $`r`$. For $`\|\phi\|_{C^2}\le1`$ and sufficiently small signed $`b`$, take
$$
             L_b=\bigcap_{n\in\mathbb S^m}
                 \{x:n\cdot x\le h_V(n)+b\phi(n)\}.
$$
It has Hausdorff distance $`O(|b|)`$ from $`V`$ by comparison with homotheties about an inball center in $`V`$, so its moments differ by $`O(|b|)`$ for any fixed degree. We have
$$
             \Omega(L_b)\ge\Omega(V)+b\lambda_V(\phi)-C b^2
$$
by AF3 §5, which extends [WD1, (3)](WD1-WallDerivative.md) to all of $`\mathcal S`$. On the other hand (1) already proved for the pair $`M,L_b`$, with a slightly enlarged outer radius, and $`h_{L_b}\le h_V+b\phi`$, give
$$
 \Omega(L_b)\le\Omega(M)+\lambda_M(h_V-h_M)+b\lambda_M(\phi)
                                  +C|\mu(V)-\mu(M)|^2+C b^2 .
$$
Choose the degrees for both inequalities (1) before taking their maximum, so the constants for the moment variation use a fixed finite degree. By the uniform pressure mass bound, $`b=\epsilon(\lambda_V-\lambda_M)(\phi)`$ is allowed for small fixed $`\epsilon>0`$. Subtracting and absorbing the squared term then taking the supremum yields
$$
 \Omega(V)-\Omega(M)-\lambda_M(h_V-h_M)
                     \le C|\mu(V)-\mu(M)|^2-c\|\lambda_V-\lambda_M\|_{-2}^2.
$$
Averaging with the previous (1), with twice any desired gauge coefficient, proves W6.

## 4. Stationarity in moving walls

By [MP1, §4](MP1-MountainPass.md) the inradii of $`M,V`$ in W7 are at least $`r`$. Contact gives the exact equality
$$
        \lambda_M(h_V-h_M)=\lambda_M(\delta)-\lambda_M(h_{K'}-h_V).
$$
Using this in (1) and the analogous equality in the other order, then summing, gives for some fixed $`c>0`$
$$
\begin{split}
 &c\big(\Delta(M,V)^2+\Theta_m(d_H(M,V))+\|\lambda_V-\lambda_M\|_{-2}^2\big)\\
 &\qquad+\lambda_M(h_{K'}-h_V)+\lambda_V(h_K-h_M)\\
 &\hspace{35mm}\le C|\mu(V)-\mu(M)|^2+(\lambda_M-\lambda_V)(\delta).
\end{split}
$$
For nearby pairs one may keep $`\|q-p\|_2^2`$ on the left from the first inequality. The last term on the right is bounded by $`C a`$ using the pressure masses. For $`\delta\in C^2`$ it is also bounded by
$`\tfrac c2\|\lambda_V-\lambda_M\|_{-2}^2+C'\|\delta\|_{C^2}^2`$.
Use the better estimate. This proves the first line of (2) and the bound on both contact costs since they are nonnegative. Now
$`|(\lambda_M-\lambda_V)(\delta)|\le C t^2`$
by the same estimates. The two individual comparisons give the absolute area remainder of (2).

For a fixed wall $`\ell=0`$. Normalize it by an invertible affine map into the radius-$`d`$ ball while containing the unit ball, and use $`R=d+1,\ r=1/d`$. This gives a dimension-only degree. Pullback on polynomials of degree at most this degree is invertible, so moment-difference norms are comparable with constants depending on the map. For a linear part $`L`$ of the affine map, pressure evaluations transform by the factor $`|\det L|^{m/(m+2)}`$ and the corresponding linear change of support variation in homogeneous coordinates. Indeed the varied inequalities for $`M`$, after the affine change of variables, have variation
$`\widetilde\phi(n)=|L^t n|\phi(L^t n/|L^t n|)`$.
Differentiate using AF3 F7. The correspondence of tests is boundedly invertible in $`C^2`$, giving comparable pressure-difference norms. This proves W8.

## 5. Checks and limits

A translation of the body together with its wall leaves the pressure unchanged, and the wall term in (2) vanishes by the first moment of pressure. For concentric balls of nearby radii and walls equal to the bodies, $`\Omega`$ is proportional to the radius to the power $`m(1-\beta)`$ and the wall term recovers its ordinary linear variation. The improved wall error uses the $`C^2`$ norm of the **difference** of supports. No smoothness of either individual wall is used. The result is a first-order estimate with quadratic error, and does not assert an exact second-order expansion for arbitrary pairs.

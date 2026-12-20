# Note AF2. Pressure at time zero and the motion of flat contacts

## 1. Statements

Put $`m=d-1\ge2,\ \beta=1/(m+2),\ \alpha=1-\beta,\ b=m\beta,\ k=m\alpha`$. For any convex body $`M`$ write $`h_M`$ for the support and $`\Omega(M)=\int_{\partial M}\kappa_M^\beta\,dS`$ using a.e. generalized curvature. Write $`H(h)=\nabla^2_S h+h I`$. We use two classes of bodies:

* global optimizers, meaning maximizers of $`\Omega`$ among the nonempty compact convex subsets of some convex body (zero on thin sets),
* smooth positively curved bodies with $`T=\operatorname{tr}(B^{-1}H(s))\ge0`$, $`B=H(h_M),\ D=\det B,\ s=D^{-\beta}`$.

Call the union of the two classes $`{\cal C}`$. Write $`\lambda_M`$ for the nonnegative support pressure of [RL1, R2](RL1-RollingRadius.md) for a global optimizer and $`\alpha DT\,d\omega`$ in the smooth class, with $`d\omega`$ ordinary spherical area. The definitions agree on the overlap. In both classes $`\int h_M\,d\lambda_M=k\Omega(M)`$. In uniform estimates use bodies containing $`r\mathbb B`$ and contained in $`R\mathbb B`$ for fixed $`0<r<R`$, with constants allowed to depend on $`r,R,m`$.

**F4.** For $`M\in{\cal C}`$ and any convex body $`V`$, under these ball bounds,
$$
 \Omega(V)-\Omega(M)
    \le \lambda_M(h_V-h_M)+C d_H(M,V)^2.                                \tag{1}
$$
There are further nonnegative costs in (6). If $`M`$ is a global optimizer and $`N\in{\cal C}`$, for $`a=d_H(M,N)`$ small,
$$
 \|\lambda_M-\lambda_N\|_{(C^2)^*}\le C\sqrt a .
$$
This improves to $`Ca`$ when the two are global optimizers in a common wall. More precisely, writing
$$
           E(M,N)=\Omega(N)-\Omega(M)+\lambda_N(h_M-h_N),
$$
we have
$$
        \|\lambda_M-\lambda_N\|_{(C^2)^*}^2\le C(E(M,N)+C' a^2).            \tag{2}
$$
The right side is nonnegative by (1).

**F5.** Let $`M`$ be any global optimizer and $`M_t`$ its inward affine normal flow. Use $`h_t,D_t,s_t,T_t`$ as in [AF1, F2](AF1-AffineFlow.md), with $`D_0`$ the pointwise increasing limit of $`D_t`$ as $`t\downarrow0`$, $`s_0=D_0^{-\beta}`$ including zero at infinity. Write $`\lambda_t=\lambda_{M_t}`$, with $`\lambda_0=\lambda_M`$. Then
$$
\begin{gathered}
 \|\lambda_t-\lambda_0\|_{(C^2)^*}=o(\sqrt t),\qquad
 s_t\lambda_t\rightharpoonup s_0\lambda_0,\\
 \frac{D_0-D_t}{t}\,d\omega \rightharpoonup \lambda_0/\alpha,\qquad
 \frac{D_0^\alpha-D_t^\alpha}{t}\,d\omega \rightharpoonup s_0\lambda_0 .
                                                                         \tag{3}
\end{gathered}
$$
The arrows give weak convergence of finite measures. In particular with $`e(t)=\Omega(M)-\Omega(M_t)`$,
$$
                  e'(0+)=\lim_{t\downarrow0}e'(t)=\int s_0\,d\lambda_0 .
$$
For the normal-point lift $`\gamma`$ of [RD1, (1)](RD1-RadialDeterminant.md) at the chosen origin, for $`\gamma`$-almost every incident pair $`(n,x)`$,
$$
            \frac{s_0(n)}{h_M(n)}
             =\max_{v:\,v\cdot x=h_M(v)}\frac{s_0(v)}{h_M(v)}.            \tag{4}
$$
Here and throughout the directions are unit vectors.

**F6.** At every atom of $`\lambda_0`$, $`s_0=0`$. For $`m>2`$, more generally at every $`n`$, for small $`a>0`$,
$$
        s_0(n)^{m/2}\,\lambda_0(B_a(n))\le C a^{(m-2)/2}                  \tag{5}
$$
using spherical balls. If $`\ell=\lambda_0(\{n\})>0`$, then for sufficiently small $`t>0`$ depending also on $`\ell`$,
$$
       h_0(n)-h_t(n)\le C t^{m/2}/\ell,\qquad
       s_t(n)\le C t^{(m-2)/2}/\ell.
$$
At $`m=2`$ no positive power for the speed at an atom is asserted. For purely atomic pressure, $`e(t)=o(t)`$ in every dimension here. For finite support and $`m>2`$ one has
$$
          e'(t)=O_M(t^{(m-2)/(3m+2)}),\qquad
          e(t)=O_M(t^{1+(m-2)/(3m+2)}).
$$
No sharpness of these powers or uniqueness under a common pressure is claimed.

## 2. A uniform comparison at an optimizer or a smooth candidate

Let $`P,Q`$ be the homogeneous gauges of $`M,V`$, with spherical restrictions $`p,q`$. Put $`F(A)=(\det A)^\beta,\ f_q=F(H(q)_{\rm ac})`$, similarly for $`p`$. Let $`\gamma`$ be a positive lift of $`\lambda_M`$ to $`x\in M,\ n\cdot x=h_M(n)`$ as in RD1 (1). For a smooth candidate take its unique incident pairs. We claim in both cases
$$
 \mathcal I(Q):=\int[p^{-m}(f_q-f_p)-m p^{-m-1}(q-p)f_p]\,d\omega
             \le -\int h_M(n)(Q(x)-1)\,d\gamma .
$$
For actual optimizers this is RD1 (1). For the smooth class use the concave matrix supporting plane at $`H(p)>0`$ and count the full Hessian measure of $`q`$ in the linear term. This is an upper bound since the coefficient is positive definite. The right side results by the smooth gauge pressure formula [SC1, (S7)](SC1-Stationary.md) applied to $`q-p`$, allowed by rotation smoothing and weak convergence of the Hessians.

Apply the inequality to $`(P+Q)/2`$. As in RL1 (R5), the midpoint excess of $`F`$ is at least $`c_m(\sqrt{f_q}-\sqrt{f_p})^2`$. Indeed the determinant-root inequality bounds the midpoint below by the power mean of order $`1/b>1`$ of $`f_q,f_p`$. Its excess over the arithmetic mean dominates the square by homogeneity, Taylor expansion at equality and strictness elsewhere on the normalized pairs of sum one. Thus $`\mathcal I(Q)`$ is bounded by the same pressure term minus a positive multiple of
$`J=\int(\sqrt{f_q}-\sqrt{f_p})^2\,d\omega`$. By the radial area formula the difference $`\Omega(V)-\Omega(M)-\mathcal I(Q)`$ is at most $`C a^2+C a\sqrt J`$ for $`a=d_H(M,V)`$: Taylor expand the weight, use $`\|q-p\|_\infty\le C a`$, and bound $`\int|f_q-f_p|`$ by Cauchy-Schwarz and the common area bounds. Absorb the mixed term to obtain
$$
\begin{split}
 \Omega(V)-\Omega(M)\le{}&\lambda_M(h_V-h_M)+C a^2-cJ\\
      &-\int[h_V(n)-h_M(n)+h_M(n)(Q(x)-1)]\,d\gamma .                    \tag{6}
\end{split}
$$
The bracket is nonnegative since $`h_V(n)\ge h_M(n)/Q(x)`$ and $`Q(x)>0`$. This proves (1).

For a global optimizer $`M`$, let $`W_t`$ be the Wulff intersection with bounds $`h_M+t\psi`$, $`\|\psi\|_{C^2}\le1`$, $`t>0`$ small. By [WD1, (3)](WD1-WallDerivative.md),
$`\Omega(W_t)\ge\Omega(M)+t\lambda_M(\psi)-Ct^2`$. This follows there for all such $`M`$ with the fixed ball bounds by taking $`M`$ itself as wall. Also $`d_H(W_t,M)\le Ct`$ by support comparison with small dilations. Apply (1) at $`N`$ with $`V=W_t`$, using slightly larger ball bounds, positivity of $`\lambda_N`$ and $`h_{W_t}\le h_M+t\psi`$. This gives
$$
        t(\lambda_M-\lambda_N)(\psi)
                    \le E(M,N)+C' a^2+Ct^2.
$$
Here $`a=d_H(M,N)`$ and $`E(M,N)\le C a`$ by (1) and uniform pressure mass bounds. Choose $`C'`$ large enough for $`E+C'a^2\ge0`$ and take $`t=\sqrt{E+C'a^2}`$, or send $`t`$ to zero if this vanishes. Replacing $`\psi`$ by either sign proves (2). For joint optimizers the values agree and $`\lambda_N(h_M-h_N)\le0`$ by contact with the common wall, giving the improved bound.

## 3. Derivatives at the initial time

By AF1 the $`M_t`$ at positive times are in the smooth class. For small times the speeds $`s_t`$ are bounded above by the speed at any later fixed time. These bounds can be uniform under the stated ball bounds by the support concavity, comparison with shrinking inballs giving a common positive time interval, and bounded support displacements. In particular $`a=d_H(M,M_t)\le Ct`$. Now (2) gives convergence of $`\lambda_t`$ to $`\lambda_0`$ in the indicated dual norm initially with $`O(\sqrt t)`$, hence weak convergence by the mass bound and smooth approximation.

Put $`w_t=h_0-h_t`$. The evolution gives
$$
   \dot D_t\,d\omega=-\lambda_t/\alpha,\qquad
   \partial_t(D_t^\alpha)\,d\omega=-s_t\lambda_t,\qquad
   t s_0\le w_t\le t s_t ,
$$
using monotonicity of speed. Since $`D_t,D_t^\alpha`$ converge in $`L^1`$, integration down to zero is justified and gives the ordinary area assertion of (3). For any continuous $`\theta\ge0`$,
$$
   \limsup_{t\downarrow0}\int\theta s_t\,d\lambda_t
         \le\int\theta s_0\,d\lambda_0
$$
by using the continuous $`s_\epsilon`$ as an upper bound for $`t<\epsilon`$ and then taking $`\epsilon\downarrow0`$. To recover the lower bound on total mass apply (1) in both orders:
$$
    t\lambda_0(s_0)-Ct^2
       \le\lambda_0(w_t)-Ct^2
       \le e(t)
       \le\lambda_t(w_t)+Ct^2
       \le t\lambda_t(s_t)+Ct^2 .
$$
Consequently the weighted masses converge, proving weak convergence against all continuous tests. This gives both area derivative conclusions and, since $`E(M,M_t)=-e(t)+\lambda_t(w_t)=o(t)`$, the improved rate in (3).

In (6) with $`V=M_t`$ both nonnegative costs are now $`o(t)`$. For $`x\in\partial M`$, $`Q_t(x)=\max_v v\cdot x/h_t(v)`$ where $`Q_t`$ is the gauge of $`M_t`$. The limit of $`(Q_t(x)-1)/t`$ equals the maximum in (4). The lower bound follows by testing any incident direction. For the upper bound pass to a convergent subsequence of maximizing directions, which limits to an incident direction, and use $`w_t/t\le s_\epsilon`$ for $`t<\epsilon`$ before taking $`\epsilon\downarrow0`$. The quotient is uniformly bounded. Apply dominated convergence to the bracket in (6) after division by $`t`$ and use nonnegativity. This proves (4).

## 4. Cap and atom bounds

Fix a direction $`n`$, and a small height $`a>0`$. Write $`C_a=M\cap\{x:n\cdot x\ge h_M(n)-a\}`$, $`v_a=|C_a|`$, and take $`V`$ obtained by cutting off this cap (retaining the cutting plane). Then
$$
           a\lambda_0(B_{c a}(n))\le C v_a^b,\qquad
           h_0(n)-h_{\sigma}(n)\le a,\qquad
           \sigma=c_1 v_a^{2\beta},                                      \tag{7}
$$
for fixed positive constants, reducing $`a`$ to stay on the common time interval.

For the first bound the gauge $`Q`$ is the maximum of $`P`$ and a positive multiple of $`x\mapsto n\cdot x`$. On the patch changed by the cut $`f_q=0`$ a.e. and $`q/p-1\le C a`$. Elsewhere $`f_q=f_p`$ a.e. by locality. The changed patch contributes at most $`C v_a^b`$ to the original affine area. Indeed the exposed curved part of the cap is unchanged there, and every convex body of volume $`v`$ has affine area at most $`C_d v^b`$, by normalizing a maximal inscribed simplex, the affine scaling law and the area bound in a fixed ball. Thus $`-\mathcal I(Q)\le C v_a^b`$. The pressure inequality in §2 bounds $`\lambda_0(h_M-h_V)`$ by this quantity. Both supports are $`R`$-Lipschitz, so $`h_M-h_V\ge a/2`$ on $`B_{c a}(n)`$ for small dimensional and ball-dependent $`c>0`$.

For the second bound the cap contains an ellipsoid of volume at least $`c_d v_a`$ by the same simplex normalization. Its extinction time is at least $`2c_1 v_a^{2\beta}`$. Indeed the radius-one ball contracts in time $`1/(1+b)`$; a linear map $`A`$ multiplies the time scale by $`|\det A|^{2\beta}`$ by the support equation and affine covariance. Explicitly at a transformed normal $`n`$ the radius determinant is $`|\det A|^2|A^tn|^{-(m+2)}D(A^tn/|A^tn|)`$, by the surface Jacobian and angular change of variables, so the support equation has exactly this time scaling. The ellipsoid stays inside $`M_t`$ by comparison and remains in the cap. This proves (7).

It follows that $`s_0(n)\le a/\sigma`$. Combining with (7) gives (5) after rescaling the ball radius. More generally, if $`\ell=\lambda_0(\{n\})>0`$, then $`\sigma\ge c_2(a\ell)^{2/m}`$. Evaluating (7) at the height giving $`c_2(a\ell)^{2/m}=t`$ proves the stated displacement estimate. Since $`s_t(n)\le (h_0(n)-h_{2t}(n))/t`$, the speed estimate follows.

Suppose $`m>2`$, and let $`\theta=(m-2)/m`$. At any direction $`v`$ near this atom one has
$$
                s_t(v)\le C_\ell\big[t^{(m-2)/2}+|v-n|^\theta\big] .       \tag{8}
$$
Indeed use (7) with $`a=\max\{(2t/c_2)^{m/2}/\ell,|v-n|\}`$, so $`\sigma\ge2t`$. The displacement in direction $`v`$ at time $`\sigma`$ is at most $`a+2R|v-n|`$. Divide by $`\sigma-t`$ and use the speed monotonicity and $`\sigma\ge c_2(a\ell)^{2/m}`$. Thus (8) holds.

For a finite support $`Z`$ choose a smooth nonnegative test comparable to $`\operatorname{dist}(v,Z)^2`$, for instance $`\prod_{n\in Z}|v-n|^2`$. Write $`X=e'(t)`$. Estimate (2) with $`E(M,M_t)\le tX`$ gives
$$
       \int \operatorname{dist}(v,Z)^2\,d\lambda_t\le C_M(tX+t^2)^{1/2}.
$$
Using (8), the uniform speed and mass bounds, and Hölder gives $`X\le C_M[t^{(m-2)/2}+(tX+t^2)^{\theta/4}]`$. Hence $`X\le C'_M t^{\theta/(4-\theta)}`$, by absorption or separating the dominant term. This is the finite-support rate in F6. For arbitrary purely atomic pressure the qualitative conclusion of F6 follows from (3) and vanishing of $`s_0`$ at every atom. It remains to check this last property when $`m=2`$.

## 5. The borderline atom test on the two-dimensional normal chart

Work with $`m=2`$ and rotate $`n`$ to the vertical. Suppose $`s_0(n)>0`$. Then (7) gives $`v_a\le C_n a^2`$. We show $`\lambda_0(\{n\})=0`$.

In the normal chart $`Y=(y,1)`$, put $`n(y)=Y/|Y|`$, and place a hat on functions extended homogeneously of degree one and restricted to $`Y`$. The homogeneous Hessian formula gives
$$
 \det D^2\widehat h_t=|Y|^{-(m+2)}D_t(n(y)),\qquad
       \int\psi\,d\lambda_t=\alpha\int\widehat s_t U_t:D^2\widehat\psi\,dy,
       \quad U_t=\operatorname{cof}D^2\widehat h_t
$$
for smooth tests compactly supported in this chart, at positive times. Indeed the chart Hessian is the restriction to horizontal vectors of the homogeneous Hessian, which projects onto $`n(y)^\perp`$ and uses $`B_t/|Y|`$ there. The second identity follows by the same change in the normal first variation and $`d\omega=|Y|^{-d}dy`$.

On any fixed bounded patch choose $`C_*>1+\sup\widehat s_t`$ for the small times in use. For smooth compactly supported $`\zeta`$ use the test with $`\widehat\psi=\zeta^2/(C_*-\widehat s_t)`$. Since $`U_t`$ is divergence free, integrating once and using $`-2ab-b^2\le a^2`$ gives
$$
                  \int \zeta(y)^2\,d\lambda_t(n(y))
                      \le C\int U_t[\nabla\zeta,\nabla\zeta]\,dy .
$$
The left integral denotes use of the measure pulled back by the chart. The estimate follows because $`\psi(n(y))\ge c\zeta(y)^2`$. In dimension two the cofactor is linear, so $`U_t\,dy`$ converges locally weakly to the matrix measure $`U_0=\operatorname{cof}D^2\widehat h_0`$, using the full distributional Hessian. The estimate holds also at zero by (3).

Let $`P_a`$ be the horizontal projection of $`C_a`$. It contains a disk of radius $`c a`$, by contracting a top point toward the fixed inball. Moreover $`|P_a|\le C v_a/a\le C_n a`$. In fact for a fixed sufficiently small $`\delta>0`$, contract each point in the cap of height $`a/2`$ toward the inball by the fraction $`\delta a`$, obtaining vertical segments of length at least $`c a`$ in $`C_a`$ above the corresponding contracted horizontal coordinates. Thus $`v_a\ge c a|P_{a/2}|`$, and $`P_{a/2}`$ contains a half-sized homothet of $`P_a`$ by contraction toward a top point.

Take the centered symmetric set $`E_a=a(P_a-P_a)^\circ`$, where $`C^\circ=\{y:\sup_{x\in C}x\cdot y\le1\}`$. It stays in a fixed bounded patch and has area at least $`c_n a`$, by ellipsoid or simplex normalization of $`P_a`$. For any fixed top point $`x_*`$,
$$
             0\le \widehat h_0(y)-x_*\cdot Y\le a
                                  \qquad(y\in E_a/2).                       \tag{9}
$$
For points in the cap this follows by the definition. Any point below the cap joins $`x_*`$ along a segment crossing the cap base, where the $`Y`$-value relative to $`x_*`$ is strictly negative. It is still negative farther down that segment.

The diameters of $`E_a`$ tend to zero. Otherwise (9) and compactness give a nontrivial affine segment of $`\widehat h_0`$. This is impossible because its a.e. Hessian determinant is bounded below on the patch by the lower bound on $`D_0`$ in AF1. Here is the elementary two-dimensional argument. Subtract a supporting plane and arrange zero along a horizontal segment. On strips at height $`z>0`$ over an interior subsegment the function is between zero and $`Cz`$ by local Lipschitz regularity. Over a shorter fixed subsegment the integral of the a.e. horizontal second derivative is $`O(z)`$ for a.e. $`z`$, by convexity and the slope bounds. The determinant lower bound and Cauchy-Schwarz force the integral of the a.e. vertical second derivative over the same subsegment to be at least $`c/z`$. This contradicts local finiteness of the Hessian measure on integrating down to zero.

Choose linear maps $`A_a`$ with $`A_a\mathbb B^2\subset E_a/2\subset C A_a\mathbb B^2`$. Take a fixed smooth cutoff $`\zeta`$ supported in the unit disk, equal to one on the half disk, and put $`\zeta_a(y)=\zeta(A_a^{-1}y)`$. Then
$$
             \int U_0[\nabla\zeta_a,\nabla\zeta_a]
                       \le C\,a/|\det A_a|\le C_n .
$$
Indeed $`(\widehat h_0(A_a z)-x_*\cdot(A_a z,1))/a`$ is convex and bounded on the unit disk by (9), so its Hessian measure has bounded mass on the fixed support of the cutoff. The cofactor transformation for a linear change multiplies the energy by $`a/|\det A_a|`$, also for Hessian measures by smoothing or linearity. Choose a sequence of scales decreasing so fast that the gradient supports of the cutoffs are disjoint, possible by the diameter limit. Their first $`j`$ cutoffs averaged have value one at zero and energy $`O_n(1/j)`$. The estimate at time zero thus gives zero mass at $`n`$.

## 6. Limits and checks

For the unit ball one has $`s_0=1,\ D_0=1,\ \lambda_0=\alpha m\,d\omega`$, giving the two distinct factors in (3) directly. At an atom the ordinary area derivative retains that atom while the affine derivative gives it zero weight. The pointwise representative in AF1 is essential: changing a density on a null set is not legitimate in the product with the pressure. In dimension two the vanishing conclusion uses the cofactor capacity test, as (5) by itself would have exponent zero. No continuity of the initial speed, smoothness of the initial optimizer, or geometric classification of contact sets is required.

# Note U1. Sharp cost of breaking symmetry and power stability in cubes and simplices

## 1. Statements

Put $`m=d-1\ge3,\ a=m^2/2,\ h=a/2,\ \beta=1/(m+2)`$. Take a centered cube or regular simplex $`K`$ of inradius one. Denote by $`G`$ its full orthogonal symmetry group and by $`E`$ its set of unit facet normals. Write $`A`$ for the maximum generalized affine surface area among nonempty compact convex subsets $`L\subseteq K`$, $`\mathcal M`$ for all maximizers, and $`\Delta(L)=A-\Omega(L)`$ with zero area on thin sets. Define for $`t>0`$
$$
 \Phi_m(t)=
 \begin{cases}
 t^2 &m=3,\\
 t^2/(1+\log^+(1/t)) &m=4,\\
 t^{m/2} &m>4 ,
 \end{cases}
 \quad \Phi_m(0)=0,\qquad
                   S(L)=\max_{g\in G} d_H(L,gL) .
$$

**U1.** There is $`c>0`$ such that for every such $`L`$
$$
                            \Delta(L)\ge c\,\Phi_m(S(L)).                 \tag{1}
$$
The order is sharp even if all nonidentity symmetries must be broken. For every $`M\in\mathcal M`$ and all small $`t>0`$ there are feasible $`L_t`$ with
$$
  d_H(L_t,M)\asymp t,\qquad
  \min_{g\ne 1}d_H(L_t,gL_t)\asymp t,\qquad \Delta(L_t)\asymp\Phi_m(t).
$$
The same examples can keep all the invariant gauge moments in U2 equal to those of $`M`$.

**U2.** Fix any $`M\in\mathcal M`$ with gauge $`p`$. Use the invariant moments $`\ell`$, full energy kernel and comparison family $`p(k)`$ of Note [B1](B1-AnalyticAll.md) at $`p`$. For any feasible $`L`$ sufficiently close to $`M`$ put $`q=p_L,\ k=\ell(q-p)`$, $`P=p(k),\ w=q-P`$ and $`D=J(P)-J(q)`$, where $`J(q)=\Omega(L)`$. Then
$$
 D \ \ge\ c_M\left\{\Phi_m(\|w\|_\infty)+\|w\|_{H^1}^2
                                   +\sum_{n\in E} w(n)\right\}.          \tag{2}
$$
Here $`w(n)\ge0`$, and the area loss controls curvature in the following sense. With $`A_w=\nabla^2_S w+w I`$ in distributions, there is a decomposition $`A_w=B\,d\omega+\mu`$ into an absolutely continuous tensor and a finite tensor measure with
$$
             \int r^{4-m-a}|B|^2\,d\omega+
                           \int r^{2-m}\,d|\mu|\le C_M D .                \tag{3}
$$
The function $`r`$ is the distance to the nearest member of $`E`$ on small caps and is taken comparable to one on the remaining core. In particular at fixed nearby moments $`k`$, the reference $`p(k)`$ uniquely maximizes area in this neighborhood among **all** competitors with those moments, including nonsymmetric and nonsmooth ones.

**U3.** Locally the maximizing family is exactly the image under $`k\mapsto p(k)`$ of the zero set of the nonnegative real analytic function $`A-J(p(k))`$, with a Lipschitz inverse on its image. The compact family is locally connected with finitely many connected components. Either it is finite or it contains a nonconstant real analytic arc of global maximizers in the gauge spaces of Note [B1](B1-AnalyticAll.md). For some finite exponent $`\nu`$ and $`c'>0`$, globally
$$
                         \Delta(L)\ge c'\,d_H(L,\mathcal M)^\nu.           \tag{4}
$$
If all the energy kernels vanish, $`\mathcal M`$ is finite and one may use $`c'\Phi_m(d_H(L,\mathcal M))`$ on the right. No kernel-vanishing or uniqueness conclusion is asserted.

This extends the four-dimensional cube comparison in Note [S1](S1-Stability.md). The proof uses an unweighted $`L^2`$ normalization in all dimensions and a weighted estimate to exclude affine traces at each flat pole. After this step the Green estimate and free bumps of Note [SC1](SC1-Stationary.md) §6 give the Hausdorff orders, and paired perturbations preserve all invariant moments. The smooth uniformly elliptic reference assumption of Note [SC1](SC1-Stationary.md) and Note [QT1](QT1-SharpTails.md) is unavailable at the poles here.

## 2. Uniform comparison near a chosen maximizer

Write $`F(B)=(\det B)^\beta`$ and $`J(q)=\int q^{-m}F(A_q)\,d\omega`$. We use Note [B1](B1-AnalyticAll.md) with its full, unrestricted kernel $`L_0`$ of $`Q=J''(p)`$ and energy space $`\mathcal E`$ requiring $`r^{-h}v_c\in H^2(dt\,d\theta)`$ on each end, where $`v_c=v(n+x),\ t=-\log |x|,\ \theta=x/|x|`$ in degree-one chart coordinates. On compact charts the Euclidean Hessian of $`v_c`$ and $`A_v`$ differ by an invertible linear pullback and a positive scalar with bounded inverses. We use $`|x|`$ in place of $`r`$ on an end since they are comparable.

All nearby bodies contain a fixed inner ball and have a fixed outer bound. In particular the gauges are uniformly Lipschitz on the sphere and bounded above and away from zero. Gauge sup distance and Hausdorff distance are uniformly comparable there, by comparing inclusions up to an additive ball with inclusions up to dilation using the two ball bounds. By B1, for $`k`$ near zero, $`P=p(k)`$ is uniformly $`C^2`$, tends to $`p`$ there as $`k\to0`$, and
$$
 A_P\asymp r^{a-2} I,\qquad f=F(A_P)\asymp r^{a-m},\qquad
                      1\le P(n+x)\le 1+C|x|^a                           \tag{5}
$$
in small pole charts for the last bound. The first two bounds are global with the stated convention on the core. For $`C^2`$ test $`w`$ with $`\ell(w)=0`$, B1 (2) gives the linear variation $`-c(k)\sum w(n)`$ with $`c(k)>0`$ bounded below near zero.

First suppose $`q`$ is smooth with $`A_q>0`$. Put $`s=\|w\|_2,\ \eta=\|w\|_\infty`$, and, off the poles,
$$
 X=A_P^{-1/2}A_w A_P^{-1/2},\qquad
 \mathcal B=f+DF(A_P)[A_w]-F(A_q),\qquad
                           H=\int f\min(|X|^2,|X|).
$$
There is a universal positive lower bound $`\mathcal B\ge c f\min(|X|^2,|X|)`$ for fixed dimension. Divide by $`f`$ and use strict concavity of determinant to the power $`\beta`$ at $`I`$ on positive definite matrices, with strictly negative Hessian there as $`m\beta<1`$. On a singular nonnegative matrix the tangent is still strictly positive since $`1-m\beta>0`$. At infinity the tangent grows linearly while the determinant power grows at most as the power $`m\beta<1`$. These estimates and compactness give the bound.

For $`k=\ell(q-p)`$, an exact expansion is
$$
\begin{split}
 -D={}&-c(k)\sum w(n)+\int f(q^{-m}-P^{-m}+mP^{-m-1}w)\\
     &+\int(q^{-m}-P^{-m}) DF(A_P)[A_w]-\int q^{-m}\mathcal B .           \tag{6}
\end{split}
$$
The scalar integral is $`O(s^2)`$, as $`f`$ is bounded. The mixed integrand is controlled by $`C|w|f|X|`$. On $`|X|\le1`$ use Young's inequality, and on $`|X|>1`$ use $`\eta=o(1)`$, to absorb at most half the determinant gap up to $`O(s^2)`$. Thus
$$
                    D\ge c_0\big(\textstyle\sum w(n)+H\big)-C_0 s^2.       \tag{7}
$$
The following coercivity is the main step:
$$
                               D\ge c_1 s^2 .                             \tag{8}
$$

Suppose otherwise. Take feasible smooth $`q\to p`$ uniformly with $`s>0`$ and $`D\le o(s^2)`$, allowing negative losses at this stage. Then $`k\to0,\ \eta\to0,\ \ell(w)=0`$, and $`\sum w(n)+H\le C s^2`$. Put $`v=w/s`$, suppressing sequence indices. On the regions $`|X|\le1,\ |X|>1`$ write $`A_v=B_2+B_1`$ for the corresponding restrictions. Equations (5) and (7) give
$$
         \int r^{4-m-a}|B_2|^2\le C,\qquad
                          \int r^{2-m}|B_1|\le C s .                     \tag{9}
$$
Both weights are bounded below. Integration by parts with $`-\Delta_S v=m v-\operatorname{tr} A_v`$ gives $`\|\nabla v\|_2^2\le C(1+\|v\|_\infty s)\le C(1+\eta)`$, by $`\|v\|_2=1`$. Thus along a subsequence $`v\to v_*`$ strongly in $`L^2`$, weakly in $`H^1`$, with $`\|v_*\|_2=1,\ \ell(v_*)=0`$. The first tensor in (9) converges weakly along a subsequence in its weighted $`L^2`$ space to $`A_{v_*}`$, since the second tends to zero in $`L^1`$ and the distributional limit is determined. In particular $`v_*`$ is in $`H^2`$ on the core. We still have to prove $`v_*\in\mathcal E`$, which does not follow from the weighted Hessian bound alone.

## 3. Excluding affine terms at a pole

Work in one end chart using degree-one representatives and their Euclidean Hessians, omitting the chart subscript. For sufficiently small fixed $`R_0`$ take dyadic $`R_j=2^{-j}R_0`$ and overlapping $`U_j=\{R_j/4<|x|<R_j\}`$. Let $`a_j,b_j`$ be the respective means of $`v,\nabla v`$ on $`U_j`$. Write $`e_j`$ for the weighted $`L^2`$ norm of the transformed $`B_2`$ on $`U_j`$ with the weight from (9), and $`s d_j`$ for the weighted $`L^1`$ norm of the transformed $`B_1`$ there. Then $`\sum_j(e_j^2+d_j)\le C`$. By two applications of the $`L^1`$ Poincaré inequality on a fixed rescaled annulus,
$$
 \fint_{U_j}|v-a_j-b_j\cdot x|+R_j\fint_{U_j}|\nabla v-b_j|
                         \le C(R_j^h e_j+s d_j).                         \tag{10}
$$
Indeed the bound is $`C R_j^{2-m}\int_{U_j}|D^2v|`$, which gives the displayed powers by Cauchy–Schwarz on the first part of (9) and direct comparison on the second. The annuli are centered, so the two means implement the affine subtraction. On the common annulus of adjacent scales, equivalence of norms on affine functions gives
$$
 |a_j-a_{j+1}|+R_j|b_j-b_{j+1}|
             \le C\big(R_j^h(e_j+e_{j+1})+s(d_j+d_{j+1})\big).             \tag{11}
$$

For each member of the sequence $`a_j\to v(0)=w(n)/s=O(s)`$ as $`j\to\infty`$, by continuity and (7). Telescoping gives $`|a_j|\le C(R_j^h+s)`$. On $`U_j`$ feasibility and (5) imply $`v\ge- C R_j^a/s`$. The mean negative part of $`b_j\cdot x`$ equals a positive dimension-dependent constant times $`R_j|b_j|`$. Hence by (10)
$$
                     |b_j|\le C(R_j^{h-1}+s/R_j+R_j^{a-1}/s).            \tag{12}
$$
Take $`J`$ with $`R_J\asymp\sqrt s`$. All three terms tend to zero since $`a\ge9/2`$. For any fixed $`j`$, telescope (11) from $`j`$ to $`J`$ for small $`s`$ to get
$$
                     |b_j|\le |b_J|+ C(R_j^{h-1}+s/R_J).
$$
For fixed $`j`$ the means of values and derivatives converge to those of $`v_*`$ by strong $`L^2`$ and weak $`H^1`$ convergence in the chart. The limiting means $`a_j^*,b_j^*`$ are therefore $`O(R_j^h),O(R_j^{h-1})`$, respectively. In particular both tend to zero.

For summability put $`e_j^*=(\int_{U_j}|x|^{4-m-a}|D^2v_*|^2)^{1/2}`$, square summable by (9). The $`L^2`$ Poincaré estimate on the rescaled annulus now gives
$$
 \|v_*(R_j y)-a_j^*-R_j b_j^*\cdot y\|_{H^2(1/4<|y|<1)}
                              \le C R_j^h e_j^* .
$$
The same adjacent differences as in (11) are bounded by $`C R_j^h(e_j^*+e_{j+1}^*)`$. Telescoping to their zero limits shows that $`R_j^{-h}|a_j^*|,\ R_j^{1-h}|b_j^*|`$ are square summable by convolution with geometric sequences of ratios $`2^{-h},2^{1-h}`$. On each rescaled annulus the $`H^2`$ norms in Euclidean and cylinder coordinates are uniformly equivalent. Consequently $`r^{-h}v_*`$ is in $`H^2`$ on this end. This proves membership in $`\mathcal E`$ for every $`m`$ in the statement, without uniform convergence of the normalized competitors or any symmetry constraint on them.

## 4. Limiting quadratic form and curvature cost

Divide (6) by $`s^2`$ and discard its nonpositive pressure term. The scalar term tends to $`\frac12m(m+1)\int p^{-m-2}F(A_p)v_*^2`$ by Taylor expansion and strong $`L^2`$ convergence. On $`|X|>1`$ the mixed term divided by $`s^2`$ is $`O(\eta H/s^2)=o(1)`$. On the remaining set pair $`B_2`$ of (9) with
$$
                       \frac{q^{-m}-P^{-m}}{s}\, DF(A_P).
$$
This coefficient converges strongly in the dual weighted norm $`L^2(r^{m+a-4})`$ to $`-m p^{-m-1}v_* DF(A_p)`$. Indeed the squared weight-adjusted multiplier of $`v`$ is bounded by $`C r^{m+a-4}r^{4-2m}=C r^{a-m}`$, and the multipliers converge pointwise off the poles by (5) and convergence of $`P`$ in $`C^2`$. Use strong $`L^2`$ convergence of $`v`$ and dominated convergence applied to $`v_*`$. Thus the mixed limit is the corresponding cross term of $`\frac12 Q`$.

For the determinant gap one has
$$
       \liminf \int q^{-m}\mathcal B/s^2
             \ \ge\ -\tfrac12\int p^{-m}D^2 F(A_p)[A_{v_*},A_{v_*}] .
$$
On each fixed compact free region retain only $`|X|\le\epsilon`$ for fixed small $`\epsilon>0`$. The discarded normalized Hessian has $`L^1`$ norm $`O_\epsilon(s)`$ there by (7), so the retained Hessians still converge weakly in $`L^2`$ to $`A_{v_*}`$. Taylor's inequality for the gap at the identity bounds it below by its positive quadratic term times $`1-O(\epsilon)`$, using the strictly negative Hessian of $`F`$ there. Apply weak lower semicontinuity of the positive quadratic form and uniform coefficient convergence on the compact region. Then decrease $`\epsilon`$ to zero and exhaust the free part. The right integral is finite by §3.

Altogether $`0\le \limsup(-D/s^2)\le Q(v_*,v_*)/2\le0`$. Hence $`v_*\in L_0`$ by B1, impossible since $`\ell(v_*)=0`$ and $`\|v_*\|_2=1`$. This proves (8) on a neighborhood of $`p`$. Combining (7) and (8) gives
$$
                       s^2+\sum w(n)+H\le C D .                           \tag{13}
$$
The small and large parts of $`A_w`$ therefore satisfy (3) by the same weight calculation as (9), with constants independent of the competitor. Integration by parts with $`w`$ now gives $`\|\nabla w\|_2^2\le C(s^2+s\sqrt D+\eta D)\le C'D`$.

## 5. Rough competitors

We justify the same estimates for arbitrary gauges $`q`$ near $`p`$. Average their rotations with a smooth nonnegative approximate identity on $`SO(m+1)`$ supported within distance $`\epsilon`$ of the identity, and add $`C\epsilon|\cdot|`$ with a large fixed constant. By the uniform Lipschitz bound, these smooth gauges $`q_\epsilon`$ are at least $`q`$, hence feasible, and have $`A_{q_\epsilon}>0`$. They converge uniformly to $`q`$. The Hessians converge almost everywhere to the absolutely continuous density of $`A_q`$. Indeed in smooth frames $`A_q`$ is a finite tensor measure by convexity. Rotational smoothing averages it with kernels supported within distance $`O(\epsilon)`$ and bounded by $`C'\epsilon^{-m}`$ on the sphere, using the rotation submersion in local product coordinates and group kernels bounded by $`C''\epsilon^{-\dim SO(m+1)}`$. Frame changes from these rotations are $`I+O(\epsilon)`$ in smooth local frames. Differentiation of measures gives the assertion including zero density of the singular part almost everywhere. Thus Fatou gives $`J(q)\le\liminf J(q_\epsilon)`$.

The moments and reference gauges converge, so $`\limsup D_\epsilon\le D`$. Uniform convergence and weak lower semicontinuity give the value, pressure and $`H^1`$ estimates above. For (3), extract weak limits of the first part in its weighted $`L^2`$ space and weak star limits of the second as finite measures. These limits sum to $`A_w`$ distributionally. The weighted variation bound passes by truncating the weight continuously from below at its large values and then using monotone convergence. More explicitly take $`r`$ continuous and positive off $`E`$ with $`r=0`$ on $`E`$, so $`\min(r^{2-m},T)`$ extends continuously by $`T`$. The weighted variation is the increasing limit as $`T\to\infty`$. This proves (3), and also excludes any pole atom of $`\mu`$. No smoothness of the competitor was assumed in this passage.

## 6. Hausdorff orders and global comparison

We include the Green estimate of Note [SC1](SC1-Stationary.md) §6 applied after (3) and (13). On each great circle $`w''\ge-C`$ in distributions by convexity of $`q`$, boundedness and the $`C^2`$ bound on the reference. Comparing values at distances $`\sqrt\eta`$ in both directions gives $`\operatorname{Lip}(w)\le C\sqrt\eta`$ for small $`\eta>0`$. At a point of absolute maximum a ball of radius $`\rho=c_2\sqrt\eta`$, with $`c_2`$ sufficiently small, has one sign and $`|w|\ge\eta/2`$. The distribution $`\Delta_S w`$ splits by (3) and the $`L^2`$ bound into a function of $`L^2`$ norm $`O(\sqrt D)`$ and a measure of variation $`O(D)`$.

For clarity the zero-mean Green kernel of $`-\Delta_S`$ at distance $`R`$ satisfies
$$
 G_0'(R)=-\frac{\int_R^\pi(\sin u)^{m-1}\,du}
                      {|\mathbb S^m|(\sin R)^{m-1}},
$$
by radial integration with unit flux at zero. Average it against a smooth probability bump in the ball above with density bounded by $`C\rho^{-m}`$. The averaged kernel is bounded by $`C(R+\rho)^{2-m}`$, integrating directly within $`2\rho`$ and using the triangle inequality outside. Its $`L^2`$ norm is bounded by a constant for $`m=3`$, by $`C\sqrt{1+|\log\rho|}`$ for $`m=4`$, and by $`C\rho^{2-m/2}`$ for $`m>4`$, by radial integration. Test the distributional equation against this smooth averaged kernel. With the mean term bounded by $`C\sqrt D`$, this gives
$$
              \eta\le C\{\sqrt D(1+\|G_{\rm av}\|_2)+D\rho^{2-m}\}.
$$
Putting $`\rho=c_2\sqrt\eta`$ gives $`D\ge c_3\Phi_m(\eta)`$ in every case. The second term alone if dominant would give $`D\ge c_4\eta^{m/2}`$. This finishes (2). The reference $`P`$ is itself feasible with the given moments and belongs to the neighborhood for small $`k`$, proving the constrained uniqueness there.

Write $`M(k)`$ for its body. Since $`\Delta(L)\ge D`$ and $`M(k)`$ is invariant,
$$
                 S(L)\le 2d_H(L,M(k))\le C\eta .
$$
The function $`\Phi_m`$ is increasing and comparable under any fixed rescaling near zero. Hence (1) holds near $`M`$.

The maximizing family is compact by upper semicontinuity of affine area in a fixed compact wall. Locally it is exactly the image of the analytic zero set of $`\Psi(k)=A-J(p(k))`$: any nearby maximizer has $`\Psi(k)=0,\ D=0`$ so $`q=P`$, and every such zero gives a maximizer. For a neighborhood parametrization take a small parameter ball all of whose reference bodies lie in the comparison neighborhood, then intersect that neighborhood with the condition that the measured parameter belongs to this ball. The map and inverse are locally Lipschitz by B1 and the moment formulas. By the finite-dimensional semianalytic set results of Bierstone and Milman, Corollaries 2.7 and 2.11, the family is locally connected and has locally finite analytic stratifications in these parameters. Compactness gives finitely many components. If infinite, a nonisolated point has arbitrarily small relatively compact parameter neighborhoods meeting a positive-dimensional analytic stratum. A nonconstant analytic arc in such a stratum maps by B1 to the asserted arc of distinct global maximizers.

On a small closed parameter ball write $`Z`$ for its compact zero set, containing zero. By Bierstone and Milman, Theorem 6.4 and Remark 6.5,
$$
                   \Psi(k)\ge c_5\operatorname{dist}(k,Z)^{\nu_M}
$$
for some finite $`\nu_M>0`$, since the functions have compact subanalytic graphs there. If $`\Psi`$ vanishes identically this is immediate. The bound also covers the singleton case. We have
$$
      \Delta(L)\ge c_6 \Phi_m(\eta)+c_5\operatorname{dist}(k,Z)^{\nu_M},
      \qquad d_H(L,\mathcal M)\le C\{\eta+\operatorname{dist}(k,Z)\}
$$
by taking a closest zero in the ball. Increasing the exponent if needed, for instance to at least $`m+2`$, gives (4) near $`M`$. If the kernel is zero only the first term is needed, and $`M`$ is isolated. A finite cover of $`\mathcal M`$ gives common bounds for (1) and (4) on a neighborhood and finiteness if all kernels vanish. The rest of the compact competitor class has positive deficit when nonempty by upper semicontinuity, and bounded Hausdorff distances, giving the global statements including thin sets.

## 7. Sharp perturbations with fixed invariant moments

Fix $`M`$. Choose a free spherical point $`z`$ with trivial stabilizer in the finite group $`G`$, possible since every nonidentity fixed set has empty interior. Take a small buffered coordinate ball about $`z`$ with all its translates disjoint and off the poles. For a nonnegative smooth bump $`b_t`$ supported in this ball with maximum $`t`$ at $`z`$, fix $`g_0\in G\setminus\{1\}`$ and put
$$
                     u_t=b_t-b_t\circ g_0^{-1},\qquad q_t=p+u_t .
$$
Every invariant linear moment of $`u_t`$ vanishes. For sufficiently small uniform $`C^2`$ norm of $`b_t`$, the strict curvature and wall slack on the affected compact patches ensure feasibility. Write $`L_t`$ for the corresponding body. At $`z`$ the change is $`t`$, and at all other orbit points it is at most zero. Hence $`\min_{g\ne1}d_H(L_t,gL_t)\ge c t`$ and $`d_H(L_t,M)\asymp t`$, using gauge comparability. The upper bound $`S(L_t)\le C t`$ follows as well. Free stationarity at $`p`$ and Taylor expansion on the two smooth compact patches give
$$
                         0\le \Delta(L_t)\le C\|b_t\|_{H^2}^2 .
$$

Use the free bumps of Note [SC1](SC1-Stationary.md) §6. For $`m=3`$ take $`t`$ times a fixed smooth bump. For $`m>4`$ rescale a fixed bump to height $`t`$ and radius $`C_7\sqrt t`$, with $`C_7`$ sufficiently large for the $`C^2`$ smallness. The squared $`H^2`$ norm is $`O(t^{m/2})`$. For $`m=4`$ take normal coordinates centered at $`z`$, fixed small $`R>0`$, and a cutoff $`0\le\chi\le1`$ supported in $`|y|<R/2`$, identically one near zero. Use
$$
                 b_t(y)=t\,\chi(y)
                         \frac{\log(R^2/(|y|^2+t))}{\log(R^2/t)} .
$$
The maximum is $`t`$ for small $`t`$, and second derivatives are bounded by $`C t/((|y|^2+t)\log(R^2/t))`$. The $`C^2`$ norm tends to zero, and integration of the squared estimate gives $`O(t^2/\log(R^2/t))`$, also controlling lower orders by Poincaré. Combining with (1) proves the simultaneous sharpness in U1, including the moment restriction. This tests the order transverse to the invariant family. It gives no upper bound for the possibly larger exponent needed along a degenerate invariant parameter.

## 8. Input record and checks

* Note [B1](B1-AnalyticAll.md), B1–3 for every global maximizer in the stated normalized wall class. In particular all moments separate the full kernel collectively and each is invariant. The references for $`k\ne0`$ need only be feasible.
* Note [C1](C1-Contacts.md), and Note [Compactness](Compactness.md), §1 upper semicontinuity and attainment in a fixed compact wall, with weight one.
* Note [S1](S1-Stability.md), four-dimensional cube antecedent, and Note [Variable](Variable.md), §§1–2, gauge smoothing and concave tangent gap. The latter's near-ellipsoid theorem is not applied here.
* Note [SC1](SC1-Stationary.md), §6, Green argument and sharp free bumps used in §§6–7. Note [QT1](QT1-SharpTails.md), §§1–3, related fixed-tolerance costs. These earlier smooth elliptic results do not directly cover the present flat contacts. The needed weighted comparison and $`L^2`$ normalization are given in §§2–5.
* [Bierstone and Milman, Semianalytic and subanalytic sets, Publ. Math. IHÉS 67 (1988)](https://www.numdam.org/item/10.1007/BF02699126.pdf), Corollaries 2.7 and 2.11, Theorem 6.4 and Remark 6.5. We use only finite-dimensional conclusions after the local comparison for arbitrary competitors.

For a check on the role of (12), a linear function through a pole has vanishing Euclidean chart Hessian and nonzero slope. It obeys a local weighted Hessian bound without being in the energy space. At positive radii that slope violates the normalized lower obstacle used on the annulus of radius comparable to $`\sqrt s`$. This is separate from the vanishing constant trace.

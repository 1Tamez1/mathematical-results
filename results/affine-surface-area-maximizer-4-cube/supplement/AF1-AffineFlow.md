# Note AF1. Concavity of affine flow arrival times for all enclosed maximizers

## 1. Results

Fix $`d=m+1\ge3,\ \beta=1/(m+2),\ \alpha=1-\beta,\ b=m\beta,\ k=m\alpha`$. For any convex body $`K`$ denote by $`A(K)`$ the maximum of $`\Omega(L)=\int_{\partial L}\kappa_L^\beta\,dS`$ over nonempty compact convex $`L\subseteq K`$, using generalized a.e. curvature and zero on thin sets. We say $`M`$ maximizes in itself if $`A(M)=\Omega(M)`$. This holds for every optimizer in every wall. Write $`h_M`$ for the support, and on smooth bodies with positive Gauss curvature set
$$
  H(h)=\nabla_S^2h+hI,\quad B=H(h_M),\quad D=\det B,\quad s=D^{-\beta},
  \qquad T=\operatorname{tr}(B^{-1}H(s)).
$$
The support first variation is $`\alpha DT\,d\omega`$, with spherical area $`d\omega`$, by cofactor integration. Thus $`T`$ uses the sign positive on ellipsoids. All limits and closures of bodies here use the Hausdorff metric and have interior unless otherwise indicated.

Use the inward affine normal flow $`M_t`$ from $`M=M_0`$, until extinction time $`\tau`$, adding the extinction point as $`M_\tau`$. Its arrival time on $`M`$ is $`u(x)=\max\{t:x\in M_t\}`$. We use [Andrews, Pacific J. Math. 195 (2000), equation (13) and Theorems 13–16](https://msp.org/pjm/2000/195-1/pjm-v195-n1-p01-s.pdf#page=24), with dimension $`n=m`$, speed exponent $`\beta`$, and $`\rho\equiv1`$ in his notation. The endpoint exponent here is covered by **Theorem 16**.

**F1.** Suppose a convex body $`L`$ is an unconstrained Hausdorff local maximum of
$$
                    \Omega(L)+\int_L f(x)\,dx
$$
with smooth $`f`$ defined on a neighborhood. Then $`L`$ is smooth with positive Gauss curvature and $`\alpha T(n)=-f(x(n))`$ at its support point $`x(n)`$ in direction $`n`$. Every body $`M`$ maximizing in itself is a limit of such smooth bodies $`L_j`$ with $`\Omega(L_j)\to\Omega(M)`$ and $`T_{L_j}\ge-\epsilon_j/\alpha`$, where $`\epsilon_j\downarrow0`$. This approximates the specified $`M`$ even if some proper subsets maximize too.

**F2.** For any convex body $`M`$ the following are equivalent.

* $`M`$ is a limit of smooth positively curved bodies with $`T\ge-o(1)`$ uniformly from below.
* The arrival time $`u`$ is concave on $`M`$, equivalently $`t\mapsto h_{M_t}(n)`$ is concave on $`[0,\tau]`$ for every $`n`$.
* $`T_{M_t}>0`$ everywhere for every $`0<t<\tau`$.
* $`M`$ is in the closure of the smooth positively curved bodies with $`T>0`$.

All hold for **every** maximizer in an arbitrary convex container, by F1. For a smooth positively curved initial body the conditions are equivalent to $`T_M\ge0`$. For any body satisfying the conditions, its ordinary area measure has a lower semicontinuous density $`D_0`$ bounded below by a positive constant, possibly infinite on a null set. Indeed
$$
     D_t=\det H(h_{M_t})\ \uparrow D_0\quad(t\downarrow0)
$$
pointwise and in $`L^1`$. Also $`s_t\downarrow s_0=D_0^{-\beta}`$, the right inward speed of the supports at zero, and $`\Omega(M_t)\uparrow\Omega(M)`$.

**F3.** In each fixed dimension the following four assertions are equivalent.

1. Some smooth positively curved $`M`$ with $`T\ge0`$ fails to maximize **uniquely** in itself.
2. Some smooth positively curved $`M`$ with $`T>0`$ has $`\Omega(M)<A(M)`$.
3. Some smooth positively curved $`M`$ with $`T>0`$ maximizes in itself and a proper subset also maximizes in $`M`$.
4. Some convex body $`M`$ with concave arrival time has $`\Omega(M)<A(M)`$.

In assertion 3 every proper optimizer in $`M`$ has pressure outside $`L^m(d\omega)`$. Its presence precludes two-sided Gâteaux differentiability of the maximum on the positive continuous Wulff data cone at $`h_M`$, taking an interior origin. In particular a strict loss in assertion 4 would produce an example of nonuniqueness with a smooth positively curved wall and a strictly positive smooth pressure for one of the optimizers. The proof does not provide such a loss. Conversely, uniqueness for all walls would imply the sufficiency of $`T\ge0`$ for smooth positively curved bodies to maximize in themselves. The latter sufficiency question occurs in [Sheng, Trudinger and Wang, §4, Remark (3), p. 15](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=15).

## 2. Interior regularity for a volume perturbation

We detail the reduction to the local estimates from [RD1, §§3–6](RD1-RadialDeterminant.md) and [NS1, §2](NS1-Nested.md). In this section local maximality is for the volume-perturbed functional. No contact measure, smoothness or optimality of the body for the unperturbed enclosed problem is assumed.

Choose any interior origin $`o`$ of $`L`$, and any rotated gauge chart $`Y=(y,1)`$, $`p(y)=P_{L-o}(Y)`$ with the homogeneous gauge $`P`$. The boundary point is $`X(y)=o+Y/p(y)`$. Write $`F(A)=(\det A)^\beta`$ on positive semidefinite matrices. The chart area integrand is $`p^{-m}F(D^2p)`$ with the a.e. Hessian, by RD1 §2. For every ball $`B_0`$ in chart coordinates and convex $`v`$ coinciding with $`p`$ outside $`B_0`$,
$$
 \int_{B_0}p^{-m}\big[F(D^2v)-F(D^2p)\big]\,dy
 \ \le\ \int_{B_0}(v-p)\,d\mu,
 \quad
 d\mu=\big[m p^{-m-1}F(D^2p)+p^{-d-1}f(X)\big]\,dy .                     \tag{1}
$$
Indeed use the chart gauge $`p+r(v-p)`$ for small positive $`r`$. Homogeneous extension by perspective and the unchanged gauge near the equator give a convex, positive-off-zero gauge. Its body converges to $`L`$. The change in the volume term on each ray is the integral of $`z^{d-1} f(o+zY)`$ between $`1/p`$ and $`1/(p+r(v-p))`$. Its derivative at zero is $`-p^{-d-1}f(X)(v-p)`$. Concavity of $`F`$ gives the needed lower bound for the change in the area, followed by ordinary differentiation of the weight. The densities are locally integrable by bounded gradient images, and the density of $`\mu`$ belongs locally to $`L^m`$ since $`m\beta<1`$. Smoothness of $`f`$ is needed only on a neighborhood of the original boundary for this calculation.

Thus (1) is precisely the frozen-weight inequality RD1 (2), with $`a=p^{-m}`$ and both parts of the source having $`L^m`$ density. Here is how the local proof applies.

* On any enlarged chart ball the construction in RD1 §3 uses only that inequality, convexity and the source bounds. Specifically, use its smooth positive weights approximating $`a`$, and mollifications of the density in (1) in the source with the interior square penalty. The constant-boundary solutions there have
$$
 D_j=\det D^2p_j,\qquad
 w_j=a_jD_j^{-\alpha},\qquad
 (\operatorname{cof}D^2p_j):D^2w_j=G_j .
$$
They converge locally uniformly to $`p`$ in the patch. Identification follows by subtracting the frozen-weight comparison (1) for the limiting replacement from the maximization inequality including the square penalty, as in RD1 §3.2. The $`G_j`$ have uniformly bounded $`L^m`$ norm on buffered subpatches for this fixed problem. Constants may depend on $`f`$.
* Apply RD1 (6) on a large compact section after subtracting a constant, as in RD1 §5. Such sections exist with any chosen compact ball inside because $`p(y)`$ is comparable to $`\sqrt{1+|y|^2}`$. This bounds the determinant from above for the approximants on compact sets, hence the full limiting Monge–Ampère measure by a multiple of area there. In particular the normal image of any surface-null set is spherical-null by the chart subgradient map of RD1 §5.
* At $`x\in\partial L`$ the entire union of faces incident to $`x`$ fits in a bounded part of one chart after changing $`o`$. Indeed choose a different, regular singleton exposed point, possible by the normal-image bound and uniqueness of the support point at almost every normal. Its exposing functional strictly separates it from the compact incident union. Take $`o`$ just inside near that point and use the opposite chart. Inequality (1) holds there as well, because the volume term was defined on physical space.
* The lower determinant argument of RD1 §6 now has the required $`L^m`$ bound on the negative part throughout a neighborhood of that union. In coordinates centered at the ray of $`x`$ and with the constant value subtracted, the cutoff $`p_j-y\cdot Dp_j+\epsilon`$ is strictly negative on the boundary of a bounded neighborhood enclosing the whole incident set, for fixed small $`\epsilon>0`$ and large $`j`$. Estimate RD1 (8) gives the lower determinant bound near zero. As in that section the gradient images near the full subgradient set at zero also have the bounds for the local conjugates, and localization on compact sections gives strictness and $`C^{1,\eta}`$ regularity near $`x`$. This usage of RD1 only requires the upper and lower estimates on the indicated chart and a bound for both parts of $`G_j`$, which (1) provides. In particular there is no need to assume a global normal pressure in $`L^m`$.
* By NS1 §2 the common interior strictness, two-sided determinant bounds and $`L^m`$ bounds on the linearized sources give Hölder control of $`w_j`$ on a smaller patch by the section estimate, then uniform interior $`C^{2,\eta'}`$ for $`p_j`$ by the Monge–Ampère estimate, with some $`\eta'>0`$. Hence $`p`$ has positive definite Hölder Hessian. The density in (1) is now Hölder. The same mollifications and interior square penalty give local Hölder sources, so linear Schauder estimates and the log determinant equation give $`C^{4,\eta''}`$ as there. Further bootstrapping is direct. In fact the limiting equation on this patch has $`w=p^{-m}(\det D^2p)^{-\alpha}`$ and source $`\beta^{-1}d\mu/dy`$, by (1) in both directions for compactly supported smooth tests once $`p`$ has positive definite Hessian. At $`C^{j,\theta}`$ regularity of $`p`$, $`j\ge4`$, the coefficients and source are $`C^{j-2,\theta}`$. Schauder first yields $`w\in C^{j,\theta}`$, then differentiating the log determinant equation gives $`p\in C^{j+2,\theta}`$ on smaller sets.

This proves smoothness with positive curvature. Varying the support in either direction now gives
$$
                  0=\int [\alpha T(n)+f(x(n))]D(n)\psi(n)\,d\omega(n)
$$
for every smooth $`\psi`$, by ordinary volume transport. This is the equation of F1.

## 3. Selecting the specified optimizer

Choose a large closed ball $`B_*`$ with $`M\subset\operatorname{int}B_*`$, and a smooth nonnegative $`a(x)`$ vanishing precisely on $`M`$. For instance use a locally smooth sum of nonnegative bumps covering its complement, with coefficients decreasing sufficiently fast for all derivatives to converge uniformly. Fix $`\epsilon>0`$. For integer $`j`$ maximize
$$
             \Omega(L)+\epsilon |L|-j\int_L a(x)\,dx
$$
over compact convex subsets of $`B_*`$, with $`|L|`$ ordinary volume. Maximizers exist by compactness, upper semicontinuity of affine area and continuity of the volume terms. Comparing with $`M`$, the penalty integral before multiplication by $`j`$ tends to zero. Any limiting body has positive area by the same comparison and upper semicontinuity, hence has interior and lies inside $`M`$. For such a limit $`L_*`$,
$$
         \Omega(M)+\epsilon |M|\le\Omega(L_*)+\epsilon|L_*|
                                     \le\Omega(M)+\epsilon|M|.
$$
Both separate inequalities on the last sum must be equalities. Thus $`L_*=M`$ by strict volume increase under proper inclusion of full bodies. This also gives convergence of the unpenalized affine areas. For large $`j`$ the containing ball is inactive, so §2 applies with $`f=\epsilon-ja`$. This gives $`T\ge-\epsilon/\alpha`$. Diagonalizing as $`\epsilon\downarrow0`$ proves F1. The positive volume perturbation is relevant when ties occur.

## 4. Evolution and passage to the initial body

For the bounded initial sets used here, Andrews' theorem gives smooth strictly positively curved solutions for positive time up to finite-time extinction at a point, smooth from time zero for smooth positive initial data. After recentering at the extinction point and rescaling to constant volume they converge smoothly to an ellipsoid. Write $`h(t)=h_{M_t}`$, and likewise $`B(t),s(t),T(t)`$. In fixed normal coordinates
$$
 \dot h=-s,\qquad
 \dot s=\beta sT,\qquad
 \dot T=\operatorname{tr}[(B^{-1}H(s))^2]
       +\beta\big[s\,\operatorname{tr}(B^{-1}\nabla_S^2 T)
                    +2\langle \nabla_S s,\nabla_S T\rangle_{B^{-1}}+T^2\big].
                                                                    \tag{2}
$$
Differentiate $`D=\det B`$ and use $`\dot B=-H(s)`$. The first term of $`\dot T`$ is nonnegative by similarity to a symmetric matrix. Thus the spatial minimum of $`T`$ does not decrease by the parabolic maximum principle. If $`T\ge0`$ at all positive times, the strong maximum principle gives $`T>0`$ at all such times, since $`\int hTD\,d\omega=m\Omega(M_t)>0`$ by scaling.

For completeness the flow is continuous on common compact time intervals before extinction under Hausdorff convergence of initial bodies. It preserves inclusion by comparison for the support equation and scales by
$$
                     (aM)_t=a\,M_{t/a^{1+b}}\quad(a>0).
$$
For initially strictly nested bodies the comparison follows from the positive-time parabolic maximum principle starting at a small positive time where nesting is strict by continuity. The difference equation on any positive closed time interval before either extinction has positive definite second-order coefficients and bounded zeroth-order coefficient, by linearizing between the two positive radii tensors. Inclusion can persist only if the inner extinction is no later than the outer. A small enlargement about an interior point and passage to the limit give general inclusion. Squeezing the initial data between $`(1\pm o(1))M`$ about an interior origin proves the continuity and convergence of extinction times.

Start now with smooth approximants having $`T(0)\ge-\delta_j`$, with nonnegative $`\delta_j\to0`$. On each approximating flow $`e^{\beta\delta_j t}s_j(t)`$ is nondecreasing. Hence $`h_j`$ is concave in the time variable $`\sigma_j(t)=\int_0^t e^{-\beta\delta_j r}\,dr`$, at each fixed normal. Since $`\sigma_j(t)\to t`$, continuity of the flow gives ordinary time concavity in the limit, up to both endpoints by continuity. The bodies are nested and the time superlevels of $`u`$ are the closed $`M_t`$. Thus time concavity of the supports is equivalent to
$$
             (1-r)M_{t_0}+rM_{t_1}\subseteq M_{(1-r)t_0+rt_1}
                            \quad(0\le r\le1),
$$
which is precisely concavity of the arrival time. In the reverse direction, time concavity at positive times gives $`T\ge0`$ by (2), hence strict positivity there. Taking times decreasing to zero gives the asserted closure by smooth strictly positive examples, and proves all equivalences. For smooth positive initial curvature the sign also passes to time zero.

Write $`D_t=D(t)`$. From $`\dot D=-T D`$, $`D_t`$ is increasing as $`t\downarrow0`$, with uniformly bounded integral by the ordinary area bound. The limit is lower semicontinuous as a supremum of continuous functions, positive with a positive lower bound by any fixed positive time, and finite almost everywhere. Ordinary area measures converge weakly under Hausdorff convergence, so monotone convergence identifies $`D_0\,d\omega`$ as the full area measure, and $`D_0`$ equals $`\det H(h_M)_{\rm ac}`$ almost everywhere, taking the density matrix before the determinant. Integrating $`\dot h=-s`$ to time zero gives the stated right speed. The normal formula $`\Omega(M)=\int D_0^\alpha\,d\omega`$ gives the area convergence. This proves F2.

## 5. A transition through a genuine tie

We prove F3. Suppose first that assertion 1 holds and the given body $`M`$ ties with a proper global optimizer $`N\subset M`$. There is a direction with both $`T_M>0`$ and $`h_N<h_M`$. Otherwise $`N`$ agrees with the wall at $`\lambda_M`$-almost every normal for $`\lambda_M=\alpha D_MT_M\,d\omega`$, and [NS1, N3, first setting](NS1-Nested.md) forces $`N=M`$. Its density is smooth and carried by the open positive set, which lies in the interior of its support. Take a nonzero nonnegative smooth $`\phi`$ compactly supported where both strict inequalities hold. For small $`r>0`$, $`h_M-r\phi`$ is a smooth positively curved support, still dominates $`h_N`$, and its $`T`$ is nonnegative by the positive margin on the fixed compact patch and unchanged values off it. Its affine area is strictly smaller by the first variation. Thus, also including the case where $`M`$ was already beaten, a smooth $`T\ge0`$ body has a strict loss. By F2 this gives assertion 4.

For assertion 4, run the flow a small positive time. Its body has $`T>0`$, and a strict loss persists by the area convergence in F2 and continuity of $`A`$. The latter follows from monotonicity and homogeneity by sandwiching with small dilations about an interior point. This proves assertion 2.

For assertion 2 start the smooth flow and put $`g(t)=A(M_t)-\Omega(M_t)`$ before extinction. This is continuous, nonnegative and strictly positive initially. Near extinction, after translation and normalization, the $`C^\infty`$ convergence to an ellipsoid implies $`M_t`$ uniquely maximizes inside itself. For instance apply [SC1, setting 1](SC1-Stationary.md) with the limiting ellipsoid, using the $`C^2`$ gauge convergence about its center and $`T>0`$ for the normalized body. Equivalently the normalized $`H(s)`$ is positive definite near extinction by smooth convergence and the ellipsoid formula, so the elliptic criterion applies. Hence there is a first $`t_*>0`$ with $`g(t_*)=0`$ strictly before extinction.

Choose optimizers $`N_j\subset M_{t_j}`$ for $`t_j\uparrow t_*`$ from below and take a converging subsequence. Its limit is an optimizer in $`M_{t_*}`$ by upper semicontinuity and continuity of $`A`$. It is proper. If it were $`M_{t_*}`$, the uniform local comparison [OS1, O3](OS1-OneSided.md) at the smooth positively curved reference $`M_{t_*}`$ would apply to candidate and wall both $`M_{t_j}`$, with ordered competitors $`N_j`$ and everywhere positive candidate pressure. This contradicts $`g(t_j)>0`$. Thus assertion 3 holds, which directly implies assertion 1.

In assertion 3 take any proper optimizer $`N`$. If its pressure were in $`L^m`$, [NS1, N3, second setting](NS1-Nested.md) with inner optimizer $`N`$ and outer optimizer $`M`$ would force equality since the outer pressure is smooth. Thus the pressures differ, and [WD1, W4](WD1-WallDerivative.md) gives the failure of Gâteaux differentiability.

## 6. Scope and checks

For a radius-$`R`$ sphere the flow obeys $`\dot R=-R^{-b}`$, so $`\tau=R^{1+b}/(1+b)`$, and $`u(x)=(R^{1+b}-|x|^{1+b})/(1+b)`$ about the center. This checks concavity, speed and time scaling. A body with a nonzero singular part of its ordinary area measure, for instance a polytope, cannot itself have the arrival-time concavity by F2. These conclusions concern candidate bodies, including all actual optimizers, and impose no smoothness assumption on the enclosing wall. In particular no claim here makes the positive-time flows themselves global maximizers solely from $`T>0`$. Assertion 3 is conditional and we have no counterexample.

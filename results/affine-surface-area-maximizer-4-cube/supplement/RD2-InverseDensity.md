# Note RD2. Inverse determinant integrability and a stronger comparison for rough walls

## 1. Statements

Put $`m=d-1\ge2,\ \beta=1/(m+2),\ \alpha=1-\beta`$, and use ordinary area on $`\mathbb S^m`$. Define
$$
  \Theta_m(t)=
  \begin{cases}
       t^m,&m>2,\\
       t^2/(1+\log^+(1/t))^2,&m=2,
  \end{cases}
  \qquad t>0,\quad\Theta_m(0)=0.
$$
Let $`M`$ be a convex body with fixed positive inner and finite outer ball bounds about $`o`$. Write $`p`$ for the spherical gauge of $`M-o`$,
$$
 H(u)=\nabla^2_Su+uI,\qquad A=H(p)_{\rm ac},\qquad
 F=(\det A)^\beta,\qquad w=p^{-m},\quad d\nu=wF\,d\omega .
$$
Thus $`\nu`$ is affine area in radial directions. Consider two settings.

* In the smooth setting $`M`$ has smooth boundary and positive Gauss curvature, and the affine mean curvature expression $`T=\operatorname{tr}(B^{-1}H((\det B)^{-\beta}))`$, $`B=H(h_{M-o})`$, satisfies $`T\ge-\Lambda`$ for fixed $`\Lambda\ge0`$.
* In the stationary setting use [MP5, §1](MP5-VolumeMoments.md), including its ball bounds and a smooth signed volume density $`g`$ with the specified $`C^1`$ bound. Thus $`M`$ is stationary in its container $`K`$ for
$$
           J_g(L)=\Omega(L)+\int_L g(x)\,dx,\qquad
           \Omega(L)=\int_{\partial L}\kappa_L^\beta\,dS ,
$$
where the upper limit of $`(J_g(L)-J_g(M))/d_H(L,M)`$ for distinct nearby enclosed compact convex competitors is nonpositive. Use a.e. generalized curvature and zero value on thin sets.

Constants depend only on the fixed data of the corresponding setting, and on extra parameters when specified.

**D5.** In both settings,
$$
              \int F^{-2/(m-1)}\,d\omega\le C,\qquad
              \nu(E)\ge c\,\omega(E)^{(m+1)/2}                               \tag{1}
$$
for all measurable $`E`$. The full ordinary surface area measure in normal directions is $`D\,d\omega`$ with
$$
                   D\ge c>0,\qquad
             \int D^{1+2/((m-1)(m+2))}\,d\omega\le C .                        \tag{2}
$$

**D6.** In the smooth setting take $`u\in H^2(\mathbb S^m)`$, $`C_u=A^{-1/2}H(u)A^{-1/2}`$, $`E(u)=\int\|C_u\|_{\rm F}^2\,d\nu`$. For $`m>2`$,
$$
       \|u\|_{2m/(m-2)}^2\le C\big(\|u\|_2^2+E(u)\big).                     \tag{3}
$$
For $`m=2`$, $`\|u\|_j\le C j(\|u\|_2+\sqrt{E(u)})`$ for all finite $`j\ge2`$. These norms use ordinary area. More generally, for smooth $`u`$, $`v=u/p`$ and every real $`a\ge2`$,
$$
   \left(\int |v|^{am/(m-1)} F^{-2/(m-1)}\,d\omega\right)^{(m-1)/m}
     \le C a\left(\int |v|^a\,d\omega+
                \int F |v|^{a-1}\|C_u\|_{\rm F}\,d\omega\right),             \tag{4}
$$
with $`C`$ independent of $`a`$.

**D7.** In the stationary setting the Hausdorff loss $`d_H(L,M)^{m+2-2s}`$ in MP5 (2) and (4) may be replaced by $`\Theta_m(d_H(L,M))`$, with possibly different constants and finite degree. Explicitly for every enclosed nonempty compact convex $`L`$, writing $`\Delta=|L\triangle M|`$, $`t=d_H(L,M)`$ and $`\mathbf m_N`$ for all ordinary volume moments of degrees 0 through $`N`$,
$$
\begin{split}
 J_g(L)-J_g(M)&\le C\Delta^2-c\Theta_m(t),\\
 J_g(L)-J_g(M)&\le C|\mathbf m_N(L)-\mathbf m_N(M)|^2
                                    -c\big(\Delta^2+\Theta_m(t)\big).
\end{split}                                                                \tag{5}
$$
The extra negative local term with any prescribed coefficient on the squared $`L^2`$ gauge difference in M14 is also available, allowing dependence of the constants and $`N`$ on this coefficient. In particular for $`m>2`$ the inverse map in M15 is Hölder into Hausdorff space with exponent $`2/m`$. No sharpness, common moments, or unconditional uniqueness is asserted.

## 2. A determinant bound from support tests

We use a support-test form of the determinant argument in [D. Serre, arXiv:1705.00331v4, proof of Theorem 2.3, pp. 24–25](https://arxiv.org/pdf/1705.00331v4#page=24). The arithmetic-geometric mean applied to a convex Hessian is the point of contact. The test condition below is supplied directly by first variation. No row-wise divergence hypothesis on our tensor is needed.

Let $`Z`$ be a continuous positive semidefinite symmetric tangent tensor on $`\mathbb S^m`$. Suppose
$$
                    \int Z:H(h)\,d\omega\le L                              \tag{6}
$$
for every smooth support function $`0\le h\le1`$ of a compact convex set in the unit ball containing zero. Then
$$
                 \left(\int(\det Z)^{1/(m-1)}\,d\omega\right)^{(m-1)/m}
                                  \le C_m L .                              \tag{7}
$$
The same bound (6) applies with the full Hessian measure of a nonsmooth support, by smooth rotation averages and weak convergence.

Here are construction details to justify the required convex Hessians. For a finite positive measure $`\sigma`$ supported in the unit ball of $`\mathbb R^m`$, with mass $`H_0>0`$, there is a convex $`\phi`$ on the ball of radius 3 with absolute value bounded by $`C H_0^{1/m}`$ whose Monge–Ampère measure dominates $`\sigma`$. To see this for distinct atoms $`x_i`$ with masses $`m_i>0`$, minimize over real $`a_i`$
$$
 \int_{\mathbb R^m}\!\!
      \Big[\max\{3|\xi|,\max_i(\xi\cdot x_i+a_i)\}-3|\xi|\Big]\,d\xi
                                   -\sum_i m_i a_i .
$$
The functional is continuous and coercive. For $`H=\max(0,\max_i a_i)`$, the integral is finite and at least $`c_m H^{m+1}`$ by looking on a ball of radius $`H/8`$. The linear part is at least $`-H H_0`$ and diverges to positive infinity if $`H`$ is bounded and any coordinate tends to minus infinity. A minimizer has $`H\le C_m H_0^{1/m}`$ by comparison with zero. Differentiating with respect to the heights gives that the cell where each affine function wins has volume $`m_i`$. The ties are null by distinctness and $`|x_i|\le1`$, and all differences under bounded changes of heights are supported in a bounded ball. Take $`\phi`$ to be the convex conjugate of the maximum in brackets before subtraction. It lies between $`-H`$ and 0 in the ball of radius 3, and $`\partial\phi(x_i)`$ contains the respective winning cell by convex duality. This gives the claim. For general $`\sigma`$, approximate by atomic measures and use local uniform compactness and weak continuity of convex Monge–Ampère measures. We use the usual identification of their densities with the determinant of the a.e. Hessian.

Cover the sphere by finitely many rotated charts $`z=(x,1)/\sqrt{1+|x|^2}`$, $`|x|<1`$. On one chart use the construction with
$$
                d\sigma=(\det Z(z(x)))^{1/(m-1)}\,dx,\qquad |x|<1 ,
$$
skipping zero mass. A supporting affine function of $`\phi`$ at a point of the unit ball has intercept and slope bounded by $`C_m H_0^{1/m}`$, by the larger domain and the value bound. Take the support of the closed convex hull of all pairs (slope, intercept). Its homogeneous value at $`(x,1)`$ agrees with $`\phi(x)`$ for $`|x|<1`$. Add the support of a centered ball of radius $`C_m H_0^{1/m}`$ so the sum is nonnegative, choosing the radius large enough, and call the result $`h`$ on the sphere. Its sup norm is at most $`C'_m H_0^{1/m}`$.

On the chart $`\det H(h)_{\rm ac}\ge c_m\,d\sigma/dx`$ a.e. Indeed the Hessian of a homogeneous support at $`(x,1)`$ restricted to $`\mathbb R^m\times\{0\}`$ is $`H(h)(z)`$ pulled back by orthogonal projection onto $`z^\perp`$, divided by $`\sqrt{1+|x|^2}`$. The projection has bounded condition number here. The added ball only increases the matrices. Thus the arithmetic-geometric mean applied to the contraction in (6) gives
$$
        c_m H_0\le \int Z:H(h)\,d\omega\le C'_m L H_0^{1/m}.
$$
For the lower bound use comparability of area to $`dx`$ here and retain only the density part on this chart, since the remaining contribution is nonnegative. For the upper bound rescale the support in (6). Summing over the cover proves (7).

## 3. Inverse densities

Assume the smooth setting and define
$$
                        U=wF A^{-1},\qquad \tau(z)=\alpha T(n(z)),
$$
where $`n(z)`$ is the exterior unit normal at $`o+z/p(z)`$. By [MP3 (6) and M7](MP3-CompactDirections.md), $`F\le C`$ and for every smooth $`\psi`$,
$$
             \beta\int U:H(\psi)\,d\omega
                  =\int \big[mwF/p-\tau p^{-d-1}\big]\psi\,d\omega .        \tag{8}
$$
The right-side coefficient is bounded above uniformly since $`\tau\ge-\alpha\Lambda`$. Thus (6) holds for $`Z=U`$. As
$`\det U=w^m F^{-2}`$, (7) proves the inverse moment in (1). Hölder gives the mass bound using the positive bounds on $`w`$.

In the smooth case the radial area Jacobian is bounded above and below uniformly, and $`F`$ is comparable to $`\kappa^\beta`$ at the corresponding point. In normal coordinates $`D=1/\kappa`$ and ordinary area is $`D\,d\omega`$. Changing coordinates in the inverse moment gives (2), and the lower bound follows from $`F\le C`$.

In the stationary setting take the smooth approximants of MP5 (6). They satisfy the smooth hypotheses with uniform constants, and converge in Hausdorff distance with convergence of affine areas. Thus the full ordinary area measures converge weakly, and the bounds (2) pass by weak compactness in the stated $`L^p`$ space. Likewise $`F_i\,d\omega\rightharpoonup F\,d\omega`$ in the radial coordinates by [RD1, §2](RD1-RadialDeterminant.md) and uniform gauge convergence. The uniform upper bound and the convex integral bound for the negative power pass by weak lower semicontinuity, taking value $`+\infty`$ at zero. This proves D5.

## 4. Weighted powers and the constants in the exponent

Again work in the smooth setting. Omit $`d\omega`$ and write
$$
               X_a=\int |v|^a+\int F |v|^{a-1}\|C_u\|_{\rm F}
$$
for the bracket in (4). In (8) use $`q=p+\ell,\ V=u/q`$, where $`\ell=0`$ or $`\ell=\gamma z_i/a`$ for $`1\le i\le d`$, with a fixed sufficiently small $`\gamma>0`$. By the gauge bounds, $`q`$ has uniform positive bounds, $`H(q)=A`$, and $`(q/p)^{\pm a}`$ are bounded uniformly in $`a`$. The identity
$$
 H(q|V|^a)=a |V|^{a-2}V H(u)-(a-1)|V|^a A
                         + a(a-1)q|V|^{a-2}\nabla V\otimes\nabla V
$$
is valid for $`a\ge2`$, with the usual zeroth power convention at $`a=2`$. Test (8) with $`q|V|^a`$, a nonnegative $`C^2`$ function. The trace contribution from $`H(u)`$ is bounded by $`C a X_a`$ and $`U:A=mwF`$. We obtain
$$
                a^2\int |V|^{a-2} U[\nabla V]\le C a X_a,                  \tag{9}
$$
where $`U[\xi]=\langle U\xi,\xi\rangle`$.

Use $`V=v/(1+\ell/p)`$, so (9) yields the same bound for the gradients
$`\nabla v-v\nabla\log(1+\ell/p)`$ with weight $`|v|^{a-2}`$, since $`(q/p)^{\pm a}`$ are bounded. Subtract the unshifted gradients in the corresponding squared norm using the triangle inequality. The fields $`a\nabla\log(1+\gamma z_i/(ap))`$ span uniformly by the identity
$`\sum_i|\partial_e(z_i/p)|^2=p^{-2}|e|^2+p^{-4}|\partial_e p|^2`$
for tangent vectors $`e`$. Consequently
$$
       a^2\int |v|^{a-2}U[\nabla v]+\int |v|^a\operatorname{tr}U
                                                        \le C a X_a.        \tag{10}
$$

Now test (8) with $`h|v|^a`$, $`h`$ as in (6). We have $`|\nabla h|\le1`$ by the unit ball condition. Expand
$$
 H(h|v|^a)=|v|^a H(h)+h\nabla^2_S(|v|^a)
                          +2\operatorname{sym}(\nabla h\otimes\nabla(|v|^a)).
$$
Here $`p\nabla^2_S(|v|^a)=H(p|v|^a)-|v|^a A-2\operatorname{sym}(\nabla p\otimes\nabla(|v|^a))`$. In the first term on this last right side use the displayed identity above (9) for $`q=p`$. Its contraction with $`U`$, even integrated in absolute value, costs at most $`C a X_a`$ by (10) and the definition of $`X_a`$. The two types of cross terms cost at most
$$
        C\left(a^2\int |v|^{a-2}U[\nabla v]\right)^{1/2}
         \left(\int |v|^a\operatorname{tr}U\right)^{1/2}
                    \le C' a X_a
$$
by the gradient bounds on $`p,h`$. Thus (6) holds for $`Z=|v|^a U`$ with $`L=C a X_a`$. Applying (7) proves (4), with constants independent of $`a`$.

## 5. Consequences for quadratic energy and finite differences

For $`m>2`$ take $`a=2(m-1)/(m-2)`$, and for $`m=2`$ take any $`a\ge2`$. Set
$$
                P=am/(m-1),\qquad Y=\|v\|_P,\qquad h_0=\|v\|_\infty .
$$
In either case $`P\ge2a-2`$. Since $`F\le C`$, (4) and Cauchy–Schwarz give
$$
             Y^a\le C a\big(\|v\|_a^a+Y^{a-1} E(u)^{1/2}\big).               \tag{11}
$$
Indeed $`\||v|^{a-1}\|_2\le C Y^{a-1}`$ on the sphere with uniform $`C`$, since $`0\le 1/2-(a-1)/P\le1/2`$. The constants introduced by bounded weights on the left of (4) are also independent of $`a`$. For the finite-difference energy
$$
      I(u)=\int F\min(\|C_u\|_{\rm F}^2,\|C_u\|_{\rm F})\,d\omega
$$
split at $`\|C_u\|_{\rm F}=1`$, keeping the large part linearly. This gives
$$
          Y^a\le C a\big(\|v\|_a^a+Y^{a-1}\sqrt{I(u)}
                                         +h_0^{a-1} I(u)\big).             \tag{12}
$$
Interpolate $`\|v\|_a^a\le\|v\|_2^\theta Y^{a-\theta}`$, where
$`\theta=(1-a/P)/(1/2-1/P)\ge1`$ for the choices above. If the first term on the right of (11) accounts for at least half the left side, $`Y\le C'a\|v\|_2`$. Otherwise $`Y\le C'a\sqrt{E(u)}`$. This proves (3) and its $`m=2`$ counterpart for smooth $`u`$, using comparability between $`u,v`$, and ordinary norm comparison for $`2\le j<4`$. Approximation in $`H^2`$ for each fixed smooth body and Fatou's lemma give D6 in full.

Suppose now that $`v`$ has a uniform Lipschitz bound and $`0<h_0\le1`$. On a spherical ball of radius $`c h_0/a`$ about a point attaining the maximum absolute value, $`|v|\ge(1-1/a)h_0`$. Thus
$$
            Y^a\ge c'\, h_0^a(h_0/a)^{m-1},                                \tag{13}
$$
with a constant independent of $`a`$, since $`ma/P=m-1`$. Let $`D_0=\|v\|_2^2+I(u)`$. By (12), splitting according to the dominating term as for (11), either $`Y\le C'a\sqrt{D_0}`$ or
$`Y^a\le C'a h_0^{a-1}I(u)`$.
When $`m>2`$, (13) gives $`Y\ge c h_0^{m/2}`$, and both cases imply $`D_0\ge c h_0^m`$. When $`m=2`$, take $`a=2+\log(1/h_0)`$, so (13) gives $`Y\ge c h_0`$ uniformly. Both cases imply $`D_0\ge c h_0^2/a^2`$. We have proved
$$
                      \Theta_m(h_0)\le C\big(\|u\|_2^2+I(u)\big)             \tag{14}
$$
uniformly with the given Lipschitz bound.

## 6. Applying the estimate to enclosed competitors

Follow MP5 §3 at a smooth approximating body $`M_i`$ for the stationary $`M`$, first using a sufficiently nearby smooth positively curved competitor $`L\subseteq K`$. Take $`u=q-p_i`$ and $`v=u/p_i`$, with $`q,p_i`$ their gauges. All the smooth estimates above have uniform constants by MP5 (6). The functions $`v`$ have uniformly bounded Lipschitz norm, $`\|v\|_\infty\asymp d_H(M_i,L)`$, and $`\|v\|_\infty\le1`$ for nearby pairs. The energy of (14) is precisely the one in MP5 (8)–(10). Therefore MP5 (9), splitting its negative energy term between (14) and MP5 (10), gives
$$
 J_g(L)-J_g(M_i)\le C\|u\|_2^2-c [u]_s^2
                         -c\Theta_m(d_H(M_i,L))+o(1)
$$
for fixed $`s=\beta/2`$, where $`[u]_s`$ is the seminorm of MP3 (4). Here $`\Theta_m`$ at comparable small positive arguments has comparable values. The zero-difference case causes no difficulty. Pass to the limits exactly as in MP5 §3, using first the area convergence of $`M_i`$ and then inward smoothing of a rough $`L`$ with convergence of areas. The Hausdorff term is continuous. The two absorptions in MP5 §4 and the distant comparison in its §5 now give (5) with the extra local term as asserted. This proves D7.

## 7. Checks and limits

For a unit ball centered at zero one has $`F=D=1`$. The power in (7) comes from balancing the density of a convex Hessian against the determinant of $`Z`$, and the factor $`F^{-2/(m-1)}`$ specifically uses $`\det A=F^{m+2}`$. In (10) a fixed shift of the denominator independent of $`a`$ could incur exponentially growing constants. Scaling the shift by $`1/a`$ preserves the bounds needed in dimension two on the sphere. The use of a linear cost at large matrix changes is required in (12), since a squared cost need not be controlled by the determinant tangent remainder globally.

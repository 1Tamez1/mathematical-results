# Note AF6. Varying the normals of supporting planes and the canonical contact barycenter

## 1. Statements

Put $`m=d-1\ge2,\ \beta=1/(d+1),\ \alpha=1-\beta,\ b=m\beta,\ k=db`$. Use ordinary spherical area $`d\omega`$, generalized affine area
$`\Omega(M)=\int_{\partial M}\kappa_M^\beta\,dS`$
with a.e. generalized curvature, zero on thin compact convex sets, and compact convex bodies with interior for all walls. As in [AF3, F7–9](AF3-FlowStationarity.md), $`\mathcal S`$ consists of bodies stationary in themselves, equivalently those with concave arrival time under inward affine normal flow. Write $`h_M`$ for the support and $`\lambda_M`$ for the nonnegative support pressure of $`\Omega`$, with $`\lambda_M(h_M)=k\Omega(M)`$.

Fix $`M\in\mathcal S`$ in $`R\mathbb B`$, containing some ball of radius $`r>0`$. By an admissible lift we mean any nonnegative finite measure $`\gamma`$ on incident pairs $`(n,x)`$ with $`x\in M,\ n\cdot x=h_M(n)`$ and first marginal $`\lambda_M`$, satisfying AF3 (4) at one interior origin. Use physical coordinates for $`x`$, even if the origin of the test is translated. Such lifts exist. Write
$$
           B=H(h_M)_{\rm ac},\qquad D=\det B,\qquad
           H(f)=\nabla_S^2 f+ f I .
$$
Then $`D>0`$ a.e. by AF3. Extend all functions on the sphere, including vector functions, homogeneously of degree one before taking ambient derivatives. Use componentwise $`H`$ on vector functions. Write $`x(n)=\nabla h_M(n)`$ where the support is differentiable, with the ambient gradient in this formula. It is defined $`d\omega`$-a.e. and **not** assumed defined $`\lambda_M`$-a.e.

**F16.** Every admissible lift has the same conditional barycenter $`\bar x_M(n)`$, up to a $`\lambda_M`$-null set. Its graph measure is itself admissible at every interior origin. Define the vector measure $`\xi_M=\bar x_M\,\lambda_M`$. For any scalar $`\phi`$ and vector $`a`$ of class $`C^2`$ on the sphere,
$$
\begin{split}
 \mathcal L_M(a,\phi)
  &:=\int\phi\,d\lambda_M-\int a\cdot d\xi_M\\
  &=\int D^\alpha\left[-b\operatorname{tr}Da+
       \alpha\operatorname{tr}\big(B^{-1}(H(\phi)-x(n)\cdot H(a))\big)\right]\,d\omega .
                                                                            \tag{1}
\end{split}
$$
Here $`Da`$ is the ambient derivative matrix. In particular $`\xi_M`$ is weakly continuous on $`\mathcal S`$ at limits with interior. This identifies the barycenter without asserting uniqueness of the conditional law.

**F17.** For small signed $`t`$, move both the normal and right side of the defining half-spaces to obtain
$$
      W_t(M)=\{z:(n+t a(n))\cdot z\le h_M(n)+t\phi(n)
                                    \text{ for every unit }n\}.
$$
Then
$$
        \Omega(W_t(M))=\Omega(M)+t\mathcal L_M(a,\phi)
                        +\tfrac12 t^2\mathcal B_M(a,\phi)+o(t^2) .           \tag{2}
$$
Specifically, with $`X=B^{-1}(H(\phi)-x(n)\cdot H(a))`$ and $`w=\nabla\phi-Da^t x(n)`$,
$$
 \mathcal B_M(a,\phi)=\int D^\alpha\left[
   (\alpha\operatorname{tr}X-b\operatorname{tr}Da)^2+
         b\operatorname{tr}((Da)^2)-\alpha\operatorname{tr}(X^2)
                    -2\alpha\operatorname{tr}\big(B^{-1}(w\cdot H(a))\big)
                                                \right]\,d\omega.             \tag{3}
$$
For $`\|a\|_{C^2}+\|\phi\|_{C^2}\le1`$ the error after the **linear** term in (2) is bounded by $`C t^2`$ on $`|t|\le c`$, with constants depending only on $`m,r,R`$. The little-oh after the quadratic term concerns fixed inputs.

**F18.** Suppose $`M,N\in\mathcal S`$ obey the same bounds with possibly different inball centers. There is a finite degree $`l`$ such that, writing $`z(L)=(\int_L x^\gamma\,dx)_{|\gamma|\le l}`$ including volume, we have
$$
\begin{split}
 &\Omega(N)-\Omega(M)-\lambda_M(h_N-h_M)\\
 &\quad\le C|z(N)-z(M)|^2-c\left[|M\triangle N|^2+\Theta_m(d_H(M,N))+
         \|\lambda_M-\lambda_N\|_{-2}^2+\|\xi_M-\xi_N\|_{-2}^2\right].        \tag{4}
\end{split}
$$
Here $`\|\cdot\|_{-2}`$ denotes the dual norm against scalar or vector $`C^2`$ tests and
$`\Theta_m(s)=s^m`$ for $`m>2,\ \Theta_2(s)=s^2/(1+\log^+(1/s))^2`$, with value zero at zero. Constants and degree depend only on $`m,r,R`$. In particular, on the whole stationary family in one fixed wall both pressure measures are Lipschitz functions of these moments. Stationarity in $`K`$ means membership in $`\mathcal S`$, containment in $`K`$, and $`\lambda_M`$ carried by $`h_K=h_M`$. The stationary family has common ball bounds by [MP1, §4](MP1-MountainPass.md).

## 2. Transformation of the normal integral

Let $`T_t(n)=n+t a(n)`$, $`s=|T_t(n)|`$, $`v=T_t(n)/s`$. For small $`|t|`$ this gives a diffeomorphism of the sphere in $`v`$, with uniform Lipschitz bounds for it and its inverse on the indicated range of tests. Indeed the homogeneous map is a Lipschitz perturbation of identity of Lipschitz size less than one, with a unique inverse by contraction, and its derivative is uniformly invertible away from zero. The body $`W_t(M)`$ has interior and is $`O(|t|)`$-close to $`M`$ in Hausdorff distance. To see this translate a center $`o`$ of an inball to zero, replacing $`h_M`$ by $`h_M-n\cdot o`$ and $`\phi`$ by $`\phi-a\cdot o`$. The new half-space data in the unit variable $`v`$ are the original translated support plus a uniformly $`O(|t|)`$ error by the Lipschitz bound, so homothetic sandwiches apply.

Use $`g_t=(h_M+t\phi)\circ T_t^{-1}`$, which is the defining homogeneous upper bound on the new support. At almost every $`n`$, $`h_M`$ has an Alexandrov expansion, and $`g_t`$ then has the transformed expansion at $`v`$. Put
$$
   x_t=DT_t(n)^{-t}(x(n)+t\nabla\phi(n)),\qquad
   L=\Pi_{v^\perp} DT_t(n)|_{n^\perp},\qquad
   Z_t=H(\phi)-x_t\cdot H(a).
$$
Here the superscript $`-t`$ on a matrix means inverse transpose. Differentiating $`g_t(T_t n)=h_M(n)+t\phi(n)`$ gives the ambient gradient $`x_t`$ and
$$
                   L^t H(g_t)(v)L=s(B+t Z_t)
$$
for the quadratic expansion. In fact the homogeneous Hessian at $`T_t n`$ is the pullback of $`H(g_t)(v)/s`$ by orthogonal projection. The Jacobian of the sphere map is $`|\det L|/s^m`$, and $`\det DT_t(n)=s|\det L|`$ by homogeneity.

Let $`E_t`$ be the set of old normals where the new plane is attained by $`W_t(M)`$. The normal formula and contact-set argument of [RL1, §4](RL1-RollingRadius.md) give
$$
     \Omega(W_t(M))=\int_{E_t}\det(DT_t(n))^{-b}
                                      \det(B+t Z_t)^\alpha\,d\omega .         \tag{5}
$$
Indeed at regular points of the new boundary there is an active constraint which has to be in the unique normal direction. The ordinary area measure, hence the normal affine-area measure, is carried by the attained directions. The quadratic expansions of the actual support and $`g_t`$ agree at a.e. density point of their equality set. Thus the relevant matrix is positive semidefinite a.e. there. The change of variables contributes $`s^{m\alpha-m}|\det L|^{1-2\alpha}=(s|\det L|)^{-b}`$.

## 3. Uniform control of the discarded directions

For almost every $`n`$, the support point $`x=x(n)`$ has inside tangent-ball radius $`\rho(n)>0`$ with
$$
           B\ge\rho I,\qquad
           \int D^\alpha \rho^{-2}\,d\omega\le C                             \tag{6}
$$
by AF3 F9 and RL1 §4. Use tests of total norm at most one by rescaling $`t`$. We have $`x_t`$ bounded and $`(n+t a(n))\cdot x_t=h_M(n)+t\phi(n)`$ by homogeneity. At any other unit vector $`u`$,
$$
 \begin{split}
 h_M(u)+t\phi(u)-T_t(u)\cdot x_t
   ={}& h_M(u)-u\cdot x\\
     &+t\left[\phi(u)-a(u)\cdot x_t-
        u\cdot(\nabla\phi(n)-Da(n)^t x_t)\right]
       \ge(\rho-C|t|)(1-u\cdot n).
 \end{split}
$$
The tangent ball gives the first bound and the homogeneous first-order remainder gives the second. Hence $`\rho\ge C|t|`$ suffices for $`n\in E_t`$.

Here are details on second-order integration of (5). They are also useful because $`B`$ need not be uniformly bounded above. Let $`G_0`$ be the sum of all the elementary symmetric polynomials of $`B`$, including 1. Its integral is uniformly bounded by the ordinary area of $`M+\mathbb B`$ as in RL1 §4. The coefficients in
$$
   \det(B+t Z_t)=D+t P_1+t^2 P_2+O(|t|^3 G_0)
$$
through order two are the Taylor coefficients at zero. Indeed $`Z_t`$ and its first three $`t`$-derivatives are bounded, so the estimate follows by expanding the determinant with $`B`$ diagonal. Similarly
$`|P_1|\le C D/\rho,\ |P_2|\le C D/\rho^2`$
using (6) and $`\rho\le R`$. Replacing the positive part of the determinant to the power $`\alpha`$ by that of this quadratic polynomial costs $`O(|t|^{3\alpha}\int G_0^\alpha)=o(t^2)`$, uniformly since $`3\alpha>2`$.

On $`\rho\ge C'|t|`$, $`C'`$ sufficiently large, Taylor expansion bounds the polynomial's powered remainder after the linear term by $`C t^2 D^\alpha/\rho^2`$. On $`\rho<C'|t|`$ use
$$
        |(x+y)_+^\alpha-x^\alpha|\le x^{\alpha-1}|y|\qquad(x>0)
$$
and $`|t|/\rho\le C' t^2/\rho^2`$ there. The smooth determinant prefactor in (5) has uniformly bounded derivatives. Including it and putting the integrand equal to zero outside $`E_t`$ preserves the same remainder bound, since omitted directions satisfy $`\rho\le C|t|`$. This proves the claimed uniform first-order error using (6). For each fixed input the retained set eventually contains almost every given direction, so the quadratic coefficient follows by dominated convergence. Explicitly, $`x'_0=\nabla\phi-Da^t x`$. Logarithmic differentiation at $`t=0`$ gives first derivative $`\alpha\operatorname{tr}X-b\operatorname{tr}Da`$ and second derivative
$`b\operatorname{tr}((Da)^2)-\alpha\operatorname{tr}(X^2)-2\alpha\operatorname{tr}(B^{-1}(w\cdot H(a)))`$
for the logarithm of the integrand on positive definite matrices. This gives (2)–(3) with the linear coefficient on the right of (1).

## 4. Identification against every admissible lift

Fix any admissible lift $`\gamma`$, using its specified interior origin $`o`$. In the translated coordinates put
$`h_o(n)=h_M(n)-n\cdot o,\ \phi_o(n)=\phi(n)-a(n)\cdot o`$.
The gauge of $`W_t(M)-o`$ at $`x-o`$ is
$$
                 Q_t(x-o)=\max_u
             \frac{(u+t a(u))\cdot(x-o)}{h_o(u)+t\phi_o(u)} .
$$
By [AF4, F10](AF4-RegularContacts.md), $`x`$ has unique normal $`n`$ for $`\gamma`$-almost every incident pair. The maximizing argument at $`t=0`$ is then unique. By taking maximizers at zero and at $`t`$ and using compactness,
$$
       \left.\frac{d}{dt}\right|_{0} Q_t(x-o)=
                   (a(n)\cdot x-\phi(n))/h_o(n).
$$
The quotients are uniformly bounded for this fixed origin and tests. The first inequality of AF3 (5) bounds the area increase by
$`-\int h_o(n)(Q_t(x-o)-1)\,d\gamma(n,x)+O(t^2)`$.
Using both signs and the derivative already proved yields (1) with $`\int a\cdot x\,d\gamma`$ for the vector term. Smooth tests distinguish vector measures, proving the barycenter assertion. For each origin choose one admissible lift and replace its conditional laws by their barycenters. This preserves the contact relation since each face is convex, and makes the right side of AF3 (4) no smaller by Jensen for every convex gauge. Thus the same graph measure is admissible at every origin.

For weak continuity let $`M_i\in\mathcal S`$ tend to a body $`M`$ with interior. Then $`M\in\mathcal S`$, $`\Omega(M_i)\to\Omega(M)`$, and $`\lambda_{M_i}\to\lambda_M`$ weakly by AF3. All sufficiently late terms have common ball bounds. Pass to any subsequential weak limit of $`\xi_{M_i}`$, possible by the uniform mass bounds. For each fixed $`a,\phi,t`$ in the small range, $`W_t(M_i)\to W_t(M)`$ by uniform support convergence in the defining data and homothetic sandwiches at an inball center. Upper semicontinuity of $`\Omega`$ therefore gives
$$
          \Omega(W_t(M))\ \ge\ \Omega(M)+t\lim_i\mathcal L_{M_i}(a,\phi)
                                                           -C t^2 .
$$
Both signs and (2) identify the limit on each $`C^2`$ test. This proves weak continuity and completes F16–17.

## 5. Two-body comparison of the vector measures

Use the notation of (4), and put $`E=\Omega(N)-\Omega(M)-\lambda_M(h_N-h_M)`$, $`\Delta=|N\triangle M|`$, $`d_0=d_H(M,N)`$. We first prove
$$
                        E\le C\Delta^2-c\|\xi_N-\xi_M\|_{-2}^2.              \tag{7}
$$
Suppose $`d_0`$ is small and fix the center $`o`$ of an inball of radius $`r`$ of $`M`$, so there are common ball bounds on $`M,N`$ and for $`W_t(N)`$ when $`|t|`$ is small and the tests have total norm at most one. For the moment let $`M`$ be smooth positively curved. For any nearby body $`V`$ with gauge $`Q`$ about $`o`$, the estimate in [MP9, §2, (9)–(11)](MP9-SecantTrace.md), retaining the full $`e`$ loss, is
$$
           \Omega(V)-\Omega(M)
                  \le -\int h_o(n)(Q(x(n)-o)-1)\,d\lambda_M(n)
                              + C |M\triangle V|^2 .                        \tag{8}
$$
Indeed use the first equality of MP9 (10), then its upper estimate, (11) and cell absorption as there, with the entire $`\int e\,d\lambda_M`$ moved to the left before absorption. This holds first for smooth positively curved $`V`$, then by smooth gauge approximation converging with area as in MP9 §2. Here the support point of $`M`$ is everywhere unique.

Take $`V=W_t(N)`$. For $`x=x(n)`$, test its gauge at the **old index** $`n`$ to obtain
$$
  -h_o(n)(Q(x-o)-1)
        \le \frac{h_o(n)}{h_o(n)+\delta(n)+t\phi_o(n)}
                       [\delta(n)+t(\phi(n)-a(n)\cdot x)],
                       \qquad \delta=h_N-h_M .
$$
This is at most $`\delta+t(\phi-a\cdot x)+Ct^2`$. Indeed the denominator is bounded away from zero, and subtracting the linear expression gives
$$
     -\frac{(\delta+t\phi_o)(\delta+t\phi_o-t a\cdot(x-o))}
                      {h_o+\delta+t\phi_o}\le C t^2
$$
by completing the square. In addition $`|M\triangle V|\le\Delta+C|t|`$ by the distance and ball bounds. Compare (8) to the lower estimate of F17 at $`N`$ to get
$$
     E+t\big(\mathcal L_N(a,\phi)-\mathcal L_M(a,\phi)\big)
                                      \le C\Delta^2+C' t^2.                 \tag{9}
$$
For general $`M`$ pass by its smooth inward flow, preserving uniform bounds after a slight relaxation. Use [AF1, F2](AF1-AffineFlow.md), AF3 and F16, in particular the weak convergence of both measures and convergence of areas. With $`\phi=0`$ choose a small fixed positive multiple of $`\mathcal L_N-\mathcal L_M`$ as $`t`$, possible uniformly by bounded masses. Absorb the quadratic and take the supremum over vector tests. This proves (7) for nearby pairs. For pairs a fixed distance apart, compactness gives a positive lower bound on $`\Delta`$, and all other terms are bounded. This proves (7) in general.

Combine (7) with [WD2, W6](WD2-PressureMoments.md), giving sufficiently small weight to (7) to absorb the positive multiple of $`\Delta^2`$. This proves (4). In the same compact convex wall with interior, stationary contact makes $`\lambda_M(h_N-h_M)\le0`$ and the analogous term in reverse nonpositive. Add (4) in both directions for the Lipschitz assertion.

As checks, taking $`a=0`$ gives the support variation of RL1 with $`D>0`$ a.e. For $`a(n)=L n,\ \phi=0`$, the body is $`(I+tL)^{-t}M`$, and (2) gives the expansion of $`\det(I+tL)^{-b}\Omega(M)`$. In particular (1) gives the matrix contact moment of AF4. The distinction between $`x(n)`$ and $`\bar x_M(n)`$ is necessary when a pressure is singular. The results give no general injectivity of the pair of pressure measures, or uniqueness of maximizers. Internal analytic argument only.

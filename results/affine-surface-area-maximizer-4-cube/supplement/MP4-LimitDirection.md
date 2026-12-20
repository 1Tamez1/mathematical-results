# Note MP4. A limiting second-variation test for global uniqueness, including rough stationary bodies

## 1. Statement

Let $`K`$ be a compact convex body with interior in $`\mathbb R^d,\ m=d-1\ge2,\ \beta=1/(m+2),\ \alpha=1-\beta,\ b=m\beta,\ k=db`$. Write
$$
  \Omega(L)=\int_{\partial L}\kappa_L^\beta\,dS,\qquad
  A(K)=\max_{L\subseteq K}\Omega(L),\qquad \mathcal M(K)=\arg\max_{L\subseteq K}\Omega(L)
$$
using a.e. generalized curvature and zero value on thin compact convex sets. Take nonempty compact convex subsets with the Hausdorff distance. For $`X,Y\subseteq K`$ in this space put
$$
              c_K(X,Y)=\sup_{\gamma:X\leadsto Y}\inf_{0\le t\le1}\Omega(\gamma(t))
$$
over continuous paths in this space. Say $`M`$ is stationary in $`K`$ if it has interior and the upper limit of $`(\Omega(V)-\Omega(M))/d_H(V,M)`$ for $`V\ne M`$ tending to $`M`$ inside $`K`$ is nonpositive.

**M10.** Suppose some sequence $`K_i\to K`$ of convex bodies has at least two distinct global maximizers in each $`K_i`$. Then there exist $`X,Y\in\mathcal M(K)`$ and an $`M`$ stationary in $`K`$ such that
$$
        2^{1-k}A(K)<\Omega(M)=c_K(X,Y)\le A(K),                              \tag{1}
$$
and at **every** interior origin of $`M`$ the nonzero direction test in §2 succeeds. The directions can depend on the origin. Here $`X=Y`$ is allowed, giving $`c_K(X,X)=A(K)`$. If $`K`$ itself has a tie, one can take $`X\ne Y`$.

**M11.** At a smooth positively curved $`M`$ the test is precisely existence of a nonzero $`H^2`$ gauge direction in the pressure kernel with nonnegative affine-area quadratic form. For general $`M`$ the test is intrinsic, with the global identities (4) below even across the possibly degenerate set. No pointwise trace of a rough direction against a singular measure is assumed.

**M12.** Consequently it suffices for uniqueness throughout a Hausdorff neighborhood of $`K`$ that at every stationary $`M`$ satisfying (1) for some $`X,Y\in\mathcal M(K)`$, the test fail at at least one interior origin. In particular one may test all stationary $`M`$ above the strict lower threshold in (1). If the maximizing family is connected, one need test only the maximizers. A unique optimizer passing this exclusion criterion needs no smoothness hypothesis for the neighborhood conclusion.

These are necessary conditions for ties and a sufficient criterion. No general sign of the quadratic form or unconditional uniqueness follows here.

## 2. Definition of the test

At an interior origin $`o`$ let $`P`$ be the homogeneous gauge of $`M-o`$, $`p=P|_{\mathbb S^m}`$,
$$
  y=\nabla_{\mathbb R^d}P(z)=p z+\nabla p,\qquad A=H(p)=\nabla^2_S p+pI,\qquad
  F=(\det A)^\beta,\quad w=p^{-m},\quad d\nu=w F\,d\omega .
$$
Here $`z`$ is the sphere variable, $`\omega`$ is ordinary area and gradients without a subscript are spherical. By [AF3, F7–9](AF3-FlowStationarity.md), $`p\in W^{2,1}`$, $`A>0`$ a.e. and $`F`$ is bounded. We will also use
$$
 \sqrt F\in H^1,\quad \int F(\operatorname{tr} A)^2\,d\omega<\infty,
 \quad \chi_N(A)\in H^1\quad(N\ge1),                                        \tag{2}
$$
proved in §4. Fix a smooth cutoff $`\chi`$ on $`[0,\infty)`$, equal to 1 on $`[0,1]`$ and 0 on $`[2,\infty)`$. Put
$`\chi_N(A)=\chi((\operatorname{tr}A+\operatorname{tr}A^{-1})/N)`$.
Let $`b_R`$ be smooth bounded scalar functions equal to the identity on $`[-R,R]`$, constant on each of the tails beyond $`[-2R,2R]`$, with uniformly bounded first derivatives, for positive integers $`R`$.

The test seeks $`u\in L^2(d\omega)`$ of norm one, a measurable tangent field $`V`$, and a measurable symmetric tangent matrix $`C`$, with
$$
 \int \big[\|C\|_{\rm F}^2+\langle A^{-1}V,V\rangle+
                   u^2\operatorname{tr}A^{-1}\big]\,d\nu<\infty ,
 \qquad [u]_s<\infty\quad(0<s<\beta)                                       \tag{3}
$$
where $`[u]_s`$ is the spherical fractional seminorm in [MP3 (4)](MP3-CompactDirections.md). Require the derivative identities of the next paragraph and the following pressure identity for every $`\Psi\in C^\infty(\mathbb R^d)`$:
$$
\begin{split}
0={}&\int\Big[(\beta\operatorname{tr}C-mu/p)\Psi(y)
          +2\beta V\cdot D\Psi(y)
          +\beta u\big(A:D^2\Psi(y)-m z\cdot D\Psi(y)\big)\Big]\,d\nu\\
   &+2\int w u \sqrt F\,\nabla\sqrt F\cdot D\Psi(y)\,d\omega .               \tag{4}
\end{split}
$$
Use ambient derivatives of $`\Psi`$, restricting the Hessian to the tangent space at $`z`$ for the contraction. Finally require
$$
  \int\left[m(m+1)(u/p)^2-2m\beta(u/p)\operatorname{tr}C
             +\beta^2(\operatorname{tr}C)^2-\beta\operatorname{tr}(C^2)\right]
           d\nu\ \ge0 .                                                      \tag{5}
$$
All terms are integrable by (2)–(3) and Cauchy–Schwarz.

The derivative identities are
$$
                       \nabla(Fu)=u\nabla F+F V                             \tag{6}
$$
in distributions and, in smooth local coordinates with metric $`g`$ and connection coefficients $`\Gamma`$, for all positive integers $`N,R`$,
$$
\begin{split}
 \partial_l\big(\chi_N(A)b_R(V_i)\big)
      ={}&b_R(V_i)\partial_l\chi_N(A)\\
       &+\chi_N(A)b'_R(V_i)
            \big[(A^{1/2} C A^{1/2})_{li}-u g_{li}+\Gamma^r_{li}V_r\big].    \tag{7}
\end{split}
$$
Use covariant components of $`V`$, the metric to interpret matrices as two-tensors, and weak derivatives of the products. It suffices to impose (7) in any one fixed smooth atlas. Equation (6) determines $`V`$ a.e., since $`F>0`$ a.e. Equation (7) then determines $`C`$ a.e., by taking the countable choices for which the cutoff is one and the scalar truncation is the identity at the point. In particular $`V,C`$ are not independent free variables. On an open patch where $`A,A^{-1}`$ are essentially bounded, (6) gives $`u\in H^1_{\rm loc}`$, $`\nabla u=V`$: divide $`Fu\in W^{1,1}_{\rm loc}\cap L^2_{\rm loc}`$ by $`F`$ using $`1/F\in H^1_{\rm loc}\cap L^\infty_{\rm loc}`$, by the product rule (or smooth bounded approximation of the reciprocal). Then (7) with cutoff one and $`R\to\infty`$ gives $`u\in H^2_{\rm loc}`$, $`C=A^{-1/2}H(u)A^{-1/2}`$.

## 3. Obtaining the critical level and smooth approximants

Use [MP1, M1–2 and §§3–4](MP1-MountainPass.md) and [MP2, M4–6](MP2-SmoothTies.md). For each $`K_i`$, take the forward MP2 construction and its subsequential limiting bodies. It yields $`X_i,Y_i`$ distinct maximizers in $`K_i`$ and $`M_i`$ stationary there with
$$
                            \Omega(M_i)=c_{K_i}(X_i,Y_i).
$$
Choose a common large ball strictly enclosing all walls. After subsequences $`X_i\to X,\ Y_i\to Y,\ M_i\to M`$. By monotonicity and homogeneity of $`A(K)`$, sandwiches by dilations at a fixed interior point of $`K`$ give $`A(K_i)\to A(K)`$. The path levels are bounded away from zero by MP1 (7) applied to $`X_i,Y_i`$. Upper semicontinuity gives $`X,Y\in\mathcal M(K)`$ and $`M`$ full dimensional, all inside $`K`$. By AF3, the class of bodies with concave affine normal flow arrival time is closed at full-dimensional limits, with continuous area and weakly continuous support pressure. Since $`M_i`$ belong to that class and their pressures are carried by $`h_{M_i}=h_{K_i}`$, the limit pressure is carried by $`h_M=h_K`$. Thus $`M`$ is stationary in $`K`$ and $`\Omega(M_i)\to\Omega(M)`$.

For the upper bound $`\Omega(M)\le c_K(X,Y)`$, take compact connected images of paths in $`K_i`$ approaching the path levels to within $`1/i`$. In the compact hyperspace of nonempty compact convex subsets of the common ball, pass to a Hausdorff limit of these images as compact sets. It is connected, contains $`X,Y`$, and every member is in $`K`$ with area at least $`\Omega(M)`$ by upper semicontinuity. Use the connected-set comparison in MP1 §3. Conversely take paths in $`K`$ approaching $`c_K(X,Y)`$, shrink about a fixed interior point by factors tending to 1 to fit into $`K_i`$, and join their endpoints to $`X_i,Y_i`$ respectively using MP1 (5). The additional paths have area at least $`A(K)-o(1)`$ since their endpoints converge with convergence of areas. This gives the other bound. The strict lower bound in (1) follows by MP1 §4 for the two maximizing bodies $`X,Y`$, also when they coincide. For a fixed tied $`K`$ simply use one MP2 construction there, repeating the same limiting bodies, so $`X\ne Y`$.

Fix any $`o\in\operatorname{int}M`$. Use a diagonal sequence $`L_i`$ of the smooth third solutions for the above limiting bodies from MP2. Namely, for each $`i`$ take the index in its own convergent subsequence sufficiently large to ensure
$$
 d_H(L_i,M_i)+|\Omega(L_i)-\Omega(M_i)|\le 1/i,\qquad
                   \|\epsilon g_\theta\|_{C^1(B_*)}\le1/i .
$$
All gauges use $`o`$ for the tail. The bodies have uniform ball bounds about $`o`$. In the notation of MP3 put
$$
 p_i=P_{L_i-o}|_{\mathbb S^m},\quad A_i=H(p_i),\quad F_i=(\det A_i)^\beta,\quad
 w_i=p_i^{-m},\quad d\nu_i=w_i F_i\,d\omega,\quad x_i=o+z/p_i.
$$
Write $`\tau_i=\alpha T_i(n_{L_i}(x_i))=P_i-\epsilon g_\theta(x_i)`$, with $`P_i=j a(x_i)\ge0`$, using the index $`j`$ and smooth convex penalty $`a`$ chosen for that wall. In particular $`\tau_i\ge-1/i,\ \int|\tau_i|\le C`$ by MP3 (6) at $`p_i`$.

Take the normalized $`H^2`$ directions $`u_i`$ from MP1 M3 with nonnegative full quadratic form, and $`C_i=A_i^{-1/2}H(u_i)A_i^{-1/2}`$. The estimates in MP3 §4 are uniform since the ball bounds are fixed, $`a(o)=0`$, and the tilt has the indicated small norm. More precisely choose $`\delta_i>0`$ tending to zero with $`L_i\subseteq o+(1+\delta_i)(K_i-o)`$, possible by proximity to $`M_i`$ and the uniform inball. By convexity and vanishing on $`K_i`$,
$`\nabla a(x_i)\cdot(x_i-o)\ge(1+\delta_i)a(x_i)/\delta_i`$.
Keeping the resulting negative term in MP1 (4) and using MP3 (2) gives
$$
 \int\big[\|C_i\|_{\rm F}^2+\langle A_i^{-1}\nabla u_i,\nabla u_i\rangle+
                     u_i^2\operatorname{tr}A_i^{-1}\big]\,d\nu_i
            +\delta_i^{-1}\int P_i u_i^2\,d\omega\le C .                    \tag{8}
$$
The left side of (5) at $`p_i,u_i,C_i`$ is at least $`-C/i`$, by the same upper bound on the volume part. By MP3 (4) the $`u_i`$ have a strongly convergent subsequence in $`L^2(d\omega)`$ with limit $`u`$ of norm one, and $`[u]_s<\infty`$ for the indicated $`s`$ by lower semicontinuity.

## 4. Convergence of matrices and rotation estimates

The assertions of this section work more generally whenever smooth positive-curvature $`L_i`$ with a uniform lower bound on $`T_i`$ converge with area convergence to a stationary $`M`$ as above. Use $`\int|\tau_i|\le C`$ and $`F_i\le C`$ from MP3. In particular the resulting estimates at any stationary $`M`$ are available by using its own inward affine normal flow at times decreasing to zero, by AF3 and [AF1, F2](AF1-AffineFlow.md).

By AF3 the limiting gauge $`p`$ lies in $`W^{2,1}`$ and $`A>0`$ a.e. Apply MP3 (6) at $`p_i`$ to $`p-p_i`$, legitimate by smooth approximation since each fixed coefficient there is smooth. By uniform convergence and the pressure mass bound,
$$
 \int w_i\big[F_i(1-b+\beta\operatorname{tr}(A_i^{-1} A))-F\big]\,d\omega
            \longrightarrow0.                                               \tag{9}
$$
Indeed the term due to $`H(p-p_i)`$ tends to zero by the identity, and $`\int w_i(F_i-F)\to0`$ by area convergence. The bracket is nonnegative by the concavity of $`(\det A)^\beta`$. Dividing it by $`F`$ gives
$$
              (1-b+\beta\operatorname{tr}D)(\det D)^{-\beta}-1,
                         \qquad D=A_i^{-1/2} A A_i^{-1/2}.
$$
It vanishes only at the identity by arithmetic-geometric mean and scalar strict concavity of $`t^b`$. It goes to infinity if $`\operatorname{tr}D\to\infty`$ or if the determinant tends to zero with bounded trace. Hence on a subsequence $`A_i\to A`$ a.e., using that the bracket tends to zero there and comparing the resulting quadratic forms. We also have $`y_i=p_i z+\nabla p_i\to y`$ a.e. by convergence of convex gauges at differentiability points of the limit.

Let $`R_t`$ range over the one-parameter rotations in the coordinate planes. At fixed $`i`$ write $`\dot p,\ddot p`$ for the derivatives at zero of $`p_i\circ R_t`$. The first is uniformly bounded. The second is bounded below uniformly by convexity of the homogeneous gauge and the uniform gradient bound, and has bounded $`L^1`$ norm since its integral is zero. The first-variation identity gives
$$
        D\Omega_{p_i}[\ddot p]=-\int\tau_i p_i^{-d-1}\ddot p\,d\omega\le C,
$$
using both the mass bound and the lower bound on $`\tau_i`$. Rotation invariance implies $`D^2\Omega_{p_i}[\dot p,\dot p]\ge-C`$. The matrix part of MP1 (4), absorbing the mixed term, now yields
$$
      \int F_i S_i^2\,d\omega\le C,\qquad
      S_i^2=\sum_{\rm rotations}
                       \|A_i^{-1/2} H(\dot p) A_i^{-1/2}\|_{\rm F}^2 .        \tag{10}
$$
Here the quadratic form used is just that of area.

The generating tangent fields $`Jz`$ for these rotations satisfy $`\sum Jz\otimes Jz=I`$ on the tangent space. Invariants of $`H(p_i\circ R_t)`$ are the corresponding invariants of $`A_i`$ composed with $`R_t`$. By logarithmic differentiation,
$$
 |\nabla\log F_i|+|\nabla\log\operatorname{tr} A_i|\le C S_i,
 \qquad |\nabla\chi_N(A_i)|\le C_N S_i
$$
with the latter derivative supported on a fixed compact subset of the positive definite cone for each $`N`$. Indeed for the trace bound use $`|\operatorname{tr}H(\dot p)|\le\operatorname{tr}A_i\,\|A_i^{-1/2} H(\dot p) A_i^{-1/2}\|_{\rm F}`$. It follows that $`\sqrt{F_i}`$ and each $`\chi_N(A_i)`$ are bounded in $`H^1`$ and converge weakly there to their a.e. limits.

Set $`I_i=\int F_i(\operatorname{tr}A_i)^2\,d\omega`$. Integrate $`\operatorname{tr}A_i=m p_i+\Delta p_i`$ against $`F_i\operatorname{tr} A_i`$. The Lipschitz bound and (10) give
$$
 I_i\le C\int F_i\operatorname{tr}A_i(1+S_i)\,d\omega
                       \le C' I_i^{1/2}.
$$
Thus (2) follows, and $`\sqrt{F_i}A_i\rightharpoonup\sqrt F A`$ weakly in $`L^2`$ by a.e. convergence.

## 5. Identifying the direction at low regularity

Return to (8). Take a weak $`L^2`$ limit
$$
                        \sqrt{F_i}\, C_i\rightharpoonup\sqrt F\, C .
$$
This defines $`C`$ a.e. since $`F>0`$. The matrix term of (5) is a negative definite quadratic form in $`C`$ by $`m\beta<1`$. Its upper semicontinuity under this weak convergence follows by lower semicontinuity of the corresponding squared norm, using also $`w_i\to w`$ uniformly. Both remaining terms converge by strong $`L^2`$ convergence of $`u_i`$, boundedness and a.e. convergence of $`\sqrt{F_i}`$, and weak convergence of the matrix variable. Consequently (5) holds.

We give details for convergence of the gradients, writing $`\partial_a`$ for local component derivatives on a buffered coordinate patch. For fixed $`N`$ let $`h_i=\chi_N(A_i)`$. On the support of $`h_i`$ and its derivative, $`A_i,A_i^{-1}`$ and $`1/F_i`$ are bounded by constants depending on $`N`$. Thus by (8) both $`\nabla u_i`$ and $`\nabla^2_S u_i=A_i^{1/2}C_i A_i^{1/2}-u_i I`$ have bounded $`L^2`$ norms restricted to that set. The products $`h_i\partial_a u_i`$ are bounded in $`W^{1,1}`$ locally. Indeed the only derivative term using $`\nabla h_i`$ is bounded in $`L^1`$ by Cauchy–Schwarz and (10). Compactness in local $`L^1`$ now gives a subsequence converging a.e. for all these products by countable extraction. This compactness also follows by the $`L^1`$ translation bound from the first derivatives and approximation on small cubes on buffered subpatches. Since $`\chi_N(A_i)\to\chi_N(A)`$ and the latter is one for large enough $`N`$ at a.e. point, $`\nabla u_i\to V`$ a.e. for a tangent field $`V`$. Fatou and weak lower semicontinuity prove (3).

The fields $`F_i\nabla u_i`$ converge strongly in $`L^1`$ to $`F V`$. Indeed their integrals in absolute value on any measurable set $`E`$ are bounded by
$$
   \left(\int_E F_i\langle A_i^{-1}\nabla u_i,\nabla u_i\rangle\right)^{1/2}
   \left(\int_E F_i\operatorname{tr}A_i\right)^{1/2}
      \le C |E|^{1/4},
$$
using §4. In $`\nabla(F_i u_i)=u_i\nabla F_i+F_i\nabla u_i`$, the first term passes distributionally by strong against weak $`L^2`$ convergence, proving (6).

To prove (7) differentiate $`h_i b_R(\partial_a u_i)`$. The first term passes weakly in $`L^2`$ since the scalar truncations are bounded and converge a.e. and $`\nabla h_i\rightharpoonup\nabla\chi_N(A)`$ weakly in $`L^2`$. For the second term write
$$
 \partial_l\partial_a u_i=(A_i^{1/2}C_i A_i^{1/2})_{la}
                      -u_i g_{la}+\Gamma^r_{la}\partial_r u_i .
$$
The term with $`C_i`$ passes weakly in $`L^2`$ because its coefficient after extracting $`\sqrt{F_i}C_i`$ is bounded on this cutoff and converges a.e. The last term with $`\partial_r u_i`$, after multiplication by the cutoff and bounded scalar derivative, converges a.e. and is bounded in $`L^2`$, which suffices. This proves (7) on every buffered patch. The proof uses no blanket $`H^2`$ assertion on the sphere for the limit.

## 6. Global pressure tests

The difficulty in taking the first variation against $`u_i`$ times a general multiplier is the factor $`A_i^{-1}`$. For a smooth ambient $`\Psi`$, use instead $`\psi_i(z)=\Psi(y_i(z))`$. Differentiating the ambient gradient of the homogeneous gauge gives $`d y_i(e)=A_i e`$ for a tangent vector $`e`$. Hence
$$
\begin{split}
 \nabla\psi_i &= A_i (D\Psi(y_i))_{\rm tan},\\
 A_i^{-1}:\nabla^2_S\psi_i
   &= A_i:D^2\Psi(y_i)-m z\cdot D\Psi(y_i)
                       +\nabla\log\det A_i\cdot D\Psi(y_i).                 \tag{11}
\end{split}
$$
Indeed in an orthonormal frame parallel at the point, differentiating $`A_i e`$ in ambient space has the extra normal component $`-\langle A_i e,e'\rangle z`$ in direction $`e'`$. The contraction of the tangential derivative of $`A_i`$ is the gradient of its log determinant by Codazzi.

Use MP3 (6) at $`p_i`$ with test $`u_i\psi_i`$, allowed by smooth approximation at fixed $`i`$. By (8) the pressure integral tends to zero, since
$$
          \int P_i|u_i|\le \left(\int P_i\right)^{1/2}
                            \left(\int P_i u_i^2\right)^{1/2}\to0
$$
and the signed perturbation is uniformly small. For the other terms use
$$
      H(u_i\psi_i)=\psi_i H(u_i)+u_i\nabla^2_S\psi_i
                              +2\operatorname{sym}(\nabla u_i\otimes\nabla\psi_i).
$$
Substitution of (11) gives exactly the left side of (4) at index $`i`$, since $`\beta F_i\nabla\log\det A_i=2\sqrt{F_i}\nabla\sqrt{F_i}`$. The test coefficients are uniformly bounded on the common bounded range of $`y_i`$ and converge a.e. The gradient term passes by strong $`L^1`$ convergence of $`F_i\nabla u_i`$. All others pass by strong $`L^2`$ convergence of $`u_i`$ and the stated bounded a.e. multipliers against the weak $`L^2`$ convergences of $`\sqrt{F_i}C_i,\sqrt{F_i}A_i,\nabla\sqrt{F_i}`$. This proves (4), finishing M10.

If $`M`$ is smooth positively curved, the end of §2 gives $`u\in H^2`$ globally with its usual derivatives. Here (11) and MP3 (6) for the limit itself say (4) is equivalent to
$$
                \int \alpha T(n_M(o+z/p))\,p^{-d-1}u\,\Psi(y)\,d\omega=0
                       \quad\text{for all }\Psi .
$$
The map $`z\mapsto y`$ is an embedding of the sphere onto the boundary of the polar of $`M-o`$, since the normal map of that smooth positively curved polar has it as inverse. Thus the tests distinguish all finite signed measures on the sphere, giving $`T(n_M(o+z/p))u=0`$ a.e. Conversely every nonzero $`H^2`$ direction with that pressure restriction and (5) passes the test upon normalization. This proves M11 in the smooth case, where (5) is the continuous quadratic extension of the gauge second variation of area.

M12 follows by contraposition. If the maximizing family is connected, its connected-set path value is $`A(K)`$ for any two of its members by MP1 §3. Hence (1) only invokes maximizers in that case.

## 7. Checks and limits

At a unit ball centered at the origin the last two terms in (11) reduce to the normal correction $`-m z\cdot D\Psi`$ and zero respectively. This is the ordinary spherical Laplacian of the restriction after including the first term. Constant $`\Psi`$ in (4) gives the vanishing first area variation in the direction. At a smooth positively curved body with positive pressure almost everywhere the test fails already by (4). In general, (5) is a necessary inequality for the limiting direction. A singular part of a distributional Hessian is not being inserted into (5), and equality or nonnegativity in (5) alone does not produce a tie.

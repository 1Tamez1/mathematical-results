# Note Elliptic. A maximizer need not be of elliptic type

In every fixed dimension $`d=m+1\ge3`$ there are smooth strictly convex walls K with positive Gauss curvature such that

* K itself is the **unique** maximizer of $`\Omega(L)=\int_{\partial L}\kappa_L^{1/(d+1)}\,dS`$ over all compact convex subsets, including nonsmooth and thin sets (value zero on the latter),
* $`f_K^{-1/(d+1)}`$ is **not** a support function, where $`f_K`$ is the surface area density in normal coordinates. At one normal the matrix of its spherical radii can have $`d-2`$ negative eigenvalues.

This answers negatively the **second** question attributed to Bárány on [p. 2 of Schneider, Affine surface area and convex bodies of elliptic type](https://home.mathematik.uni-freiburg.de/rschnei/Aff.surf.ell.type.pdf#page=2). His Theorem 1 proves the forward implication from elliptic type to unique self-maximality. It remains valid. The examples below rule out a route to general uniqueness by deducing elliptic type of an optimizer. They have only one maximizing shape.

## 1. A comparison with any smooth reference

Let $`\beta=1/(m+2),\ \alpha=1-\beta,\ b=m\beta,\ k=db,\ H(v)=\nabla^2_Sv+vI`$. Use unnormalized spherical area. Let M have smooth support h with $`B=H(h)>0`$ and contain the origin in its interior. In normal coordinates n put
$$
    D=\det B=f_M,\quad s=D^{-\beta},\qquad S=H(s),\qquad
                  T=\operatorname{tr}(B^{-1}S).                            \tag{E1}
$$
The sign convention gives $`T=m`$ on the unit sphere. Elliptic type for this smooth M is $`S\ge0`$, by restricting the Hessian of the degree-one extension of s to tangent planes. We will need only a positive lower bound for T.

Use the spherical gauge p of M and $`A=H(p)>0,\ F(A)=(\det A)^\beta`$. Indeed the homogeneous gauge is smooth away from zero by transversality. Its Hessian is positive definite on the tangent planes of its level sets by their curvature and has radial kernel by homogeneity. For any compact convex body L containing the same origin in its interior take its gauge q on the sphere and $`v=q-p`$. Then
$$
 \boxed{\quad \Omega(L)-\Omega(M)
 \le -\int \lambda v+
 (1-b)\int p^{-m}F(A)
       \big[(1+v/p)^{-a}-1+a\,v/p\big],\qquad a=m/(1-b).\quad}               \tag{E2}
$$
Here, with $`z`$ the radial direction and $`n=n(z)`$ the outer normal to M at $`z/p(z)`$, the density is
$$
 \lambda(z)=\alpha D(n)T(n)\, (z\cdot n)\,p(z)^{-2}
                                     |\det D_z n| .                         \tag{E3}
$$
The Jacobian is for spherical area. The last three factors after T are strictly positive. Uniform $`C^2`$ convergence of support functions to a fixed smooth positively curved body containing zero in its interior gives uniform upper and positive lower bounds for p, A, B and these factors. For example, the inverse normal-to-radial map is obtained by normalizing $`h n+\nabla h`$. Its tangential Jacobian is $`D(n)(n\cdot z)/|h n+\nabla h|^m`$. The derivative of the radial gauge is recovered from $`\nabla_{\rm amb}P(z)=n/h(n)`$, giving the asserted second derivative bounds.

**Proof.** By [Origins (O1)](Origins.md), $`\Omega(L)=\int q^{-m}F(C)`$ with C the a.e. density of the positive semidefinite matrix measure $`H(q)`$. The singular part of that measure is allowed. At each point use the supporting plane of the concave matrix function F at $`r A`$ with $`r=(p/q)^a`$. The coefficient of C is independent of q, since $`q^{-m} r^{b-1}=p^{-m}`$. Thus
$$
     q^{-m}F(C)\le p^{-m} DF(A):C+
                                 (1-b)p^{-m} F(A)(p/q)^a.                 \tag{E4}
$$
For completeness, $`DF(A):C=\beta F(A)\operatorname{tr}(A^{-1}C)`$, and applying arithmetic–geometric mean followed by the tangent bound for the b power proves this also for singular C. The coefficient $`p^{-m}DF(A)`$ is positive definite. Consequently integrating the first term against the **full** Hessian measure only increases the right side. Subtract the equality at $`q=p`$. The linear part is
$$
   \int p^{-m} DF(A):dH(v) - m\int p^{-m-1}F(A)v
                            = -\int\lambda v .                              \tag{E5}
$$

To verify (E5), first take smooth v and differentiate $`p+t v`$. These are positive strictly convex gauges for small $`|t|`$. At a fixed n the support derivative is $`-v(z)(n\cdot z)/p(z)^2`$ by the unique maximizer of $`(n\cdot z)/(p+t v)`$. The normal-to-radial change is smooth in t by positive curvature. For a support variation w, differentiate $`\Omega=\int D^\alpha`$ to obtain $`\alpha\int s\,\operatorname{cof}B:H(w)=\alpha\int w\,DT`$. Indeed H(h) is a Codazzi tensor by the sphere commutation formula. The divergence of its cofactor vanishes by antisymmetry, or by differentiating $`D B^{-1}`$ and using $`\nabla_i B_{jl}=\nabla_j B_{il}`$. Hence two integrations by parts move H to s. Changing variables gives exactly (E5). Both sides are distributions of order zero in v after moving derivatives onto the smooth coefficients. This proves the claimed identity for the continuous gauge difference with distributional Hessian, and completes (E2).

## 2. Strict local and global tests

Suppose $`T\ge\tau>0`$. For all $`L\subset M`$ sufficiently close to M in Hausdorff distance,
$$
                 \Omega(M)-\Omega(L)\ \ge\ c\int (q-p) .                    \tag{E6}
$$
In fact their gauges satisfy $`v\ge0`$, the bracket in (E2) is bounded above by $`a(a+1)(v/p)^2/2`$, and $`\lambda`$ has a positive lower bound. Thus the remainder costs at most $`C\|v\|_\infty\int v`$. The common interior ball and small uniform gauge difference follow by support comparison with small homothetic changes of M. Constants and the neighborhood in (E6) may be taken uniform over a $`C^2`$-small family about a fixed smooth positively curved reference, subject to the same lower bound on T. No uniform bounds on third or fourth derivatives are needed here. Strict inequality holds for every proper subset in that neighborhood.

Conversely, self-maximality of a smooth positively curved M forces $`T\ge0`$, since a nonnegative smooth v in (E5) gives a feasible inward variation. It need not force $`S\ge0`$.

Here is the useful global form. Let $`M_j`$ be smooth positively curved bodies with $`T_j\ge\tau>0`$ and supports tending in $`C^2`$ to those of a smooth positively curved $`M_0`$ which uniquely maximizes affine area inside itself. For all sufficiently large j, $`M_j`$ **uniquely maximizes inside itself**. Otherwise choose a subsequence and distinct $`L_j\subset M_j`$ with $`\Omega(L_j)\ge\Omega(M_j)`$. Any Hausdorff limit L lies in $`M_0`$ and by [compact upper semicontinuity](Compactness.md) and $`C^2`$ convergence has $`\Omega(L)\ge\Omega(M_0)`$. Hence $`L=M_0`$. This forces $`d_H(L_j,M_j)\to0`$, contradicting the uniform (E6). For $`M_0`$ the unit ball the required strictness follows either by the affine isoperimetric inequality and volume, or Schneider's Theorem 1. This argument tests **all** compact convex L.

## 3. Explicit counterexamples

Fix an orthonormal basis of $`\mathbb R^{m+1}`$ and write $`z_i=n\cdot e_i`$ in **normal** coordinates in this section. Choose $`1\le r\le m-1`$, $`1<\gamma<m/r`$. For positive integers N take
$$
           h_N(n)=1+\frac{\gamma}{\beta N^4}
                           \sum_{i=1}^{r}\cos(N z_i).                       \tag{E7}
$$
It is a positive support with $`H(h_N)=I+O(N^{-2})>0`$ for large N. To make the example noncentrally symmetric one can add $`N^{-5}z_{m+1}^3`$. The odd part of a translate of a centrally symmetric support is linear and this one is not. All estimates below allow this addition.

With $`v_i=\nabla_S z_i,\ |v_i|^2=1-z_i^2`$, direct expansion gives
$$
 \begin{split}
 B_N&=I-\frac{\gamma}{\beta N^2}
                   \sum_i\cos(Nz_i)v_i\otimes v_i+O(N^{-3}),\\
 s_N&=1+\frac{\gamma}{N^2}\sum_i|v_i|^2\cos(Nz_i)+O(N^{-3}),\\
 S_N&=I-\gamma\sum_i |v_i|^2\cos(Nz_i)v_i\otimes v_i+O(N^{-1}),\\
 T_N&=m-\gamma\sum_i |v_i|^4\cos(Nz_i)+O(N^{-1})
                                  \ \ge\ m-\gamma r+O(N^{-1}).             \tag{E8}
 \end{split}
$$
The errors on the first two lines have derivatives of orders $`j=0,1,2`$ bounded by $`C_jN^{-3+j}`$. Indeed two differentiations of the support give the displayed leading term plus products with at most one factor N on the trigonometric functions. The nonlinear Taylor remainder in $`(\det B)^{-\beta}`$ is quadratic in $`B-I`$ with smooth bounded coefficients on this compact matrix range. Differentiating it up to twice gives $`O(N^{-4+j})`$. These estimates are uniform on the sphere and justify the last two lines.

The strict margin $`m-\gamma r`$ gives the hypothesis of §2. At $`n=e_{m+1}`$, $`v_i=e_i`$ and every cosine equals one. The restriction of $`S_N`$ to their r-dimensional span is $`(1-\gamma)I+O(N^{-1})`$, negative definite for large N. Thus (E7) proves both assertions including $`r=d-2`$. The latter is the largest possible number of strictly negative directions at any one point of a smooth positively curved self-maximizer by the necessary trace condition. The separation starts precisely at $`d=3`$. In $`d=4`$, $`r=2,\ \gamma=5/4`$ gives a trace margin $`1/2`$ and two limiting negative eigenvalues $`-1/4`$.

The construction also applies about **any** smooth positively curved reference with $`S_0>0`$, without closeness to an ellipsoid. It uniquely maximizes inside itself by Schneider. At a fixed normal choose a $`B_0`$-orthonormal basis $`u_i`$ diagonalizing $`S_0`$, with positive entries $`\ell_i`$. Take local smooth functions $`\tau_i`$ vanishing there with $`d\tau_i=B_0u_i`$ at that point. Choose $`c_i>\ell_i`$ for $`1\le i\le r<m`$ with $`\sum c_i<T_0`$ there. Add to $`h_0`$ the terms
$$
  \frac{\chi\, c_i}{N^4\beta s_0 \rho_i^2}\cos(N\tau_i),
               \qquad \rho_i=d\tau_i^{\mathsf T}B_0^{-1}d\tau_i,
$$
with smooth cutoff $`0\le\chi\le1`$ equal to one near the point and supported where the $`\rho_i`$ are positive and $`T_0>\sum c_i`$. Extend the additions by zero. The same expansion gives
$`S_N=S_0-\sum_i\chi c_i\cos(N\tau_i)\,d\tau_i\otimes d\tau_i/\rho_i+O(N^{-1})`$.
Taking the trace against $`B_N^{-1}`$ leaves a positive uniform margin. At the point the chosen r directions are negative. Section 2 applies verbatim.

## 4. Selection in the unrestricted lattice model

For each **fixed** wall K just constructed, choose uniformly among geometrically distinct polytopes with vertices in $`K\cap n^{-1}\mathbb Z^d`$, with no labeling or zonotope restriction. With $`\tau_d=d(d-1)/(d+1)`$, [LatticeGlobal (LP1)–(LP3)](LatticeGlobal.md) gives
$$
 \lim n^{-\tau_d}\log\#\mathcal P(K,n)=\mathfrak p_d(0)\Omega(K),
 \quad
 \limsup n^{-\tau_d}\log\Pr\!\left[
   \max\{d_H(P,K),d_H(V(P),\partial K)\}\ge\epsilon\right]<0
                     \qquad(\epsilon>0).                                    \tag{E9}
$$
Indeed the closed bad set has a strict deficit by compactness, upper semicontinuity and the unique optimizing pair. For the latter, (LP2) forces the sites to contain all extreme points and lie on the boundary. All boundary points here are exposed. Multiply the deficit by the strictly positive unweighted lattice pressure and subtract the unrestricted denominator. Equivalently, if one only uses [Rigidity §1](Rigidity.md), the extreme points are dense at every maximizing hull. The argument works with either dimension convention for the count in (LP1). It does not choose N as a function of n, give shrinking rates, or identify the continuous sampling constant. This is a consequence of the separate analytic counting input. No probabilistic input is needed for (E2)–(E8).

## 5. Checks and scope

Reproduce the argument by checking the coefficient in (E4), the sign of the discarded singular contribution in the upper bound, the normal-to-radial derivative in (E5), and then (E8) at both a common cosine maximum and all other points. The constant in (E6) must survive large fourth derivatives whenever T retains a positive lower bound. Replacing the two-derivative error control on the s expansion by a uniform value bound would invalidate (E8). A nonpositive trace anywhere would defeat the sufficient test. Positive trace alone has not been shown sufficient for a global maximum in an arbitrary wall.

Notes Origins and Compactness supply (O1) and the compactness and counting inputs below. I checked the separate boundary case in Schneider's definition on p. 2 and the conditional role of elliptic type in the three-dimensional result in Note [Uniqueness](Uniqueness.md). Neither the three-dimensional uniqueness proof nor the near-ball uniqueness theorem implies that the optimizer equals the wall. The test here answers that latter question for this family directly. [Hoehner, §1, p. 2](https://arxiv.org/pdf/2103.00294#page=2) discusses the planar and forward results. [Bárány, Bureaux and Lund, §6, Question 1](https://arxiv.org/pdf/1610.06400#page=17) concerns unrestricted grid polytopes. The hypotheses here do not cover general walls in that question. Proofs in this note are analytic, without a machine-verification or exhaustive prior-art claim.

Inputs: Note [Compactness](Compactness.md), Note [Origins](Origins.md), Note [LatticeGlobal](LatticeGlobal.md), Note [Rigidity](Rigidity.md).

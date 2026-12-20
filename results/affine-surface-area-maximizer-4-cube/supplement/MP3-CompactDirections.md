# Note MP3. Compactness of second-variation directions under a lower affine mean curvature bound

## 1. Statements

Put $`m=d-1\ge2,\ \beta=1/(m+2),\ \alpha=1-\beta,\ b=m\beta`$, and use ordinary area on $`\mathbb S^m`$. Let $`L\subset\mathbb R^d`$ be smooth with positive Gauss curvature, convex, and satisfy fixed ball bounds
$`r\mathbb B\subseteq L-o\subseteq R\mathbb B`$, $`0<r<R`$. Write
$$
  H(v)=\nabla^2_S v+vI,\qquad
  h=h_{L-o},\quad B=H(h),\quad T=\operatorname{tr}(B^{-1}H((\det B)^{-\beta})).
$$
Assume
$$
                             T\ge-\Lambda,\qquad \Lambda\ge0.               \tag{1}
$$
Use the gauge of $`L-o`$ with spherical restriction $`p`$ and put
$$
  A=H(p),\quad F=(\det A)^\beta,\quad w=p^{-m},\quad d\nu=w F\,d\omega,
  \qquad C_u=A^{-1/2}H(u)A^{-1/2},\quad E(u)=\int\|C_u\|_{\rm F}^2\,d\nu .
$$
Thus $`\nu`$ is affine area in radial coordinates. At $`z\in\mathbb S^m`$ let $`X=o+z/p(z)`$, $`n=n_L(X)`$ and $`\tau(z)=\alpha T(n)`$. Use ordinary $`L^2(d\omega)`$ norms unless indicated. Constants in M7–8 depend only on $`m,r,R,\Lambda`$ and specified extra parameters.

**M7.** Every $`u\in H^2(\mathbb S^m)`$ satisfies
$$
 \int\big[ F\langle A^{-1}\nabla u,\nabla u\rangle+
             (F\operatorname{tr}A^{-1}+\tau_+)u^2\big]\,d\omega
      \le C\big(\|u\|_2^2+\|u\|_2 E(u)^{1/2}\big)=:C D(u).                 \tag{2}
$$
Moreover $`F\le C`$, and for any $`\eta>0`$,
$$
 \|u\|_2^2\le\eta E(u)+C_\eta\int u^2\,d\nu.                               \tag{3}
$$

**M8.** For every $`0<s<\beta`$,
$$
  [u]_s^2:=\int\!\!\int
  \frac{|u(x)-u(y)|^2}{\operatorname{dist}_S(x,y)^{m+2s}}\,
        d\omega(x)\,d\omega(y) \le C_s D(u).                                \tag{4}
$$
In particular a family with bounded $`E(u)+\int u^2\,d\nu`$ is precompact in **ordinary** $`L^2`$, even as the bodies and origins vary with these uniform bounds. When $`\|u\|_2=1`$ and $`E(u)`$ is bounded, $`\int u^2\,d\nu`$ is bounded away from zero.

**M9.** Apply M7–8 to the convergent subsequence of third solutions in [MP2, M5–6](MP2-SmoothTies.md), at a fixed interior origin of the limit body. For any choice of normalized directions with nonnegative quadratic form there, a further subsequence satisfies
$$
 u_j\longrightarrow u\text{ strongly in }L^2(d\omega),\qquad \|u\|_2=1,
 \qquad\liminf_j\int u_j^2\,d\nu_j>0.                                     \tag{5}
$$
The dimension of any linear subspace of $`H^2`$ on which the MP2 quadratic form is nonnegative is bounded uniformly along the sequence. Its elements are distinguished by a fixed finite set of linear $`L^2`$ tests.

The statement about third solutions is conditional on the MP2 construction from two distinct global maximizers of enclosed affine area. This note gives compactness of the directions, without assuming uniform ellipticity or asserting that $`u\in H^2`$ at a rough limit.

## 2. First variation and shifts

The ball bounds give uniform positive lower and upper bounds on $`p`$ and a Lipschitz bound. To bound $`F`$, start inward affine normal flow at $`L`$. By [AF1, §4, (2)](AF1-AffineFlow.md) the minimum of $`T`$ does not decrease. Thus $`e^{\beta\Lambda t}`$ times the inward speed at each fixed normal is nondecreasing. By inball comparison there is a uniform positive time interval before extinction. Integration of the speed at a fixed normal on this interval is bounded by the diameter bound, so the speed $`\kappa_L^\beta`$ at time zero is uniformly bounded. Radial ordinary area has uniformly bounded Jacobian by the gauge bounds, giving $`F\le C`$.

For every smooth test $`\phi`$ the first variation identity is
$$
   \int\big[\beta w F A^{-1}:H(\phi)-m w F\phi/p+
                     \tau p^{-d-1}\phi\big]\,d\omega=0 .                     \tag{6}
$$
Indeed use the smooth area variation in gauge coordinates for the first two terms. In support coordinates its derivative is $`\int\alpha T\dot h\,dS`$ by [AF3, F7, (1)](AF3-FlowStationarity.md) in the nonnegative case, with the same calculation for arbitrary sign by integrating the divergence-free cofactor of $`H(h)`$ twice against $`(\det B)^{-\beta}`$. The normal velocity is $`-\phi(z)\langle z,n\rangle/p^2`$ and the radial area factor is $`p^{-m}/\langle z,n\rangle`$, giving (6). In particular $`\int\tau_+\le C`$ by testing with $`p`$ and using (1).

Let $`\ell(z)=a\cdot z`$ with $`|a|\le1/(2R)`$, and $`q=p+\ell`$. Then $`q`$ has uniform positive bounds and $`H(q)=A`$. For smooth $`u`$, put $`v=u/q`$. The exact identity
$$
                H(u^2/q)=2vH(u)-v^2 A+2q\,\nabla v\otimes\nabla v
$$
in (6) gives
$$
 2\beta\int q\langle A^{-1}\nabla v,\nabla v\rangle\,d\nu
 +\int \tau p^{-d-1}qv^2\,d\omega
     =\int[(b+m q/p)v^2-2\beta v\operatorname{tr}C_u]\,d\nu .              \tag{7}
$$
Thus the gradient term and the positive part of the second integral are bounded by $`C D(u)`$, by Cauchy–Schwarz, (1) and the upper bound on $`F`$.

Use (7) for $`q=p`$ and for $`q=p+\ell_i`$ with $`\ell_i(z)=z_i/(2R)`$, $`1\le i\le d`$. Subtracting the bounded gradient expressions $`q\nabla(u/q)=\nabla u-u\nabla\log q`$ in the $`F A^{-1}`$ norm gives a bound $`C D(u)`$ for
$$
              \int F u^2\langle A^{-1}\nabla(\ell_i/p),
                                        \nabla(\ell_i/p)\rangle\,d\omega .
$$
Indeed $`\nabla\log(q/p)=(p/q)\nabla(\ell_i/p)`$. The gradients in this display span uniformly, since for every tangent vector $`e`$,
$$
       \sum_i|\partial_e(\ell_i/p)|^2
       =(2R)^{-2}\big[p^{-2}|e|^2+p^{-4}|\partial_e p|^2\big].
$$
This proves the inverse trace bound. The gradient of $`u`$ itself now has the claimed bound by (7) for $`p`$ and the Lipschitz estimate. This proves (2). All these estimates pass by smooth approximation in $`H^2`$ for each fixed body.

Since $`F\operatorname{tr}A^{-1}\ge m F^{-2/m}`$, (2) gives
$$
                  \int_{\{F\le t\}}u^2\,d\omega\le C t^{2/m}D(u).            \tag{8}
$$
On the complement use $`C t^{-1}\int u^2\,d\nu`$ instead. Absorbing the small multiple of $`\|u\|_2^2`$ and using Young's inequality proves (3) for the desired $`\eta`$.

## 3. Truncating the small determinant region

Write
$$
           U=\operatorname{cof} A,\qquad Z=wF^{-d}.
$$
Thus $`ZU=wF A^{-1}`$, $`Z\ge c>0`$. The cofactor has zero divergence because $`H(p)`$ is a Codazzi tensor on the unit sphere, as follows by commuting covariant derivatives with its curvature tensor. Equivalently differentiate the alternating formula for the cofactor and interchange the two derivative indices using Codazzi. From (6),
$$
         U:H(Z)=\beta^{-1}\big[m wF/p-\tau p^{-d-1}\big]\le C .            \tag{9}
$$
The bound is one-sided and independent of $`\sup\tau`$.

For every $`\delta>0`$ test (9) with $`Z^{-\delta}u^2`$ and integrate once by parts. With $`U[\xi]=\langle U\xi,\xi\rangle`$, this gives
$$
\begin{split}
 \delta\int Z^{1-\delta} U[\nabla\log Z] u^2
       +\int Z^{1-\delta}\operatorname{tr}U\,u^2
    &\le C_\delta\|u\|_2^2
        +2\int Z^{1-\delta}u\langle U\nabla\log Z,\nabla u\rangle\\
    &\le C_\delta D(u)+\frac\delta2
                       \int Z^{1-\delta}U[\nabla\log Z]u^2 .
\end{split}                                                                \tag{10}
$$
All integrals here are with $`d\omega`$. We used (2) and $`Z^{1-\delta}U\le C_\delta F A^{-1}`$ as quadratic forms. One may first take smooth $`u`$ and then approximate at fixed $`L`$.

Choose a fixed smooth cutoff $`\chi`$ with values in $`[0,1]`$, equal to 1 on $`[0,1]`$ and 0 on $`[2,\infty)`$, and let $`u_t=\chi(t^d Z)u`$, $`0<t\le1`$. Where the cutoff differs from 1, $`F\le C t`$, and on its support $`F\ge c t`$. On the transition the derivative is bounded by $`C|\nabla\log Z|`$. Using (8), (2) and the absorbed form of (10) gives
$$
       \|u-u_t\|_2^2\le C t^{2/m}D(u),\qquad
       \int\langle A^{-1}\nabla u_t,\nabla u_t\rangle\,d\omega
                                \le C_\delta t^{-1-d\delta}D(u).              \tag{11}
$$

On any unit-speed geodesic $`z(l)`$, $`0\le l\le\rho\le\pi`$, one has
$$
 \int_0^\rho\langle A\dot z,\dot z\rangle\,dl
   =(p\circ z)'(\rho)-(p\circ z)'(0)+\int_0^\rho p(z(l))\,dl\le C .
$$
It follows by weighted Cauchy–Schwarz that for any smooth $`V`$
$$
      |V(z(0))-V(z(\rho))|^2
          \le C\int_0^\rho\langle A^{-1}\nabla V,\nabla V\rangle(z(l))\,dl .
$$
Average on frames $`(z(0),\dot z(0))`$ with the rotation-invariant probability law. Each $`z(l)`$ is uniform by rotation invariance. Apply this bound to $`u_t`$ by approximation, and use (11) for both endpoint errors. For $`0<\rho\le1`$ we obtain
$$
 \mathbb E |u(z(0))-u(z(\rho))|^2
       \le C_\delta \big[t^{2/m}+\rho t^{-1-d\delta}\big]D(u)
       \le C'_\delta \rho^{2/(m+2+md\delta)}D(u),                           \tag{12}
$$
choosing $`t=\rho^{m/(m+2+md\delta)}`$. For any $`s<\beta`$ positive take $`\delta`$ so small that the exponent exceeds $`2s`$. Spherical polar integration near zero, with factor bounded by $`C\rho^{-1-2s}`$ after including the denominator of (4), now proves (4). The portion away from zero costs at most $`C_s\|u\|_2^2`$.

To see compactness directly take maximal $`\rho`$-separated points and partition the sphere into nearest-center cells, breaking ties measurably. Each cell has area at least $`c\rho^m`$ and diameter at most $`2\rho`$. The $`L^2`$ squared error from projection onto the cell averages is at most $`C_s\rho^{2s}[u]_s^2`$ by integrating pair differences on each cell. Finite-dimensional approximation together with (3) and (4) proves the stated precompactness. Formula (3) with small fixed $`\eta`$ gives the weighted lower bound.

## 4. Application to the third solutions

In MP2, $`\tau=j a(X)-\epsilon_j g_{\theta_j}(X)`$ is bounded below uniformly. Put $`f_j=-j a+\epsilon_j g_{\theta_j}`$ as in that source. For each sufficiently large index the origin is in the common inball centered there and also in $`K`$. Thus
$$
                  (d+1)f_j(X)+\nabla f_j(X)\cdot(X-o)\le C\epsilon_j ,
$$
using convexity of $`a`$, $`a(o)=0`$, and the fixed smooth bounds on $`g_\theta`$. In [MP1 (4)](MP1-MountainPass.md) the two matrix-square terms together are at most $`-\beta(1-m\beta)\|C_u\|_{\rm F}^2`$ in the affine-area integrand. Absorb the mixed term by Young's inequality. Nonnegativity of the full quadratic form implies
$$
                      E(u)\le C\bigg(\int u^2\,d\nu+\epsilon_j\|u\|_2^2\bigg)
                           \le C'\|u\|_2^2                                  \tag{13}
$$
for each such direction, by the upper bound on $`F`$. Hence M8 yields (5). By (4) and (13) choose a single cell partition so fine that all such directions have squared approximation error at most $`\|u\|_2^2/2`$. The cell averages give an injective map on any linear subspace with nonnegative form. This proves M9.

## 5. Checks and limits

For the unit ball at its center, $`p=1,\ A=I,\ F=1,\ T=m`$, and (7) for $`q=p`$ reduces to integration by parts of the spherical Laplacian. For a first harmonic $`u`$, $`H(u)=0`$, so the lower-order norm in $`D(u)`$ is necessary. A bound for the gradient of $`u/p`$ alone does not immediately control the $`u^2\operatorname{tr}A^{-1}`$ term. The simultaneous shifts in (7) supply that term, including at a small eigenvalue. The proof of (4) uses only a lower bound for $`T`$, with no uniform bound on its derivatives. The endpoint $`s=\beta`$ and optimal exponents are left open. No existence of distinct maximizers or general uniqueness is inferred.

# Note X1. One-sided coercivity at flat contacts and transverse intersection of maximizers

## 1. Statements

Use a cube or regular simplex $`K`$ of inradius one centered at zero in dimension $`d=m+1\ge4`$, with unit facet normals $`E`$ and reflection group $`G`$. Use generalized affine area $`\Omega`$ on compact convex bodies, zero on thin sets. A stationary body in a wall is a convex subset with interior satisfying the first-order condition Note [J1](J1-Stationary.md) (1). In formulas with gauges $`p_M`$ and supports $`h_M`$ we use the origin and positive degree-one homogeneity. Put
$$
 a=m^2/2,\quad \beta=1/(m+2),\quad\alpha=1-\beta,\quad
 A_p=\nabla^2_Sp+pI,\quad F(A)=(\det A)^\beta,\quad
 J(p)=\int_{\mathbb S^m}p^{-m} F((A_p)_{\rm ac})\,d\omega .
$$
Thus $`J(p_M)=\Omega(M)`$. Take ordinary spherical area for the norms below. Use $`\Phi(t)=t^2`$ for $`m=3`$, $`t^2/(1+\log^+(1/t))`$ for $`m=4`$, $`t^{m/2}`$ for $`m>4`$, with $`\Phi(0)=0`$.

**X1.** At any stationary $`M`$ in $`K`$ put $`p=p_M,\ Q=J''(p)`$. Use the energy space $`\mathcal E`$ and extension of $`Q`$ from Note [J2](J2-Critical.md) §2. The norm uses $`H^2`$ on a compact core and $`H^2(d\tau\,d\theta)`$ of $`r^{-a/2}u(n+r\theta)`$ at each end $`n\in E,\ \tau=-\log r,\ \theta\in\mathbb S^{m-1}\subset n^\perp`$. There are $`c,\eta>0`$ such that
$$
 -Q(u,u)\ge c\|u\|_{\mathcal E}^2\qquad(u\in\mathcal E)
 \quad\text{if}\quad |u|\in\mathcal E
 \quad\text{or}\quad
        \min(\|u_+\|_2,\|u_-\|_2)\le\eta\|u\|_2.                          \tag{1}
$$
In particular every nonzero $`u\in\mathcal E`$ smooth to order two on $`D=\mathbb S^m\setminus E`$ with $`Q(u,u)\ge0`$ has a transverse zero on $`D`$. If invariant it has one in **each** open chamber. A transverse zero here means that the spherical gradient there is nonzero.

**X2.** Consider any one of the Note [J2](J2-Critical.md) charts $`P=P(k,z)`$ at $`M`$, with moments $`\ell(P-p)=k,\ V(k,z)=J(P)`$ and $`\Lambda=\nabla_k V`$. Here $`K(z)=\{X:(n+z_n)\cdot X\le1,\ n\in E\}`$ changes only the original planes. Use its contact rays $`Z_n`$ normalized by $`n\cdot Z_n=1`$ for the chart member. Put
$$
       I(q)=J(q)-\Lambda\cdot\ell(q-p).
$$
For all sufficiently small $`k,z`$ and all gauges $`q`$ of convex subsets of $`K(z)`$ sufficiently close to $`p`$ uniformly, write $`w=q-P`$. There are uniform $`c,\eta>0`$ on these neighborhoods such that
$$
 \min(\|w_+\|_2,\|w_-\|_2)\le\eta\|w\|_2
 \quad\Longrightarrow\quad
 I(P)-I(q)\ge c\left[\Phi(\|w\|_\infty)+\|w\|_{H^1}^2
                                    +\sum_{n\in E} w(Z_n)\right].        \tag{2}
$$
Moreover $`I`$ increases strictly along the straight gauge path from $`q`$ to $`P`$ if they differ under this hypothesis. Neither equal moments nor symmetry of $`q`$ is assumed. In particular every stationary body for these walls is a strict local maximum in itself. At stationary members there is no multiplier term in (2). The chart may also contain nonstationary members.

**X3.** Let $`H,H'`$ be *arbitrary* convex walls sufficiently close to $`K`$. For any two distinct global maximizers $`M,N`$ in $`H,H'`$ respectively, put
$$
          \Delta=|M\triangle N|,\qquad d_H(H,H')\le\Delta^2                \tag{3}
$$
using symmetric-difference volume and imposing the displayed wall-error hypothesis. This includes a common wall. In each original open chamber the two boundaries intersect transversely in radial coordinates. The two support functions cross transversely there too, possibly at other directions. Quantitatively, take either difference
$`b=p_N-p_M`$ or $`b=h_N-h_M`$. In each chamber there is a spherical ball of fixed radius $`\delta>0`$ with closure in the chamber away from $`E`$, with center $`u`$ such that
$$
             b(u)=0,\qquad |\nabla_S b(u)|\ge c\Delta,\qquad
                   \|b\|_{C^2(\overline B(u,\delta))}\le C\Delta.          \tag{4}
$$
All three constants are independent of the pair and walls. For stationary bodies instead of maximizers, (4) still holds under (3) if $`\Delta`$ is sufficiently small.

These are restrictions conditional on the existence of the stated pairs or directions. They do not decide whether such maximizers are unique.

## 2. Passing the one-sided squares through flat contacts

We use the local calculation of Note [OS1](OS1-OneSided.md) §§2–3, especially (6), and its absolute-value argument. A global smooth positive-curvature assumption there is unavailable here. Note [J1](J1-Stationary.md) gives strict convexity, unique normals, positive curvature and analyticity off the contacts, with contacts and their normals both indexed by $`E`$. On $`D`$ in normal coordinates write
$$
  h=h_M,\quad B=A_h,\quad s=(\det B)^{-\beta},\quad
  R=B^{-1}A_s,\quad g=B/s,\quad d\rho=s\det B\,d\omega .
$$
Free stationarity gives $`\operatorname{tr}R=0`$ there. Write $`z(n)`$ for the radial direction of the support point of normal $`n`$, a diffeomorphism of $`D`$. The support velocity of a compactly supported free gauge variation $`u`$ is
$`\psi=-h(u/p)\circ z`$, by differentiating the maximum of $`n\cdot z/p(z)`$. For smooth such $`u`$ the support acceleration is also supported on a compact free set, by strictness of the maximizing direction and the free diffeomorphism. Indeed the varied gauge agrees with the original near the poles, and the same open normal patches at the unchanged points persist. Its pairing with the first variation vanishes. Thus $`Q(u,u)`$ is precisely the support quadratic form $`\mathcal Q(\psi)`$ of Note [OS1](OS1-OneSided.md). This also follows by differentiating only on a buffered free set containing the changes. The equality extends to $`H^2`$ variations supported on a fixed compact free set by approximation on a larger one.

Take $`u\ge0`$ in $`\mathcal E`$. On $`D`$ put $`v=h(u/p)\circ z/s\ge0`$. In the formulas for $`v`$, use $`g`$ for all metric operations. For compact free support the nonnegative decomposition Note [OS1](OS1-OneSided.md) (6), dropping two squares, gives
$$
 -Q(u,u)\ge\frac{\alpha\beta}{m}
       \int_D\left(\Delta_g v-\alpha\frac{|\nabla_g v|^2}{v}\right)^2\,d\rho .
                                                                         \tag{5}
$$
We have reversed the harmless overall sign of the velocity. The quotient is zero on $`v=0`$. For this application the proof of that decomposition needs only the local connections on $`D`$, their divergence identities with compact support and the vanishing trace on this open set. All regularizations of the denominator and the truncated vector fields in that proof still have zero flux near the ends. Smooth nonnegative approximations on compact patches can be obtained by a nonnegative partition and local convolution. Thus the $`H^2`$ quotient argument there applies as well. If $`v`$ is constant on any open patch, the *first* square in Note [OS1](OS1-OneSided.md) (6) on that patch is $`v^2|R|_g^2`$, with coefficient $`\alpha`$ in $`-Q`$.

For general $`u\ge0`$ multiply by smooth compact free cutoffs $`0\le\chi_j\le1`$ tending to one on compact subsets, equal to one there eventually. Use translates in each end cylinder with bounded derivatives through order two. Then $`u_j=\chi_j u\to u`$ in $`\mathcal E`$. Write $`v_j`$ for the associated nonnegative functions. The bound
$$
                    \|v_j\|_{L^2(d\rho)}\le C\|u\|_{\mathcal E}            \tag{6}
$$
is uniform. Indeed in gauge directions the measure is $`p^{-m}F(A_p)\,d\omega`$, by the two parametrizations of the same affine area on the free set. The normal speed $`s`$ is the Euclidean Gauss curvature to the power $`\beta`$. The area element in the radial parametrization stays bounded above and below, so $`s\circ z^{-1}\asymp F(A_p)\asymp r^{a-m}`$ near each pole by Note [J1](J1-Stationary.md) (4). Accordingly the integrand in cylinder measure is bounded by $`C r^{2m}|r^{-a/2}u_c|^2`$, using the degree-one chart $`u_c=u(n+r\theta)`$.

By continuity $`Q(u,u)\le0`$. In case of equality, (5), (6) and integration by parts against $`v_j`$ give
$$
 (1+\alpha)\int |\nabla_g v_j|^2\,d\rho
   \le \|v_j\|_{L^2(d\rho)}\,\big(-m Q(u_j,u_j)/(\alpha\beta)\big)^{1/2}
                  \longrightarrow0 .
$$
Hence $`v`$ is constant on the connected $`D`$. Using the first square on every compact subpatch shows that this constant must be zero unless $`R=0`$ everywhere on $`D`$. But then the Euclidean degree-one extension of $`s`$ has zero Hessian on its connected cone, so is linear there, impossible by positivity at opposite free normals. This proves strict negativity for nonzero nonnegative $`u`$.

If $`u,|u|\in\mathcal E`$, the quadratic forms on these two functions agree by locality on sign sets, including the zero set by applying first-order Sobolev locality twice. The sum of squared $`H^2`$ norms in the definition of the energy agrees as well. This gives the strict sign, and it is uniform in the norm in (1). Indeed on an energy unit sequence $`u_i`$ with $`Q(u_i,u_i)\ge-o(1)`$, take a weak energy limit $`u`$, strong in $`H^1`$ on the core and in $`L^2`$ on the sphere by compact restriction and the small cylindrical tails. The estimate
$$
             Q(u_i-u,u_i-u)\le-c_0\|u_i-u\|_{\mathcal E}^2+o(1)
$$
of Note [J2](J2-Critical.md) §2 implies $`u\ne0,\ Q(u,u)\ge0`$. If $`|u_i|\in\mathcal E`$, weak energy compactness also gives $`|u|\in\mathcal E`$. If instead the smaller sign fraction tends to zero, $`u`$ has a single sign. Both cases contradict strictness. This proves (1).

If $`u`$ is $`C^2`$ on $`D`$ without transverse zero, then $`|u|`$ is locally $`C^{1,1}`$ there. Indeed on a compact coordinate ball the gradient of $`u`$ vanishes at its zeros and is Lipschitz, so the signed gradients for $`|u|`$ are Lipschitz too by splitting segments at a zero. The same applies in end coordinates to $`r^{-a/2}u_c`$ on each compact subcylinder. Its absolute value has the same summed Sobolev norm by locality, so $`|u|\in\mathcal E`$. This contradicts (1) for the directions in X1. At a transverse zero of an invariant function on a mirror intersection the gradient is tangent to every incident mirror. The zero persists inside an open chamber. For example take a short arc along the gradient through the point in the intersection, then perturb it slightly into an adjacent chamber, preserving opposite endpoint signs and nonzero derivative. Transport by $`G`$ proves the chamber assertion.

## 3. Comparison with unmatched moments

For a fixed $`P=P(k,z)`$ define $`\mathcal R(q)=DI(q)[P-q]`$, starting with $`C^2`$ gauges $`q`$ with $`A_q>0`$. We explain the changes to Note [J2](J2-Critical.md) §§4–5. In that proof the equality of moments is used to cancel the term $`\Lambda\cdot\ell(w)`$ at the base $`P`$, and then to give coercivity on the kernel of $`\ell`$. Here it is canceled by the correction in $`I`$ and coercivity will come from (1). In detail the base derivative is
$$
             DI(P)[w]=-\sum_n c_n w(Z_n),\qquad c_n\ge c_*>0 .
$$
Thus (7) of Note [J2](J2-Critical.md) holds for $`\mathcal R`$, with the same two nonnegative tangent gaps. In particular put $`s_0=\|w\|_2,\ \xi=\|w\|_\infty,\ X=A_P^{-1/2}A_w A_P^{-1/2}`$. Then
$$
 \mathcal R(q)\ge c_2\left(\int F(A_P)\min(|X|^2,|X|)
                              +\sum_n w(Z_n)\right)-C_2 s_0^2.            \tag{7}
$$
The gauge inequalities give $`w(Z_n)\ge0`$.

If no uniform strict lower bound by $`c_3s_0^2`$ holds in a small sign fraction, take sequences $`k,z\to0,\ q\to p,\ s_0>0`$ with $`\mathcal R(q)\le o(s_0^2)`$ and the minimum sign ratio tending to zero. By (7) the parenthesis is $`O(s_0^2)`$. The compactness and two-gap lower bound of Note [J2](J2-Critical.md) §4 therefore yield on a subsequence
$$
 \frac{w}{s_0}\longrightarrow u\text{ strongly in }L^2,\qquad
 u\in\mathcal E,\quad\|u\|_2=1,\qquad
             \liminf \mathcal R(q)/s_0^2\ge-Q(u,u).
$$
Specifically, the compactness uses $`A_{w/s_0}`$ on $`|X|\le1`$ bounded in $`L^2(r^{4-m-a}d\omega)`$ and the other part of weighted $`L^1(r^{2-m}d\omega)`$ norm $`O(s_0)`$, with $`r`$ using the moving centers. The value bound $`w(Z_n)=O(s_0^2)`$ and lower obstacle $`w(Z_n+x)\ge-C|x|^a`$ eliminate affine traces by the annulus argument at radius comparable to $`\sqrt{s_0}`$. This is Note [M1](M1-Moving.md) §5 with Note [U1](U1-StabilityAll.md) §3. Only the conclusion $`\ell(u)=0`$ is dropped. In the lower bound one uses both gaps on compact free patches for the determinant second variation and strong against weak convergence for the mixed terms, exactly as in Note [J2](J2-Critical.md) (7)–(9). By the sign fractions $`u`$ is one-signed. This contradicts (1).

Combining with (7) now gives Note [J2](J2-Critical.md) (9) for $`\mathcal R`$, by the same integration by parts and the averaged spherical Green estimate of Note [U1](U1-StabilityAll.md) §6. The gauge path $`q_t=(1-t)q+tP`$ preserves feasibility. The sign fractions of its difference from $`P`$ stay unchanged for $`t<1`$. Integrating $`\mathcal R(q_t)/(1-t)`$ as in Note [J2](J2-Critical.md) §5 gives
$$
 I(q_t)-I(q_s)\ge c(t-s)\left(
 \Phi((1-t)\xi)+(1-t)\|w\|_{H^1}^2+\sum_n w(Z_n)\right),\quad 0\le s<t\le1 .
$$
For rough $`q`$ use the same smooth approximations from above there with $`P`$ kept fixed. Halve the allowed positive $`\eta`$ first so the ratio inequality persists for approximations if $`w\ne0`$. The areas converge at each fixed time by almost everywhere convergence of the Hessian densities, Fatou and upper semicontinuity. Pass by lower semicontinuity in $`H^1`$. The path bound up to $`1/2`$ followed by the bound to 1 gives (2). Taking stationary members uses Note [J2](J2-Critical.md) J2–3 and a finite covering of the compact original stationary family.

## 4. The geometric crossing

First take distinct maximizers $`M,N`$ in the original $`K`$. They are not nested by Note [J1](J1-Stationary.md). If $`p_N-p_M`$ has no transverse zero on $`D`$, the two gradients agree at every tie on the sphere, including the poles by the expansion Note [J1](J1-Stationary.md) (4). Then $`\min(p_N,p_M)`$ is convex. Indeed on a line segment avoiding zero the minimum has locally Lipschitz derivative by agreement at switching points, and nonnegative second derivative a.e. by locality. On lines through zero use positive homogeneity and positivity away from zero. Thus $`M\cup N`$ is convex.

The same consequence holds if $`h_N-h_M`$ has no transverse zero on $`D`$. Equal supports then have equal gradients, including at the poles. Every supporting face of the convex hull of $`M,N`$ is a singleton in their union, since this holds on either body and tied faces coincide. The common interior origin gives the whole convex hull in their union by radial segments.

Whenever the union is convex, the gauges of union and intersection are the minimum and maximum. The formula for $`J`$ gives
$$
     \Omega(M\cup N)+\Omega(M\cap N)=\Omega(M)+\Omega(N).
$$
For example the ties of the two analytic gauges off the poles have measure zero, since equality on any open patch would force equality throughout $`D`$ and hence globally. Off the ties the Hessian densities just interchange. Therefore union and intersection are both global maximizers, contradicting noncontainment. This proves transverse crossing for both differences. As in §2, invariance gives crossings inside every chamber.

Finally suppose the uniform assertion fails for arbitrarily close walls with (3), taking $`\delta,c`$ tending to zero and $`C`$ to infinity. Pass to limits of the bodies and fix one chamber and one choice of difference. If the limiting bodies differ they maximize in $`K`$ by compactness, upper semicontinuity and continuity of maximum area. Both gauges and supports converge smoothly on compact free patches by Note [L1](L1-Coalescence.md) §2. The preceding crossings persist there, and $`\Delta`$ has a positive limit. Otherwise Note [L1](L1-Coalescence.md) L1 gives smooth convergence on compact free sets of the normalized gauge differences to a nonzero invariant energy kernel vector. The support differences divided by $`\Delta`$ converge there to $`-h_M(u/p_M)\circ z`$ using the common limiting body $`M`$ and this vector $`u`$, by the local smooth support transformation. Explicitly, nearby maximizing radial directions stay on a fixed free patch by uniqueness at the limit. The strict positive curvature there persists for interpolated close gauges, so integrate the variation formula from §2 along their segment. By (1) and the diffeomorphism we have transverse zeros for both limits, transported into each chamber by invariance. Smooth convergence preserves the zeros on a short transverse arc and the bounds on a surrounding ball. This contradicts failure of (4). The coalescing case used only stationarity.

## 5. Sources and checks

The direct inputs used here are the following notes.

* Note [OS1](OS1-OneSided.md), local identities §§2–3, not its global reference hypothesis.
* Note [J1](J1-Stationary.md), original contact and free geometry, noncontainment.
* Note [J2](J2-Critical.md), §§2–6, charts, full energy and two-gap argument.
* Note [M1](M1-Moving.md), moving contact estimates and normalized compactness.
* Note [U1](U1-StabilityAll.md), §§3,5–6.
* Note [L1](L1-Coalescence.md), coalescence with wall error and §2 free convergence.

The absolute-value premise in (1) excludes ordinary transverse crossings. Locally a coordinate function changes to its absolute value, whose second derivative in that coordinate has a surface measure and is not in $`L^2`$. The constant-$`v`$ exception in the cutoff argument cannot be dropped solely on integrability grounds. For $`m>4`$, $`u=p(s/h)\circ z^{-1}`$ has order $`r^{a-m}`$ with $`a-m>a/2`$, consistent with the end norm. The curvature square is needed in that argument.

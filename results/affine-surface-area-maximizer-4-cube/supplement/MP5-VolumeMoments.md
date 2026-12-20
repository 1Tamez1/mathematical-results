# Note MP5. Finite volume moments and comparison with all competitors in arbitrary convex containers

## 1. Statements

Put $`m=d-1\ge2,\ \beta=1/(m+2),\ \alpha=1-\beta,\ b=m\beta`$. Fix $`0<r<R,\ G\ge0`$, and choose $`0<s<\beta`$. Let $`K\subseteq R\mathbb B`$ be a compact convex body with interior, and $`g`$ smooth on a neighborhood of $`2R\mathbb B`$ with $`\|g\|_{C^1(2R\mathbb B)}\le G`$. Write
$$
  J_g(L)=\Omega(L)+\int_L g(x)\,dx,\qquad
  \Omega(L)=\int_{\partial L}\kappa_L^\beta\,dS,\qquad
  \mathbf m_N(L)=\left(\int_L x^\gamma\,dx\right)_{\gamma\in\mathbb N_0^d,\ |\gamma|\le N}.
$$
Use nonempty compact convex subsets of $`K`$, a.e. generalized curvature and zero value on thin sets. The moment vectors include volume. Let $`M\subseteq K`$ contain $`o+r\mathbb B`$ and be stationary for $`J_g`$ in $`K`$, meaning
$$
       \limsup_{L\to M,\ L\ne M,\ L\subseteq K}
                     \frac{J_g(L)-J_g(M)}{d_H(L,M)}\le0.                    \tag{1}
$$
For $`L\subseteq K`$ put $`a=d_H(L,M)`$, $`\Delta=|L\triangle M|`$, and
$$
                           \rho=m+2-2s.
$$

**M13.** For all such $`M,L`$,
$$
                         J_g(L)-J_g(M)\le C\Delta^2-c a^\rho .              \tag{2}
$$
For $`a`$ sufficiently small let $`q,p`$ be the respective spherical gauges at $`o`$. Then
$$
        \|q-p\|_2^2+[q-p]_s^2
             \le C\big((J_g(M)-J_g(L))_++\Delta^2\big) .                     \tag{3}
$$
Use ordinary spherical area for $`\|\cdot\|_2`$ and the difference seminorm [MP3 (4)](MP3-CompactDirections.md).

**M14.** There is a finite integer $`N`$ such that **every** competitor satisfies
$$
 J_g(L)-J_g(M)\le C|\mathbf m_N(L)-\mathbf m_N(M)|^2
                                      -c\big(\Delta^2+a^\rho\big).          \tag{4}
$$
In particular $`M`$ is the unique maximizer at its values of these volume moments, even if it is only known to satisfy (1). All constants, the permitted smallness in (3) and $`N`$ can be taken to depend only on $`m,r,R,G,s`$. No smoothness of $`M,K,L`$ is required.

More precisely, given any $`D>0`$, one may also include $`-D\|q-p\|_2^2`$ on the right of (4) for all sufficiently close competitors, with constants and $`N`$ allowed to depend additionally on $`D`$.

**M15.** For a fixed wall and $`g`$, on the stationary family with the stated inradius bound the map $`M\mapsto\mathbf m_N(M)`$ is bi-Lipschitz for the symmetric-difference volume metric. The inverse into Hausdorff distance is Hölder with exponent $`2/\rho`$. The values of $`J_g`$ on this family differ by at most $`C\Delta^2`$ for any pair. All these assertions apply to **all** stationary bodies of unperturbed affine area if $`K`$ has inradius at least $`dr`$, by [MP1, §4](MP1-MountainPass.md). In particular there is an integer $`N_d`$ depending only on dimension such that on the stationary family of each wall for $`\Omega`$, ordinary volume moments of degrees at most $`N_d`$ distinguish all bodies.

No assertion that the moments coincide among optimizers is made. The number of tests is existential. These statements concern arbitrary containers, with no sharper exponent asserted for special walls.

## 2. First-order stationarity and smooth approximation

We use a consequence of (1). For nearby bodies at the fixed origin, let $`v=q-p`$, $`A_p=H(p)_{\rm ac}`$, $`H(p)=\nabla_S^2p+pI`$, and $`F_p=(\det A_p)^\beta`$, with the density taken before the determinant. Use $`w(p)=p^{-m}`$ and put
$$
    B(z,p)=\int_0^{1/p} t^{d-1}g(o+tz)\,dt.
$$
Thus $`J_g(M)=\int (w(p)F_p+B(z,p))\,d\omega`$ in radial coordinates. Uniform gauge bounds hold in a fixed Hausdorff neighborhood. There $`\|v\|_\infty\asymp a,\ \Delta\asymp\|v\|_1,\ c a^d\le\Delta\le C a`$, by [AF3, §2](AF3-FlowStationarity.md), or by radial integration and a ball in the top half of a separating cap.

The segment of gauges from $`p`$ to $`q`$ is feasible. Concavity of $`F(A)=(\det A)^\beta`$ and (1) give
$$
   \int [w(p)(F_q-F_p)+(w'(p)F_p+B_p(z,p))v]\,d\omega\le0 .
$$
Apply this also at the midpoint. The excess in the midpoint determinant term is at least $`c(\sqrt{F_q}-\sqrt{F_p})^2`$ by AF3 §2. Hence the displayed left side is at most $`-c\int(\sqrt{F_q}-\sqrt{F_p})^2`$. Expanding the weight and absorbing the mixed term as in AF3 (6), and using bounded $`B_{pp}`$, gives
$$
          J_g(L)-J_g(M)\le C\int v^2(1+F_p)\,d\omega=o(\Delta)                \tag{5}
$$
as $`a\to0`$, with the last assertion about the upper bound. Indeed $`\int F_p^{m+2}\le C`$ from ordinary area of the polar, so
$`\int v^2 F_p\le C a^{(m+3)/(m+2)}\Delta^\alpha\le C'a^{2/(m+2)}\Delta`$.

We claim there are smooth positively curved $`M_i\to M`$ with $`J_g(M_i)\to J_g(M)`$ such that, at each $`x\in\partial M_i`$ with exterior normal $`n`$,
$$
 \tau_i=\alpha T_i(n)=P_i(x)-g(x)+e_i(x),\qquad
            P_i\ge0,\quad P_i|_K=0,\quad \|e_i\|_\infty\to0.                 \tag{6}
$$
Here $`T_i`$ is the support expression from MP3 (1), and the approximants may extend outside $`K`$.

To prove the claim take $`\epsilon>0`$ small and a closed Hausdorff ball centered at $`M`$ of radius $`\delta>0`$ small enough for (5) to give $`J_g(L)-J_g(M)\le\epsilon\Delta`$ throughout the ball inside $`K`$. We take $`\delta\to0`$ with $`\epsilon`$. Choose smooth $`h`$ with $`|h|\le1`$ approximating $`1-2{\bf1}_M`$ in $`L^1(2R\mathbb B)`$ to within $`c\delta^d/4`$, where $`c\delta^d`$ bounds $`\Delta`$ from below at $`a=\delta`$. Convolution suffices. Then
$$
 J_{g-2\epsilon h}(L)-J_{g-2\epsilon h}(M)
       \le -\epsilon\Delta+\epsilon c\delta^d/2<0
                       \quad(L\subseteq K,\ a=\delta).
$$
Choose a smooth nonnegative function $`a_K`$ vanishing precisely on $`K`$ as in [MP2, §1](MP2-SmoothTies.md). On the entire closed Hausdorff ball, now dropping containment in $`K`$, maximize
$$
                       J_{g-2\epsilon h}(L)-j\int_L a_K .
$$
Bodies there are strictly inside $`2R\mathbb B`$ and contain a common ball for small $`\delta`$. Existence follows by compactness and upper semicontinuity. For fixed $`\epsilon,\delta`$, comparison with $`M`$ gives $`\int_L a_K=O(1/j)`$. Every limit as $`j\to\infty`$ lies in $`K`$ by full dimensionality, and has $`J_{g-2\epsilon h}`$ at least its value at $`M`$. Thus the ball constraint is inactive for all large $`j`$. The resulting unconstrained local maxima are smooth positively curved and satisfy (6) by MP1 M3, with $`P_i=j a_K,\ e_i=2\epsilon h`$. Diagonalize as $`\epsilon\to0`$. The comparison with $`M`$ gives a lower bound $`J_g(M)-O(\epsilon)`$ on their $`J_g`$, while upper semicontinuity gives convergence. This proves the claim without any uniform derivative estimate on $`e_i`$.

## 3. Comparing with a finite difference of gauges

We prove the stronger local estimate
$$
             J_g(L)-J_g(M)\le C\|q-p\|_2^2-c [q-p]_s^2 .                   \tag{7}
$$
First take a smooth positively curved nearby competitor $`L\subseteq K`$. Compare with the smooth $`M_i`$ of (6), writing $`p_i`$ for its gauge, $`A=H(p_i)>0,\ F_i=F(A),\ w_i=w(p_i)`$,
$$
             v=q-p_i,\quad C_v=A^{-1/2}H(v)A^{-1/2},\qquad
             I=\int F_i\min(\|C_v\|_{\rm F}^2,\|C_v\|_{\rm F})\,d\omega .
$$
All gauges have uniform positive lower, upper and Lipschitz bounds, and $`F_i\le C`$ by MP3 M7 and (6).

At $`M_i`$ the smooth first derivative of $`J_g`$ in direction $`v`$ is at most $`o(1)`$. Indeed by MP3 (6) and $`B_p=-p_i^{-d-1}g(o+z/p_i)`$, it is
$$
             -\int p_i^{-d-1}(P_i+e_i)(o+z/p_i)\,v\,d\omega .
$$
If $`P_i>0`$ at that boundary point then the point lies outside $`K`$, so $`q\ge p_i`$ there. This gives the bound including the uniformly small $`e_i`$.

The matrix tangent remainder satisfies
$$
  \mathcal R=F_i(1+\beta\operatorname{tr}C_v)-F_q
        \ \ge\ c F_i\min(\|C_v\|_{\rm F}^2,\|C_v\|_{\rm F}),
 \qquad
  \mathcal R\ge c(\sqrt{F_q}-\sqrt{F_i})^2.                                 \tag{8}
$$
To see the first bound divide by $`F_i`$. At the identity the negative Hessian is positive definite since $`m\beta<1`$. Away from it the tangent inequality is strict on the entire nonnegative cone, including the boundary, and growth of the remainder at infinity is at least linear by $`b<1`$. The second follows by the midpoint gap used in §2 and the tangent bound at the first endpoint.

After subtracting the first derivative, the area difference is exactly the integral of
$$
 -w_i\mathcal R+
   \big(w(q)-w_i-w'(p_i)v\big)F_i+
               \big(w(q)-w_i\big)(F_q-F_i).
$$
The mixed term is bounded above by
$`C|v|[(\sqrt{F_q}-\sqrt{F_i})^2+2\sqrt{F_i}|\sqrt{F_q}-\sqrt{F_i}|]`$.
For small $`\|v\|_\infty`$, (8) and Young's inequality absorb it at the cost of half the negative remainder and $`C v^2 F_i`$. The volume remainder is bounded above by $`C\|v\|_2^2`$. Thus
$$
                  J_g(L)-J_g(M_i)\le C\|v\|_2^2-c I+o(1).                  \tag{9}
$$

Here the estimate needed for the finite difference is
$$
                           [v]_s^2\le C_s(\|v\|_2^2+I).                     \tag{10}
$$
We detail the modification to MP3, where the energy in M7–8 is quadratic. In MP3 (7), with $`u=v`$ and shifted denominator $`p_i+\ell`$, the only term needing the matrix energy is bounded in absolute value by a constant times $`\int F_i|v|\|C_v\|_{\rm F}`$. On $`\|C_v\|_{\rm F}\le1`$ this costs at most $`C\|v\|_2\sqrt I`$. On the remainder it costs at most $`\|v\|_\infty I`$, uniformly bounded by $`C I`$. We conclude by the same $`d+1`$ denominator choices as in MP3 §2 that
$$
   \int F_i[\langle A^{-1}\nabla v,\nabla v\rangle+
                   v^2\operatorname{tr} A^{-1}]\,d\omega
                     \le C(\|v\|_2^2+I).
$$
In particular $`\int_{\{F_i\le t\}}v^2\,d\omega\le C t^{2/m}(\|v\|_2^2+I)`$. MP3 §3 uses only these two bounds, the ball bounds, the upper bound on $`F_i`$ and the uniform lower bound on $`\tau_i`$. Its cutoff of $`Z=w_i F_i^{-d}`$ and geodesic argument give (10) with $`\|v\|_2^2+I`$ throughout in place of $`D(u)`$. This proves (10) for finite changes, allowing arbitrarily large positive eigenvalues of $`C_v`$.

Combining (9) and (10) gives (7) for smooth $`L`$ on passing to the limit, by lower semicontinuity of the seminorm and convergence of areas. For any nearby $`L`$, approximate its gauge by smooth rotation averages and add positive constants tending to zero so the resulting spherical gauges dominate $`q`$ and have positive definite $`H`$. Their bodies are contained in $`L`$. The areas converge by upper semicontinuity and the matching lower bound from concavity: the smoothed Hessians dominate the averages of the rotated density matrices, since the singular part is nonnegative, and the weights converge uniformly. More explicitly the integral of the averaged rotated $`F_q`$ against the new weight tends to $`\int q^{-m}F_q`$ by uniform continuity of $`q^{-m}`$. Thus the smooth estimates imply (7) by a second passage to the limit. All smallness requirements are met by taking the final neighborhood slightly smaller.

## 4. Absorbing the positive term

Write $`v=q-p`$ again. Partition the sphere into nearest-center cells of a maximal $`\ell`$-separated set as in MP3 §3. They have diameters at most $`2\ell`$ and areas at least $`c\ell^m`$ for $`0<\ell\le1`$. Projection onto their averages gives
$$
             \|v\|_2^2\le C\ell^{2s}[v]_s^2+
                         \sum_D |D|^{-1}\left(\int_D v\,d\omega\right)^2 .    \tag{11}
$$
First bound the sum by $`C\ell^{-m}\|v\|_1^2\le C_\ell\Delta^2`$. Taking $`\ell`$ sufficiently small in (7) and (11) gives
$$
         J_g(L)-J_g(M)\le C\Delta^2-c(\|v\|_2^2+[v]_s^2) .                   \tag{12}
$$
Indeed add a sufficiently small positive multiple of $`\|v\|_2^2+[v]_s^2`$ to the left of (7) before absorption. This proves (3).

For a second bound fix such a partition. For each cell $`D`$ the bounded measurable function on the annulus $`r/2\le |x-o|\le 2R`$
$$
                 \phi_{D,o}(x)={\bf1}_D((x-o)/|x-o|)\,|x-o|^{-d-1}
$$
gives
$$
         \int_{L\setminus M}\phi_{D,o}-\int_{M\setminus L}\phi_{D,o}
                           =-\int_D v\,d\omega
$$
by radial integration. For any $`\eta>0`$, approximate the angular indicator by a continuous function within $`\eta`$ in $`L^2(d\omega)`$. Its substitution changes the difference of the integrals by at most $`\eta\|v\|_2`$. Approximate the resulting continuous annulus function in the variable $`x-o`$ uniformly within $`\eta`$ by a polynomial using Stone–Weierstrass. This costs at most $`\eta\Delta\le C\eta\|v\|_2`$. The finite set of polynomials can be chosen independently of $`o`$ in these translated coordinates, so after expansion in $`x`$ their coefficients are uniformly bounded for $`|o|\le R`$. For sufficiently large fixed $`N`$ this bounds the sum in (11) by
$$
            C_\ell\eta^2\|v\|_2^2+
                         C_{\ell,\eta}|\mathbf m_N(L)-\mathbf m_N(M)|^2 .
$$
Choose $`\eta`$ small and absorb the first term. By taking $`\ell`$ small to begin with and using (7) we get (12) with $`\Delta^2`$ on the right replaced by the squared moment difference, retaining the negative multiple of $`\|v\|_2^2+[v]_s^2`$.
To retain an extra $`-D\|v\|_2^2`$, add $`D\|v\|_2^2`$ to both sides of (7) before this absorption. The new coefficient of the squared norm is still fixed, so the same argument applies with a finer fixed partition.

## 5. Hausdorff control, distant competitors and normalization

For nearby bodies,
$$
                 \|v\|_2^2+[v]_s^2\ge c(\Delta^2+a^\rho).                   \tag{13}
$$
The $`\Delta^2`$ term follows from $`\Delta\le C\|v\|_1`$. For the second term we can assume $`a>0`$. There is a ball of radius $`h=c_0 a`$ on which $`v`$ has constant sign and absolute value at least $`c a`$, by the uniform Lipschitz bound and comparability of $`a`$ to $`\|v\|_\infty`$. For concentric balls of radii $`t,2t`$ with $`t\le1/2`$, the difference between their means of $`v`$ is at most $`C t^{s-m/2}[v]_s`$. Indeed bound the mean square difference over the product of the balls by $`C t^{-2m}t^{m+2s}[v]_s^2`$. Sum on dyadic scales from $`h`$ to size comparable to one and bound the large-scale mean by $`C\|v\|_2`$. Since $`s<m/2`$, this gives $`c a\le C h^{s-m/2}(\|v\|_2+[v]_s)`$, as required.

This proves (2) and (4) locally. For the remaining pairs with $`a\ge a_0>0`$ fixed, consider the compact family of such pairs in $`R\mathbb B`$ with $`M`$ containing a ball of radius $`r`$, irrespective of stationarity. Every pair has $`\Delta>0`$ since a full convex body is determined by its volume measure among compact convex sets. By polynomial approximation some moment differs. The moments and $`\Delta`$ are continuous under Hausdorff convergence, including thin limits, by dominated convergence of indicators off null sets. Compactness gives a finite degree and a uniform positive lower bound for both $`\Delta`$ and the norm of the moment difference to that degree. The values of $`J_g`$ are uniformly bounded, using the area bound on the ball. Enlarging $`C`$ and $`N`$ proves the global assertions.

To obtain M15 sum (4) in both directions. The moment difference controls $`\Delta`$ and $`a^{\rho/2}`$, and is itself bounded by $`C\Delta`$ by boundedness of the polynomials. Use (2) in both directions for the value bound. The inradius assertion is MP1 §4, using the stationary contact moments. Finally fix $`s=\beta/2`$ and normalize any $`K`$ by an affine map so it contains the unit ball and is contained in the ball of radius $`d`$ at the origin, by the ellipsoid theorem. Stationarity for unperturbed area is preserved by affine covariance and comparability of Hausdorff distances under a fixed invertible map. Equality of moment lists up to a given degree is affine invariant by change of variables, since pullback preserves bounded polynomial degree. Thus $`r=1/d,\ R=d`$ and $`G=0`$ give the dimension-only assertion.

## 6. Checks and limits

A positive infinitesimal first-order test in the direction of an arbitrary gauge would invalidate the comparison in §3. Only contained competitors are used, so $`P_i>0`$ implies the favorable sign of their gauge difference even though the approximants can extend outside $`K`$. The smooth approximation of the competitor is inward and captures the correct area despite its possible singular Hessian. For concentric balls the constant moment is already sufficient to distinguish radii. Removing that moment would invalidate the direct argument with polynomials of arbitrary constant term. On a thin competitor the full moment vector vanishes, and the distant comparison uses the positive lower volume bound of $`M`$. The estimate does not identify any particular low degree such as one or two.

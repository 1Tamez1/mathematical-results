# Note CT1. Conditioned iid hulls under converging containers and changing densities

## 1. Limit theorem and the distinction between two forms of uniqueness

Let $`d=q+1\ge2,\ a=2/q,\ p=1+a,\ b=1/p,\ \beta=1/(q+2)`$. Let convex bodies $`K_n`$ converge in Hausdorff distance to a convex body $`K`$, all in a fixed closed ball $`B`$. Assume $`f>0`$ is continuous on $`B`$, and $`f_n>0`$ are continuous on $`K_n`$ with $`\sup_{K_n}|f_n-f|\to0`$. In row $`n`$, sample $`n`$ independent points of density proportional to $`f_n`$ on $`K_n`$. Write $`E_n`$ for the event every point is a strict vertex, $`H_n`$ for the hull, $`Z_n`$ for the point set and $`\mu_n`$ for the empirical probability.

For any compact convex $`L\subseteq B`$ put $`d\nu_L=\kappa_L^\beta\,dS`$ using a.e. generalized curvature, zero measure on thin sets. Define $`Q_L=f^b\nu_L,\ J(L)=Q_L(B)`$, and $`A_f=\max_{L\subseteq K}J(L)`$. We use nonempty compact convex subsets throughout. Then
$$
  \lim_n n^a\Pr(E_n)^{1/n}=\frac{c_d A_f^p}{\int_K f},                     \tag{C1}
$$
where $`c_d\in(0,\infty)`$ has the labelled-volume normalization below. Conditional on $`E_n`$, $`(H_n,\mu_n)`$ has a good large-deviation principle with speed $`n`$, Hausdorff and weak topologies, and rate
$$
                 I(L,\mu)=pD(\mu\Vert Q_L/A_f)\quad (L\subseteq K),         \tag{C2}
$$
infinite otherwise. Here $`D(\mu\Vert R)=\int\log(d\mu/dR)\,d\mu`$ for $`\mu\ll R`$, infinite otherwise, for a probability and a finite measure. The hull rate is $`p\log(A_f/J(L))`$ for $`L\subseteq K`$, infinite for $`J(L)=0`$ or $`L\not\subseteq K`$. Equations (C1)–(C2) permit converging walls without a prescribed relation between the errors and $`n`$.

In the uniform limit $`f=1`$, write $`A=A_1`$, $`\Omega(L)=\nu_L(B)`$, $`\mathcal M=\{M\subseteq K:\Omega(M)=A\}`$ and $`\pi_M=\nu_M/A`$. For any fixed $`r>0`$ the closed family $`\mathcal F_r=\{L\subseteq K:\operatorname{dist}_H(L,\mathcal M)\ge r\}`$ gives
$$
 \limsup_n n^{-1}\log\Pr(\operatorname{dist}_H(H_n,\mathcal M)\ge r\mid E_n)
    \le p\log(1-\Delta_r/A)<0,\quad
      \Delta_r=A-\sup_{\mathcal F_r}\Omega.                                 \tag{C3}
$$
Use zero for an empty supremum here, and $`\log0=-\infty`$. One also has
$$
 \limsup_n n^{-1}\log\Pr\!\left(
    \inf_{M\in\mathcal M}
    \{d_H(H_n,M)+d_H(Z_n,\partial M)+W_\infty(\mu_n,\pi_M)\}\ge r
                      \ \middle|\ E_n\right)<0.                             \tag{C4}
$$
The transport distance is the least achievable essential supremum of Euclidean displacement. The probabilities concern fixed $`r`$, with no asserted shrinking rate.

In particular the following are equivalent for fixed $`K`$.

* $`\mathcal M`$ is a singleton.
* The conditional hulls with the fixed uniform distribution concentrate exponentially at speed $`n`$ around one body at every fixed tolerance.
* For every array of positive continuous weights tending to one uniformly on the fixed wall, the conditional hulls converge in probability to the same body.

In fact every member of $`\mathcal M`$ can be selected by some such array, even simultaneously for sites and empirical maximum transport. We make **no converse claim for unperturbed convergence in probability alone**. Different zero-rate phases can have subexponentially different probabilities.

## 2. Local normalization and allocation

We rederive the needed part of Local and corrected Boundary, retaining ordinary measurable events. List volumes use Lebesgue measure on labelled points, with no division by $`n!`$. The only external convex-position order input is [Bárány (2001), p. 74, (2)](https://www.renyi.hu/~barany/cikkek/83.pdf#page=2) on the unit cube. It gives the upper bound $`(C_d V n^{-a})^n`$ for all convex-position lists in any parallelepiped of volume $`V`$, by affinity and enlargement of the constant for finitely many $`n`$. The stronger conjecture following (2) is not an input.

Write $`D_0=(-1/2,1/2)^q,\ Q(u)=|u|^2/2`$. Let $`V_k(\eta)`$ be the labelled volume of $`k`$ sites $`(u_i,z_i)`$ with $`u_i\in D_0`$, $`|z_i-Q(u_i)|<\eta^2`$, each admitting $`g_i`$ with $`|g_i-u_i|<\eta`$ and $`z_j-z_i>g_i\cdot(u_j-u_i)`$ for $`j\ne i`$. The event is open and positive for each fixed finite $`k`$, since distinct sites on the paraboloid work. Set $`V_0=1`$. Then
$$
   c_d=\lim_{\eta\downarrow0}\liminf_k k^a V_k(\eta)^{1/k}
       =\lim_{\eta\downarrow0}\limsup_k k^a V_k(\eta)^{1/k}.                 \tag{C5}
$$
Indeed for fixed $`k,\eta>0`$, $`M=\lceil(n/k)^{1/q}\rceil`$, place copies about centers $`x`$ of the $`M^q`$ equal cells using
$$
 (u,z)\longmapsto(x+tu,\ Q(x)+t x\cdot u+t^2z),\qquad t=((1+4\eta)M)^{-1}.
$$
Between different cells projected separation $`h\ge4t\eta`$ gives gap at least $`h^2/2-t\eta h-2t^2\eta^2>0`$. The new slopes are $`x+tg_i`$. All copies meet any fixed target tolerance $`\eta'>0`$ eventually. Fill $`\lfloor n/k\rfloor`$ cells with $`k`$ sites and one more with remainder $`j=n\bmod k`$ when nonzero. Disjoint assignments give volume at least
$`n!t^{(q+2)n}(V_k(\eta)/k!)^{\lfloor n/k\rfloor}V_j(\eta)/j!`$.
By Stirling the inner lower root at $`\eta'`$ is at least
$$
       (1+4\eta)^{-(q+2)}\frac{k}{e(k!)^{1/k}}\, k^aV_k(\eta)^{1/k}.
$$
This gives positivity uniformly in $`\eta'`$. Let $`k`$ tend along a limsup and then $`\eta\downarrow0`$. Monotonicity and the box bound give (C5), with each fixed-tolerance lower root at least $`c_d`$. No fixed-tolerance inner limit is needed.

For a fixed finite collection of groups let $`I_{i,k}`$ be upper integrals for each group of $`k`$ labelled sites with $`\limsup k^a I_{i,k}^{1/k}\le B_i`$. If the event is covered by assignments to the groups, dropping inter-group constraints gives upper root at most $`(\sum_i B_i^b)^p`$. Indeed for $`B'_i>B_i`$, Stirling gives $`(k!)^a I_{i,k}\le C_i(e^{-a}B'_i)^k`$. Multiply by the multinomial for each assignment of counts. The remaining sum after factoring out $`(n!)^{-a}e^{-an}\prod_i C_i`$ is at most $`(\sum_i(B'_i)^b)^{pn}`$, by the multinomial expansion and $`\sum y_i^p\le(\sum y_i)^p`$. Let $`B'_i\downarrow B_i`$. Only site allocations are counted. No integration over supporting slopes is involved.

## 3. Upper bound including singular boundaries

For a fixed continuous positive weight $`g`$ on $`B`$ let $`I_n(g;U)`$ be the $`g`$-weighted integral over convex-position lists in $`B^n`$ whose hull is in the open neighborhood $`U`$ of $`L`$. We show
$$
          \inf_{U\ni L}\limsup_n n^a I_n(g;U)^{1/n}
                        \le c_d\left(\int g^b\,d\nu_L\right)^p.             \tag{C6}
$$
This is the actual-hull specialization of the corrected witness bound. The hull map is continuous and strict exposure of finite lists is open. If one uses extra witnesses $`M`$, the strict inequalities and distance tolerance can be replaced by countably many closed conditions with positive slack, and projection from compact positions, normals and bounded convex sets preserves compactness for closed witness restrictions. Arbitrary restrictions need outer integrals. We use only actual hulls and measurable group events. If $`L`$ is thin, take an arbitrarily thin open parallelepiped around it and apply the box bound. Suppose $`L`$ has interior.

Use finitely many Lipschitz lower-graph charts $`z=\varphi(y)`$ of $`\partial L`$ with fixed compact buffers inside enlarged charts. These exist by taking the interior vertical from a boundary point toward an inner ball. Over a small disk there is a uniform positive vertical column to the center height. The lower convex function is locally Lipschitz, and all outer normals have a negative vertical component bounded away from zero on each smaller chart. Almost everywhere, [Alexandrov's theorem](https://arxiv.org/pdf/2303.06265v2#page=1) gives a tangent affine function $`T`$, Hessian $`H\ge0`$, and the uniform expansion $`\varphi(y+u)=T(y+u)+u^tHu/2+o(|u|^2)`$. In the graph area formula the slope factors cancel and the density on the base is
$$
                       F_g(y)=g(y,\varphi(y))^b(\det H)^\beta .
$$
This is integrable. The positive measure $`\sigma=\Delta\varphi`$ is locally finite and dominates $`\operatorname{tr}H\,dy`$ by nonnegative centered second differences and Fatou on compactly supported tests. Use $`(\det H)^\beta\le(\operatorname{tr}H/q)^b`$.

**Residual estimate.** On a side-$`t`$ grid cube $`U_0`$ centered at $`y`$ subtract a supporting affine function there to get $`w\ge0,\ w(y)=0`$. With $`R=2\sqrt q\,t`$, Jensen on balls of radius $`R/2`$ about points of the cube gives
$$
       \sup_{U_0}w\le 2^q\fint_{B(y,R)}w
                  \le C_q t^{2-q}\sigma(B(y,2R)).
$$
For the last inequality the spherical mean $`m(r)`$ is even convex and bounds the ball average at $`R`$. After mollification, $`m(R)\le m(0)+R m'(R)`$, and the flux identity gives $`m'(R)=\int_{B(y,R)}\Delta w/|\partial B(y,R)|`$ for the smooth version. Use a mollifier of radius below $`R`$ and pass to uniform limits. This works also for $`q=1`$. Thus a compact residual set projecting to volume at most $`\zeta`$ is covered by finitely many open sheared boxes of volumes $`v_i`$ with
$$
                         \sum v_i^b\le C\zeta^{1-b}+\zeta .                  \tag{C7}
$$
In each chart take a single fine grid of cubes meeting the compact projection. Their total base volume is at most $`2\zeta`$ by continuity of volumes of shrinking neighborhoods. Unpadded box volumes are at most $`Ct^2\sigma(B(y,2R))`$. Enlargements have bounded overlap and $`q(1-b)=2b`$, so Hölder proves (C7) after padding the finite family by a total $`b`$-power cost at most $`\zeta`$. Even boxes of zero height can be padded at this step. Intersect the global residual with fixed closed subpatches before projecting. The constant depends on these charts and on their total trace masses, independently of any Hessian cutoff. For the ridge $`\varphi(y)=|y_1|`$, a unit tangential strip of centered crossing cubes has order $`t^{-(q-1)}`$ cubes of volume order $`t^{q+1}`$ and cost order $`t^{1-b}`$, consistent with the estimate. Substituting a smooth height bound $`O(t^2)`$ for this ridge would fail.

Split the boundary modulo null sets into disjoint relatively open pieces compactly subordinate to the charts, by a fine generically translated ambient grid avoiding positive-area faces. Fix $`\zeta>0`$, discard non-expansion and non-Lebesgue points and $`\|H\|>M`$ with $`M`$ large so the lost surface area is below $`\zeta`$. Fix $`0<\lambda<1`$, tolerance $`\eta>0`$ and an error $`\xi>0`$. Take arbitrarily small closed graph tiles based on
$$
 y'=y+hG^{-1/2}v,\qquad z=T(y')+h^2 w,\qquad v\in\overline D_0.
$$
Write $`P=h^q/\sqrt{\det G}`$, $`V=h^{q+2}/\sqrt{\det G}`$. The ambient Jacobian is $`V`$ and $`V^b=P(\det G)^\beta`$.

If $`H\ge\lambda I`$, take $`G=H`$. On twice the tile the scaled graph differs from $`Q`$ by at most $`\tau`$ arbitrarily small. For a scaled subgradient $`\ell`$ at $`v\in\overline D_0`$, comparison at $`v\pm r e`$ in all unit directions gives $`|\ell-v|\le r/2+2\tau/r`$, $`0<r<1/2`$. Choose $`r`$ then $`\tau`$ to make the slope and height errors strictly below half the tolerances $`\eta,\eta^2`$. All supporting pairs above the tile interior therefore belong to an open condition in point-normal space, using the transpose of the linear transform on normals and dividing by the negative vertical component in magnitude. Require $`v\in D_0`$, the full tolerances, and weight below $`g(x)+\xi`$ at $`x=(y,\varphi(y))`$ as center, using continuity on $`B`$. Any group of sites satisfying these conditions with their strictly exposing normals has integral at most $`[V(g(x)+\xi)]^k V_k(\eta)`$. Also require $`|P F_g(y)-\int_{\rm tile} g^b d\nu_L|\le \xi P`$ by differentiation.

Otherwise use $`G=H+\lambda I`$. The scaled quadratic has norm at most one, so the trace fits in an open box of volume $`\le C_q V`$. The box bound costs at most $`C_{q,g}P[2\lambda(M+1)^{q-1}]^\beta`$ in $`b`$-power units, using the small eigenvalue. This addresses positive-measure degeneracy separately from the compact residual.

For fixed $`\lambda,M`$, the bases have bounded eccentricity and form fine Vitali families in each piece. For detail, select disjoint closed tiles greedily by decreasing dyadic diameter classes, maximally in each class. Each class contains only finitely many selected tiles by a lower volume bound. Any missed eligible point has positive distance from each finite initial family and admits arbitrarily small tiles. One of those tiles, disjoint from the initial family, must meet a later selected tile of at least half its diameter. Hence the missed point belongs to a fixed enlargement of a selected tile from every tail. The tail volumes are summable and the missed set is null. Bounded eccentricity also justifies the differentiation estimate by comparison to balls. Take a finite family covering all but $`O(\zeta)`$ surface area. Boundaries are null. The complement of its relative interiors is compact, and (C7) applies to it. The sum of projected volumes is at most the surface area.

The finite open pair conditions and open boxes cover all supporting pairs of $`L`$. They cover those of all sufficiently nearby hulls inside $`B`$, since a converging missed sequence would limit to a supporting pair of $`L`$. Assign each label to any covering group containing its exposing pair. The group conditions used for domination are open or Borel, and the same certificates work after other sites are discarded. The allocation estimate gives the $`b`$-power of the upper root bounded by
$$
  \left(\limsup_k k^a V_k(\eta)^{1/k}\right)^b
    \left(\int g^b d\nu_L+C_{L,M}(\xi+\xi^b)\right)
       +C_{L,g}[2\lambda(M+1)^{q-1}]^\beta+C_{L,g}(\zeta^{1-b}+\zeta).
$$
Here the finite family stays fixed during $`n\to\infty`$. Take the infimum over neighborhoods, then send $`\xi,\eta,\lambda`$ to zero with $`M`$ fixed, finally $`\zeta`$ to zero with $`M`$ reselected at each budget. This proves (C6).

## 4. Lower approximation and empirical tilts

Let $`I_n^{K_n}(g)`$ denote the unnormalized integral with all sites in $`K_n`$, always imposing $`E_n`$. For any body $`L\subseteq K`$ with $`\int g^b d\nu_L>0`$, every fixed neighborhood of
$$
                        (L,\ g^b\nu_L/\int g^b d\nu_L)
$$
has lower root for $`I_n^{K_n}(g)`$ at least $`c_d(\int g^b d\nu_L)^p`$. We prove this first for smooth strictly positively curved $`L`$ compactly inside $`K`$, hence eventually in $`K_n`$. The latter inclusion follows from uniform support convergence and the positive buffer.

Use the good tiles above with $`G=H`$ and fixed lower and upper Hessian bounds in the finite buffered charts. Fix $`0<\gamma<1/4,\ \eta<\gamma/100`$ and scaled graph errors below $`\eta^2`$ on twice each tile. Choose finitely many disjoint closed traces of small mesh covering all but arbitrarily small area, using the same selection as in §3. For each tile insert a list from $`V_k(\eta)`$ scaled by $`1-\gamma`$ horizontally and $`(1-\gamma)^2`$ vertically and then lifted by $`3\eta^2`$ in scaled height. Points are above the scaled lower graph by between $`\eta^2`$ and $`5\eta^2`$ and remain in the interior column for small $`h`$. At the resulting base $`v`$, the certificate plane has slope within $`\eta`$ of $`v`$. The graph exceeds the plane at base $`y'\in\overline D_0`$ by at least
$$
                |y'-v|^2/2-\eta|y'-v|-5\eta^2 .
$$
This is positive on $`\partial D_0`$. A point of $`L`$ at or below the plane cannot project outside the tile by the segment from the inserted site to that point. Within the tile it must have base within $`5\eta`$ of $`v`$ and vertical distance at most $`6\eta^2 h^2`$ from the physical graph. Consequently **every** nearest boundary point is in the buffered chart, with scaled base change at most $`6\sqrt M\eta^2 h`$, so it lies within the same trace for small mesh. This applies also to the inserted site itself. An offending point from another tile would therefore have a nearest boundary point in both disjoint traces. This excludes interference and overlap without any bound on ratios of tile scales.

Write $`m_i=(1-\gamma)^{q+2}V_i g_i^-`$ with $`g_i^->0`$ a lower bound for the weight in each allowed point region, tending uniformly to the center weight with the mesh. Use $`k_i/n\to m_i^b/\sum m_j^b`$ and $`\sum k_i=n`$. The lower integral is at least
$`\binom n{(k_i)}\prod m_i^{k_i}V_{k_i}(\eta)`$.
By Stirling and (C5), its lower root is at least $`c_d(\sum m_i^b)^p`$. For each fixed tile family all tiles are occupied eventually. Small mesh and small missed mass ensure the empirical measure is in the prescribed weak neighborhood, by testing finitely many continuous functions, the differentiation estimate on the tiles and the chosen proportions. They also ensure Hausdorff approximation of the whole boundary, since on this smooth reference the positive weighted measure has full support and the mass of a fixed-radius boundary ball is bounded below uniformly in its center by compactness. Convexification contracts Hausdorff distance. Send mesh, integration error and missed mass to zero and then send $`\gamma\downarrow0`$, reselecting $`\eta`$ with it. All these choices preceded the respective large-$`n`$ limits.

For arbitrary $`L`$ first contract slightly toward an interior point of $`K`$. The resulting body has a positive buffer, and its affine measures converge weakly to $`\nu_L`$ by homothety. About an interior origin of the contracted body smooth its homogeneous gauge by rotation convolution plus a vanishing positive ball gauge. The resulting smooth positively curved bodies have uniform inner and outer radii and remain inside the buffer. Their radial affine measures converge weakly, as can be seen as follows. In the charts $`Y=(y,\pm1)`$, $`\phi(y)=P(Y)`$, the affine element under $`Y/\phi(y)`$ is
$`\phi^{-q}(\det D^2\phi)^\beta dy`$ by the area and second form computation. On the unit sphere this reads $`p_0^{-q}(\det H(p_0)_{\rm ae})^\beta d\omega`$, with $`p_0=P|_{\mathbb S^q}`$, $`H(v)=\nabla^2_Sv+vI`$. The spherical Hessian measures are convolved under rotations. At almost every direction their densities converge to the original a.e. density by differentiation of matrix measures. Indeed smooth approximate identities at radius $`\epsilon`$ can be taken supported there and bounded by $`C\epsilon^{-\dim SO(d)}`$, yielding projected kernels bounded by $`C'\epsilon^{-q}`$ on $`O(\epsilon)`$-caps by local product coordinates. Rotated tangent frames have vanishing error there. On bounded subcharts gradients are uniformly bounded, hence the a.e. determinants have bounded integral by the volume of the gradient image for the smooth strictly convex approximations. The determinant powers are therefore uniformly integrable on a finite cover. Uniform radial convergence completes the weighted measure approximation. Thus the smooth result applies in the original neighborhoods with arbitrarily small loss, without asserting that a rough boundary is approximated by sites on its positive-curvature patches alone.

## 5. Compactness, rates and moving walls

Replacing $`f_n`$ by $`f`$ changes integrals by factors between $`\exp(\pm o(n))`$ by the positive minimum. The normalizing integrals converge to $`\int_K f`$ since boundaries are volume null and every compact subset of $`\operatorname{int}K`$ is eventually included. The spaces of nonempty compact convex subsets of $`B`$ and probabilities on $`B`$ are compact metric spaces for the stated topologies. A hull limit must lie in $`K`$. For such an $`L`$, the unrestricted local bound (C6) applies even to the moving-wall integrals. The lower proof above and a finite subcover now give (C1). The maximum defining $`A_f`$ is attained. In detail the local upper-root envelope at $`L`$ over lists in the full ball $`B`$ is an infimum over neighborhoods, hence upper semicontinuous in $`L`$. By (C6) and the smooth lower approximation for the fixed ball, this envelope is exactly $`c_d J(L)^p`$, also at thin or zero-mass sets. This proves upper semicontinuity of $`J`$. It is positive somewhere by the interior ball.

For the empirical upper bound, use $`g=f e^{p\ell}`$ on $`B`$, with $`\ell`$ continuous. Undo its tilt in a small weak neighborhood of $`\mu`$ at root factor arbitrarily close to $`e^{-p\int\ell\,d\mu}`$. Then (C6) gives an unnormalized local upper root at most $`c_d\exp(-pD(\mu\Vert Q_L))`$ by
$$
        D(\mu\Vert Q_L)=\sup_{\ell\in C(B)}
               \left(\int\ell\,d\mu-\log\int e^\ell\,dQ_L\right).
$$
For a nonzero finite measure this formula follows by Jensen and truncating the log density, or testing a null set of positive $`\mu`$-mass in the singular case. Bounded measurable tests can be replaced by continuous tests with the same bound in $`L^1(\mu+Q_L)`$ by regularity. At zero mass the formula gives infinity. Conversely §4 with the same tilt gives the matching lower root at $`\mu_\ell=e^\ell Q_L/\int e^\ell dQ_L`$, by restricting the empirical $`\ell`$-average and undoing the tilt. Every finite-entropy probability is a limit of such $`\mu_\ell`$ with convergence of entropies. Truncate its density to $`[1/m,m]`$, approximate it in $`L^1(Q_L)`$ by continuous functions in that range and normalize. Before normalization the $`x\log x`$ integrals converge by domination for the truncation and by Lipschitz continuity on each fixed range for the approximation. Use a diagonal sequence inside any prescribed neighborhood. Thus the upper and lower local roots agree. Apply finite covers for closed sets and individual neighborhoods inside open sets, dividing by the total integral. Lower semicontinuity of the rate follows from the local upper-root envelope as above. This proves (C2) and the hull rate by minimizing in $`\mu`$.

For just the uniform fixed-tolerance hull bound, the short proof in the earlier V2-formal §4.3 applies in any dimension. The closed bad family has maximum strictly below $`A`$ by compactness and upper semicontinuity. Use (C6) with constant weight, choose neighborhoods to within arbitrary slack at each center, take a finite subcover and divide by (C1). For moving walls any violating sequence avoiding this cover would have a limit in $`\mathcal F_r`$, a contradiction. This proves (C3). A deterministic estimate $`A-\Omega(L)\ge c d_H(L,M)^\gamma`$ at a unique maximizer immediately permits replacing $`\Delta_r`$ by $`\min(c r^\gamma,A)`$. The coefficient $`c_d`$ cancels.

## 6. Transport topology and selection

For a uniform optimizer $`M`$, $`\operatorname{supp}\pi_M=\partial M`$. In the gauge formula of §4, $`P+\eta|\cdot|`$ is an inward competitor. Its weight loses only a relative $`O(\eta)`$ and on singular a.e. Hessians the determinant power gains at least $`\eta^{q\beta}`$. Since $`q\beta<1`$, maximality forces positive determinant almost everywhere. Thus every relatively open boundary patch has positive mass. Also $`\partial M`$ is connected by radial parametrization and $`d\ge2`$.

Consider any actual sequence of lists in convex position such that $`H_i\to M,\ \mu_i\Rightarrow\pi_M`$. All sites are eventually uniformly close to $`\partial M`$, since a converging sequence of sites has supporting unit normals with a convergent subsequence and hence a supporting plane at its limit. We claim $`W_\infty(\mu_i,\pi_M)\to0`$. If along a subsequence it exceeds some $`r>0`$, there are nonempty subsets $`F_i\subseteq Z_i`$ with $`\mu_i(F_i)>\pi_M(F_i^r)`$, where the neighborhood is open. Indeed if all these inequalities went the other way, partition the target by the finite set of sites within distance $`r`$ of each point. Finite weighted Hall, or max-flow/min-cut, gives a transport matrix to these cells supported on allowed pairs. Splitting each cell conditionally yields a coupling with essential distances at most $`r`$. Now extract a Hausdorff limit $`F\subseteq\partial M`$ of the nonempty $`F_i`$. Weak convergence on closed shrinking neighborhoods gives
$$
                      \pi_M(F)\ge\limsup_i\mu_i(F_i)\ge\pi_M(F^{r/2}).
$$
Connectedness and full support make this impossible unless $`F=\partial M`$, when $`\pi_M(F_i^r)=1`$ eventually, also impossible. The Hausdorff distance of the two supports is bounded by the maximum transport distance, giving the site assertion.

In the uniform limit the zero-rate pairs are precisely $`(M,\pi_M)`$. The closure in the weak pair space of actual bad lists in (C4) avoids each such pair by the preceding argument. This is the reason a weak upper bound suffices here. For measurability, each fixed-target $`W_\infty`$ is continuous as a function of a labelled list of fixed length, since matching equal labels bounds its change by the maximum site displacement. An infimum of these continuous sums is upper semicontinuous on the list space. Now (C2) proves (C4).

For a chosen $`M\in\mathcal M`$ take fixed $`\epsilon>0`$ and the weight
$`f_\epsilon(x)=\exp(-\epsilon\,\operatorname{dist}(x,\partial M))`$.
Its maximum weighted area equals $`A`$, attained at $`M`$. Any other optimizer would be a uniform optimizer $`N`$ with all its affine mass on $`\partial M`$. Thus $`\partial N\subseteq\partial M`$ by full support. Then $`N\subseteq M`$, and rays from a common interior point show $`N=M`$. The only zero-rate pair for this fixed weight is $`(M,\pi_M)`$, so the argument for (C4) applies to it. With $`\epsilon=1/j`$, choose increasing integer thresholds $`n_j`$ so that for all $`n\ge n_j`$ the conditional probability of an error in the sum of the three distances at least $`1/j`$ is at most $`1/j`$. Use this weight for $`n_j\le n<n_{j+1}`$. The weights converge uniformly to one and select the prescribed phase. Conversely any deterministic limit under uniform weight convergence belongs to $`\mathcal M`$ by (C3). This proves the third-condition equivalence of §1. The second follows because each other maximizing body has open neighborhoods of zero lower exponential cost by the hull lower bound. If $`n\|\log f_n\|_\infty\to0`$ on the fixed wall, conditional probabilities change by factors $`e^{\pm o(1)}`$, so the selecting diagonal is not a claim about all small tilts.

There is also a test using only **uniform sampling in moving convex walls**. Let $`c(M)=\int x\,d\pi_M`$. If a linear functional $`v\cdot c(M)`$ takes distinct values on $`\mathcal M`$, some sequence of walls converging to $`K`$ has no deterministic conditional hull limit. In fact for small signed $`t`$, the map $`F_t(x)=x/(1-tv\cdot x)`$ takes $`K`$ to a convex body and maps segments onto segments. It preserves hulls and extremality and has Jacobian $`(1-tv\cdot x)^{-(d+1)}`$ by the rank-one determinant formula. Uniform samples in $`F_t(K)`$ pull back to this weight on $`K`$. Their limiting weighted functional is
$$
          J_t(L)=\int(1-tv\cdot x)^{-q}\,d\nu_L
               =\Omega(L)+qt\int v\cdot x\,d\nu_L+O(t^2)
$$
uniformly over $`L\subseteq K`$. Along $`t\downarrow0`$, every limit of maximizing $`L_t`$ is a uniform optimizer with **largest** $`v\cdot c`$, and along $`t\uparrow0`$ one with **smallest**. Indeed $`\Omega(L_t)\to A`$, and affine measures converge weakly along such a converging subsequence by upper semicontinuity on nonnegative tests together with convergence of masses. For upper semicontinuity on arbitrary nonnegative continuous tests use the positive weighted case just proved, adding a vanishing constant to the test before taking the $`1/b`$ power. Compare the expansion at $`L_t`$ to each uniform optimizer and retain $`\Omega(L_t)\le A`$ before dividing by $`|t|`$. This proves the extrema assertion. The two extremal families are compact and disjoint, hence separated. For each fixed $`t`$ the hull bound concentrates around the weighted maximizing family by compactness. Alternate signs of $`t\to0`$ and choose long blocks as for the density diagonal, using $`F_t\to\operatorname{id}`$ uniformly. The two subsequences concentrate near the respective separated families. This proves the test, with no premise or conclusion about the existence of a tie with different centroids.

## 7. Dependencies and limits

For the local and boundary estimates see Notes Local (L2)–(L3) and Boundary (B1)–(B10), with BoundaryErratum. The positive-curvature perturbation and projective change follow Rigidity and Contact. Compactness gives a separate upper semicontinuity argument. The local and compact arguments needed here are supplied above. The full empirical lower bound uses smooth inner approximation without requiring a prescribed limiting site set.

These are labelled iid conclusions only. For the distinct-polytopes model of [Bárány, Bureaux and Lund, v2, §6 Question 1](https://arxiv.org/pdf/1610.06400v2#page=17), the independent compact count lower bound and closed-family upper bound at the same positive pressure would yield a log upper bound $`-\mathfrak p_d(0)\Delta_r`$ at speed $`N^{db}`$ by the same subtraction. Those counting inputs require their own proofs. Neither iid tilts nor the cancelling labelled coefficient supply them. At a tie, leading rates alone do not decide subexponential selection for either fixed law.

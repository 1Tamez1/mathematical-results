# Note J1. Geometry and separation of first-order stationary bodies in a cube or simplex

## 1. Statements

Put $`m=d-1\ge3,\ \beta=1/(m+2),\ b=m\beta,\ a=m^2/2,\ q=a/(a-1)`$. Take a cube or regular simplex $`K`$ centered at zero with inradius one, full orthogonal group of symmetries $`G`$, and set $`E`$ of $`N`$ unit facet normals. Use generalized affine area $`\Omega(M)=\int_{\partial M}\kappa_M^\beta\,dS`$ with a.e. curvature, zero on thin sets. Write $`\mathcal S_K`$ for the compact convex sets $`M\subseteq K`$ with interior that satisfy
$$
           \limsup_{L\to M,\ L\ne M,\ L\subseteq K}
             \frac{\Omega(L)-\Omega(M)}{d_H(L,M)}\le0.                    \tag{1}
$$
Competitors are nonempty compact convex sets. This is the first-order stationarity of Note [AF3](AF3-FlowStationarity.md). It includes every global maximizer. Allow nonmaximal stationary bodies throughout.

**J1.** Every $`M\in\mathcal S_K`$ is $`G`$-invariant with $`\partial M\cap\partial K=E`$. It is strictly convex, with $`C^1`$ boundary and positive curvature and real analyticity off $`E`$. Its support pressure in Note [AF3](AF3-FlowStationarity.md) (1) is
$$
                  \lambda_M=\frac{db\,\Omega(M)}{N}\sum_{n\in E}\delta_n .
                                                                         \tag{2}
$$
The family is compact. It satisfies
$$
            |\Omega(M)-\Omega(M')|\le C\,d_H(M,M')^2\qquad(M,M'\in\mathcal S_K).
                                                                         \tag{3}
$$

**J2.** For $`M\in\mathcal S_K`$ put
$$
 L_M=\frac{(m^2-2)\Omega(M)}{(m-2)N|\mathbb S^{m-1}|},\qquad
 C_M=\frac{\sqrt{a-1}}a L_M^{-(m+2)/2},\qquad
 K_M=\frac{a-1}a(aC_M)^{-1/(a-1)} .
$$
Write $`p_M,h_M`$ for the degree-one gauge and support. At $`n\in E`$ take the inward graph $`(1-u_M(x))n+x`$, with $`x\perp n`$. In bounded contact charts near zero,
$$
 \begin{split}
       u_M(x)&=C_M |x|^a+O_{\rm Lip,*}(|x|^{a+1}),\\
       p_M(n+x)&=1+C_M |x|^a+O_{\rm Lip,*}(|x|^{a+1}),\\
       h_M(n+y)&=1+K_M |y|^q+O_{\rm Lip,*}(|y|^{q+1/(a-1)})\qquad (y\perp n).
 \end{split}                                                             \tag{4}
$$
Here the remainders satisfy the indicated bounds uniformly on $`0<r<r_0`$ in all tangential directions, including after any fixed number of angular and $`r\partial_r`$ derivatives. The differences of remainders for $`M,M'`$ satisfy the same bounds times $`d_H(M,M')`$. In particular all these gauges are $`C^2`$ and their homogeneous Hessians vanish at the contacts. Also, uniformly,
$$
        \Omega_M\{X\cdot n\ge1-t\}/t
                    \longrightarrow |\mathbb S^{m-1}| L_M
                     \quad(t\downarrow0),                                 \tag{5}
$$
where the numerator denotes the affine area of the indicated part of the surface.

**J3.** Any two distinct members of $`\mathcal S_K`$ are incomparable by inclusion. In any prescribed dense subset of $`\mathbb S^m\setminus E`$ there is a fixed finite nonempty list $`F`$ with
$$
              \max_{u\in F}(h_{M'}(u)-h_M(u))\ge c\,d_H(M,M')
                               \quad(M,M'\in\mathcal S_K),               \tag{6}
$$
for some $`c>0`$. The list applies in both orders. If $`\Omega(M')>\Omega(M)`$, then $`h_{M'}>h_M`$ near each pole in a sufficiently small punctured neighborhood for this pair, and the reverse strict inequality holds on a free open set. For either order of areas, the coincidence set on the unit sphere of any linear hyperplane for a distinct pair has Hausdorff dimension at most $`m-2`$.

These statements give necessary tests for an additional stationary point. They assert neither that one exists nor that stationarity implies global optimality.

## 2. Symmetry and radial regularity

Use Note [AF3](AF3-FlowStationarity.md) F7–9, Note [AF4](AF4-RegularContacts.md) F12 and Note [MP1](MP1-MountainPass.md) M2. Their hypotheses are exactly (1) with interior, including $`f=0`$ for MP1. We get compactness, continuity and positivity of affine area, a nonnegative pressure supported on $`h_M=h_K`$, and the lift inequality (4) of AF3 at every interior origin. If $`g`$ is a generating reflection, $`gM`$ is stationary by invariance, has the same area and the same projection along the line of reflection. Hence $`gM=M`$ by F12 with the identity map of the base. Coordinate flips and swaps generate the cube group, and transpositions in the sum-zero model of the simplex generate its group. Thus $`M`$ is $`G`$-invariant. This proof uses the stationary version F12 of the projection comparison.

The body contains zero in its interior by convexity and symmetry. It touches some facet since otherwise small dilations improve the positive area to first order. Hence it touches all facets. Positive definite gauge Hessians on the tangent spaces a.e. follow from (1) by increasing the gauge by $`t|\cdot|`$ as in Note [C1](C1-Contacts.md). The radial value factor loses at most $`O(t)`$ relatively and on any positive-measure singular set the determinant power gains at least $`c t^b`$ after integration, $`b<1`$. This is an inner change with Hausdorff cost $`O(t)`$. In particular a positive-area facet of $`M`$ is impossible. By irreducibility of the facet stabilizer on the tangent space as in C1, any contact away from the facet center would produce such a facet by taking the convex hull of its orbit. This proves the asserted contact set. Its convex hull supplies a fixed centered inner ball. A supporting plane common to $`M`$ and $`K`$ must meet $`K`$ at one of these relative interior facet points, hence has normal in $`E`$. Invariance and $`\int h_M\,d\lambda_M=db\,\Omega(M)`$ from AF3 give (2). Apply AF3 (5) at each of the two stationary bodies. The pressure term vanishes by the common contacts and $`|M\triangle M'|\le C d_H(M,M')`$ by the inner ball and outer bound, proving (3) for close pairs. Compactness gives the rest.

We record the regularity input from Note [RD1](RD1-RadialDeterminant.md) carefully since its statement D3 concerns global maximizers. Its proof **after** (1) there uses the lift inequality at each interior origin, supplied here directly by Note [AF3](AF3-FlowStationarity.md) (4). In fact (1) of RD1 is that same inequality. On a bounded gauge chart of $`M`$, the concave replacement inequality RD1 (2) follows by testing the lift inequality on the gauge with chart $`u+t(v-u)`$ for small positive $`t`$, and using concavity of $`(\det)^\beta`$. The coefficient $`u^{-m}`$ has positive upper and lower bounds and is Lipschitz. The positive part of the source has local $`L^{m+2}`$ bounds by the bounded subgradient image, and its possible negative part is carried by the preimages of $`E`$, by (2) above. Here $`u`$ denotes the chart gauge. Thus the approximation in RD1 §3, including the final interior square penalty comparison with RD1 (2), and the determinant estimates in §§4–5 apply unchanged. No global maximum is needed in those steps.

In the notation of RD1 the set $`C`$ of faces for the singular pressure directions is exactly $`E`$. Below we prove that the normal is unique at each $`n\in E`$ from a graph estimate independent of this regularity argument. It follows that for each other boundary point $`X`$ the union $`S(X)`$ of all supporting faces incident to $`X`$ is disjoint from $`E`$, since the normal at $`n`$ exposes only $`n`$. Hence the localization proof in RD1 §6 gives local strict convexity and $`C^{1,\eta}`$ regularity near $`X`$. More explicitly one may choose the necessary separating chart about an interior origin sufficiently near a regular singleton exposed point outside $`S(X)`$. Such a point exists already from positive definite second-order expansion at a.e. point in the radial chart, since a boundary segment would contradict this expansion, and a point other than $`X`$ having only singleton incident faces cannot be in $`S(X)`$. The negative source on a buffer of the resulting compact contact union vanishes. The two determinant bounds for the common approximants on the local dual section and the single-valuedness inference of that section of RD1 therefore apply. This accounts for the extension from the hypotheses of RD1.

A sufficiently small free patch is a physical graph. If a convex graph replacement agrees in a collar, mixing a fraction $`t`$ of it into the graph preserves feasibility for small $`t>0`$, by the wall slack and opposite endpoint gap. Its Hausdorff change is $`O(t)`$ and area gain is at least $`t`$ times the full graph gain by concavity of $`(\det)^\beta`$. Thus (1) implies affine maximality on the patch. Local strict convexity now gives smooth positive curvature by Sheng–Trudinger–Wang, Proposition 2.1, and the analytic fourth-order elliptic equation gives analyticity by Morrey. In graph variables with Hessian $`A>0`$ its symbol up to sign is a positive constant times $`(\det A)^\beta(\xi^TA^{-1}\xi)^2`$. The normal map has an analytic inverse on the free part. Together with the singleton contacts this gives the full asserted strict convexity, unique normals and $`C^1`$ regularity, the latter by closedness of the normal graph.

## 3. The cap estimates from (1)

Here we use only the already established symmetry, contact locations, uniform inner ball and compactness. Take the inward graph about $`n`$ with value zero at the contact. Set $`D_s=\{u_M\le s\}`$, $`R_s=\max_{D_s}|x|`$ and $`I_s=\int_{D_s}(\det D^2u_M)^\beta`$ with a.e. Hessian. For small fixed chart radius the opposite endpoint has a uniform gap and other wall inequalities have fixed slack. The small caps lie uniformly inside these charts by compactness and singleton contact. The orbit argument of C1 gives $`B_{\eta R_s}\subset D_s\subset B_{R_s}`$ for some $`\eta>0`$.

For compactly supported nonnegative convex graph replacements the full no-gain property follows as at the end of §2, since mixing preserves nonnegativity. This applies also to the fixed ball of the contact chart after shrinking. The quadratic replacement and convex boundary layer estimate of C1 (4)–(5) thus give
$$
                    c(s R_s^m)^b\le I_s\le C(s R_s^m)^b.                   \tag{7}
$$
For the lower bound linear in $`s`$, mix into $`u_M`$ the fraction $`t`$ of $`\max(u_M,s)`$. This loses precisely $`[1-(1-t)^b]I_s`$ since inside the section the a.e. Hessian scales by $`1-t`$, and its boundary is null. The new smallest height is $`ts`$. Refit by stretching the normal direction about the opposite facet in the cube, or dilating about the opposite vertex in the simplex, by $`H/(H-ts)`$ where $`H`$ is the corresponding altitude. This sends the truncated container into $`K`$. Put $`\sigma=b`$ for the cube and $`\sigma=db`$ for the simplex. The area factor is $`(1-ts/H)^{-\sigma}`$. These changes have Hausdorff cost $`O(t)`$ at fixed $`s`$. Applying (1) at $`t\downarrow0`$ gives
$$
                  b I_s\ge \sigma s\,\Omega(M)/H.
$$
Together with (7) this proves $`R_s\ge c s^{2/m^2}`$.

For the reverse estimate the only additional global comparison in the proof of C1 is (8) there. Take a convex replacement agreeing in an outer collar on the normalized graph and bounded below by $`-B`$ for a fixed $`B>0`$. On the original graph mix a fraction $`t`$ of the scaled replacement. Its height is at least $`-tBs`$, with all other wall bounds satisfied for small $`t`$. Apply the inverse refit $`H/(H+tBs)`$ with area factor $`(1+tBs/H)^{-\sigma}`$. Before refitting, the area gain is at least $`t(sR_s^m)^b`$ times the normalized graph gain, by concavity. Apply (1) for each fixed body and scale, sending $`t\downarrow0`$ first. The normalized graph gain is at most
$$
                   \frac{\sigma B s\,\Omega(M)}{H(sR_s^m)^b}.                \tag{8}
$$
This bound is uniform and tends to zero if $`R_s/s^{2/m^2}\to\infty`$.

Thus C1's argument after (8) there applies without a uniform remainder in (1). In detail (7) and the upper boundary layer estimate give the section volume drop C1 (7). On normalized sections with diverging radius ratio, the exterior supporting planes in the belt and a slightly lifted limiting replacement as in C1 (9) give affine maximality near the limit origin by (8) and local upper semicontinuity. The orbit argument and local integrability rule out a nonzero subgradient there. The strict cone condition of Sheng–Trudinger–Wang Lemma 2.3 gives smooth positive curvature near zero in that limit, and the finite-step contraction C1 (10) bounds the original radius ratios. Consequently $`u_M\asymp |x|^a`$ uniformly. In particular every contact has unique normal. This completes the geometric input for §2.

## 4. The coefficient, the remainder and its dependence on the body

The contact graphs now satisfy precisely the power and nonnegative replacement assumptions of Note [Lat-R1](Lat-R1-Profiles.md), so we have smooth positive curvature on punctured patches and uniform scaled annular compactness there. As in Note [H1](H1-ContactAll.md) §2 higher derivatives follow by interior bootstrapping. In each patch use the same radial cutoff $`\chi`$ compactly supported and equal to one near zero. Change every inward graph to $`u_M+s\chi`$ and dilate by $`(1-s)^{-1}`$. The transition annuli are strictly curved and compact, so the change preserves convexity and the final dilation restores all facet bounds for either sign of small $`s`$. The Hausdorff change is $`O(|s|)`$. By (1) the derivative vanishes, whence, writing $`A=D^2u_M`$,
$$
             \int(\det A)^\beta A^{-1}:D^2\chi=-m(m+1)\Omega(M)/N .         \tag{9}
$$
As in H1, the identity is unchanged under $`u_M(s\,\cdot)/s^a`$ at any fixed normalized annulus of transition for small positive $`s`$.

The rest of the leading-order argument in H1 §§3–5 uses the smooth free equation, the two-sided growth, annular compactness, symmetry and (9). For clarity about uniformity, first apply the level identity H1 (7) to one fixed $`M`$. The quantity $`B(t)`$ there is nonincreasing, bounded at zero, and rescales by $`B_s(t)=B(s^a t)`$. Every tangent limit therefore has constant $`B`$. The nonnegative terms in H1 (6) and the homogeneous classification in its §5 imply a radial tangent $`C'|x|^a`$. Equation (9) yields
$$
  |\mathbb S^{m-1}|(a C')^{-2/(m+2)}(a-1)^\beta
                         \left(m-1-\frac1{a-1}\right)=m(m+1)\Omega(M)/N .
$$
This gives $`C'=C_M`$. The limit $`B(0+)`$ need no longer be common to all bodies. It is the value at height one for $`C_M|x|^a`$, a continuous function of $`M`$ by (3). For fixed small positive $`t`$, annular compactness gives continuity of $`B(t)`$ as in H1. Dini's theorem on the compact stationary family and monotonicity again give uniform convergence to $`B(0+)`$. Thus varying-body tangents also have constant level quantity, and the same classification and pressure formula give the uniform leading term with convergence through every fixed annular derivative. This also gives (5) by the unit cap integration in H1 §5. The level identity uses H1's adaptation of the affine Bernstein level method cited there.

For the rate, consider the rescaled graph $`\widetilde u_M=u_M/C_M`$ on the same small ball. These graphs have common leading coefficient one and common nonzero right side in (9), since the right side is multiplied by $`C_M^{1-b}`$, and $`C_M^{1-b}\Omega(M)`$ is constant. The free graph equation is preserved. The coefficients $`C_M`$ range over a compact subset of positive numbers and are Lipschitz in the body by (3). Hence on a smaller fixed ball $`\|\widetilde u_M-\widetilde u_{M'}\|_\infty\le C d_H(M,M')`$. Here the corresponding unscaled estimate follows from endpoint comparison on a buffered ball with uniform Lipschitz bound, as in Note [K1](K1-Coefficients.md) §3.

We can consequently apply the model and start of the extraction argument Note [K1](K1-Coefficients.md) §§2–3 through its (8) to the normalized graphs. In more detail the limiting Hessian pairing in K1 (6) is now the same for all graphs. For $`h=a/2`$ the rates about $`r^h`$ are
$$
      \pm\sqrt{h^2+(a-1)j(j-2)},\qquad j=l,\ l+m
$$
for spherical degree $`l`$. Invariant degrees one and two are absent. For a graph difference from the model divided by $`r^a`$, the rate zero is a constant and all positive invariant rates exceed one. For example $`h^2+3(a-1)>(h+1)^2`$ since $`m^2>4`$. The translated record estimate of K1 §3, with any exponent strictly between one and the first positive rate, excludes the constant by testing (9) in a fixed transition annulus. Its derivative in the constant mode is nonzero since $`b-1\ne0`$. This gives the individual bounds at that exponent. A record for a normalized pair difference with exponent exactly one is then attained at finite time. Unbounded such records tending to the contact would give a nonzero entire model solution bounded by $`e^{-s}`$ on the whole translated cylinder, impossible by absence of that rate. Interior estimates on translated strips give the derivative bounds too. Thus $`\widetilde u_M=|x|^a+O_{\rm Lip,*}(|x|^{a+1})`$. Multiplying back by $`C_M`$ proves the graph assertion of (4).

The gauge satisfies $`p_M(n+x)=1+p_M(n+x)\,u_M(x/p_M(n+x))`$. In this scalar implicit equation the derivative in the gauge of the right side is $`O(|x|^a)`$, so substitution and differentiation give the asserted expansion, since $`2a>a+1`$. The same estimates for differences follow by subtracting and absorbing this small multiple at each derivative order. For the support set $`s=|y|^{1/(a-1)}`$, $`\theta=y/|y|`$. Maximize $`\theta\cdot z-s^{-a}u_M(sz)`$ on a fixed annulus containing the maximizing point by the uniform growth and leading term. The limiting pair of data is the value $`K_M`$ at $`z=(a C_M)^{-1/(a-1)}\theta`$ with uniformly invertible Hessian. The error in the objective is $`O_{\rm Lip,*}(s)`$, including any fixed number of $`z`$-derivatives on the annulus. The gradient equation gives a change of optimizer by $`O_{\rm Lip,*}(s)`$, by the inverse Hessian and differentiating the equation, or the implicit function theorem with the displacement as unknown. In taking differences, the evaluation at different limiting points costs $`O(s)d_H(M,M')`$ in the error terms by the next derivative bound. Multiply the maximum by $`s^a`$ to obtain the last formula in (4).

## 5. Comparison

Positive curvature and real analyticity give real analytic support functions off $`E`$. Their restrictions to any hyperplane sphere minus $`E`$ are analytic on a connected set since $`m-1\ge2`$. Identical restrictions would give identical projections, hence identical bodies by AF4 F12, interchanging the two so the area comparison is in the required order. Otherwise the zero set is covered by countably many hypersurface patches there by applying the regular level theorem to suitable derivatives at each finite-order zero. Adding the finite exceptional set gives the dimension claim.

For signed comparisons, the spectral identity of Note [Z1](Z1-Balance.md) §§2–3 applies. Here are the details of the input check. Write $`Hf=\nabla^2_S f+fI`$, $`D=\mathbb S^m\setminus E`$, and use a positive function $`r`$ on $`D`$ equal to distance from $`E`$ close to it and comparable to one on the rest. The two supports have the same values and gradients at each pole. By (4), along their segment the matrix $`Hh_t`$ is uniformly comparable to $`r^{q-2} I`$. Its quotient by this power extends continuously in polar coordinates and depends continuously on the bodies in uniform norm. On the core this follows from smooth convergence on free patches. Indeed Hausdorff convergence and convexity give endpoint and gradient convergence there, positive supporting-plane gaps of the smooth strictly convex limit give a common convexity modulus on buffered domains, and Trudinger–Wang, Theorem 4.2, followed by bootstrapping, gives the smooth convergence. At each endpoint $`(\det Hh)^{-\beta}`$ solves the cofactor equation in Z1 (4) by (2), and has exactly the weighted bounds there. In particular these data give Z1 (3)–(4) with continuous limiting matrices, even when the limiting coefficients differ between the two endpoints. The argument for the simple top Dirichlet eigenvalue, its differentiation and its integrating factor in Z1 (5)–(9) uses precisely these estimates and equations. It does not require the two endpoint pressures to have identical masses. Thus
$$
           \int_D(h_{M'}-h_M) W_{M,M'}\,d\omega=0
$$
with $`W`$ positive a.e. and $`r^qW`$ continuous into $`L^1`$ including the diagonal, as defined in Z1 (8). This proves noncontainment.

For distinct pairs put $`v=(h_{M'}-h_M)/d_H(M,M')`$. On the free core such functions are smoothly precompact on compact subsets as in K1 §4. When the limiting bodies agree, the graph differences divided by Hausdorff distance are uniformly bounded on fixed buffered domains and satisfy the averaged strongly elliptic equation K1 (6) with uniformly smooth coefficients. The local Legendre transformation transfers compactness to support coordinates. On the ends, (4) gives precompactness even for $`v/r^q`$ in the uniform norm, by first extracting limits of the bounded leading coefficient differences divided by distance. The remaining tails then tend uniformly to zero. This is the change from Z1 §4, where the leading coefficients already agree. Along any sequence of pairs a subsequential limit of $`v`$ has norm one and integrates to zero against the limiting $`W`$, by the weighted continuities. It takes both strict signs on free patches. Compactness of the closure in the uniform norm and a finite subcover by positivity at points in the prescribed dense set now give (6). Finally $`K_M`$ is strictly increasing in $`\Omega(M)`$, so different areas have the stated near-contact ordering by (4).

## 6. Input versions and checks

* Note [AF3](AF3-FlowStationarity.md), F7–9. Note [AF4](AF4-RegularContacts.md), F12. Note [MP1](MP1-MountainPass.md), M2 compactness. Note [RD1](RD1-RadialDeterminant.md), proof following (1) through D3 with AF3 (4) providing (1).
* Note [C1](C1-Contacts.md), graph and section argument with (8) supplied here. Note [Lat-R1](Lat-R1-Profiles.md), R1–5 for families with the stated replacement property. Note [H1](H1-ContactAll.md), §§2–5 with the prior level-method attribution in §6. Note [K1](K1-Coefficients.md), §§2–3 through (8) and the core argument of §4. Note [Z1](Z1-Balance.md), §§2–4.
* [Sheng, Trudinger and Wang, Lemma 2.3 and Proposition 2.1](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=5). [Trudinger and Wang, The affine Plateau problem, Theorem 4.2](https://arxiv.org/pdf/math/0405541#page=17). [Morrey, §6.7 Theorem 6.7.6](https://www.math.sci.hokudai.ac.jp/~jimbo/morrey.pdf#page=141), scan.
* In the 4D cube $`m=3,N=8`$, (2) gives $`3\Omega(M)/10`$ per atom and (5) gives $`7\Omega(M)/8`$. The interpolation in §3 is necessary since (1) alone need not compare areas of a fixed replacement and the original. Continuity of area in the stationary family does not give a common coefficient in (4) without equal area.

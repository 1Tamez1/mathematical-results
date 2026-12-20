# Note M2. Finite measurements in any projection and the multiplicity of nearby walls

## 1. Statements

Put $`m=d-1\ge3`$, and take an original cube or regular simplex centered at the origin with inradius one. With $`E`$ its unit facet normals, let
$$
           K(z)=\bigcap_{n\in E}\{X:(n+z_n)\cdot X\le1\},\qquad
           |z|=\max_n |z_n|.
$$
Only these planes move. For all small $`|z|`$, write $`\mathcal M(z)`$ for all global maximizers of generalized affine surface area among nonempty compact convex subsets of $`K(z)`$, $`A(z)`$ for the value and $`\Delta_z(L)=A(z)-\Omega(L)`$, using zero area on thin sets. Use $`\Phi(t)=t^2`$ for $`m=3`$, $`t^2/(1+\log^+(1/t))`$ for $`m=4`$, $`t^{m/2}`$ for $`m>4`$, and $`\Phi(0)=0`$. Denote support functions by $`h_L`$ and gauges by $`p_L`$, the latter when the origin is interior.

**T1.** Choose any nonempty relatively open patch of $`\mathbb S^{m-1}`$ and any dense list there. There is a nonempty finite initial segment $`F`$ and constants $`C,\epsilon>0`$ such that simultaneously for **all** linear isometric embeddings $`\iota:\mathbb R^m\to\mathbb R^{m+1}`$, $`|z|,|z'|\le\epsilon`$, $`M\in\mathcal M(z)`$, and $`L\subseteq K(z')`$ nonempty compact convex,
$$
 \Phi(d_H(M,L))
      \le C\left\{\Delta_{z'}(L)+\Phi(|z-z'|)
          +\Phi\left(\max_{u\in F}|h_L(\iota u)-h_M(\iota u)|\right)\right\}. \tag{1}
$$
In particular a fixed finite set of measurements in any rotated copy of that patch determines a maximizer of the known wall among all its maximizers, with a uniform Lipschitz inverse.

One may also allow erasures. Take finite sampling sets $`F_j`$ in the patch whose uniform probability measures converge weakly to a probability measure absolutely continuous with respect to surface area on $`\mathbb S^{m-1}`$. For each fixed $`0<\theta\le1`$, (1) holds with common constants for all sufficiently large $`j`$ and **every** subset of $`F_j`$ retaining at least $`\theta |F_j|`$ points.

One can instead use the **one-sided** maximum $`\max_{u\in U}(h_L(u)-h_M(u))_+`$ with the fixed list $`U`$ of Note [V1](V1-SelectionAll.md) in a single chamber of the original wall. Thus distinct maximizers of any one such perturbed wall are never nested. Adding the supporting planes of any one of them at these sites makes it the unique global optimizer, with the same lower order $`\Phi`$ in the deficit bound, including in every intermediate wall between that body and the resulting cut polytope. The offsets are existential.

**T2.** In any prescribed nonempty open patch of the ambient $`\mathbb S^m`$, finitely many gauge evaluations $`\eta`$ from a dense list can be chosen so that
$$
  (z,M)\longmapsto (z,\eta(p_M)),\qquad
     |z|\le\epsilon,\quad M\in\mathcal M(z)                                \tag{2}
$$
is bi-Lipschitz onto a compact subanalytic set. The source metric is $`|z-z'|+d_H(M,M')`$. The value $`A(z)`$ is also subanalytic here. The number of connected components of each $`\mathcal M(z)`$ is uniformly bounded. Each fiber is either finite or contains a nonconstant arc of maximizing parameters analytic in a moving-coordinate chart of Note [M1](M1-Moving.md). The sets of $`z`$ giving each finite cardinality and giving an infinite family are subanalytic. For some finite $`\nu>0,\ c>0`$, uniformly for all nonempty compact convex $`L\subseteq K(z)`$ with $`|z|\le\epsilon`$,
$$
 \Delta_z(L)\ \ge\
 c\left(\inf_{|z'|\le\epsilon,\,M'\in\mathcal M(z')}
                     \{|z-z'|+d_H(L,M')\}\right)^\nu.                    \tag{3}
$$
This is distance to the full graph, allowing the wall to vary.

**T3.** Along every real analytic path $`z(t)`$ with $`z(0)=0`$, for all sufficiently small $`t>0`$ the number of maximizers is constant, allowing infinity. In the finite case they can all be enumerated by analytic parameter branches after $`t=s^q`$ for some positive integer $`q`$. In the infinite case the same holds for any prescribed finite number of distinct branches, with $`q`$ allowed to depend on that number. The value also admits such a convergent expansion. For each pair of distinct chosen branches their Hausdorff separation is comparable to $`t^\gamma`$ for a nonnegative rational $`\gamma`$, possibly zero. The same holds for the maximum absolute discrepancy of the projected support probes in (1), uniformly over frames.

There is no assertion of a tie or uniqueness for the starting wall, no computation of the list lengths, and no uniform fiberwise exponent in (3) asserted across a possible change of maximizers. Analytic dependence of the gauges in T3 uses the coordinates of Note [M1](M1-Moving.md).

## 2. A projection detects every infinitesimal kernel direction

Let $`M\in\mathcal M(0)`$, $`p=p_M`$. The energy kernel of $`Q=J''(p)`$ in Note [B1](B1-AnalyticAll.md) is invariant under the full original reflection group. For every kernel member $`v`$, the corresponding infinitesimal support variation
$$
                  g(u)=-h_M(u)v(X(u))
$$
is analytic off $`E`$, by Note [V1](V1-SelectionAll.md) §2. Here $`X(u)`$ is the support point at $`u`$. We show that vanishing of $`g`$ on a relatively open patch in the sphere of **any** linear hyperplane implies $`v=0`$. This uses a projection argument adapted from Note [B1](B1-AnalyticAll.md) §3. The direction need not generate a symmetry.

Let $`e`$ be a unit normal to the hyperplane. If $`g`$ vanishes on such a patch it vanishes on all free normals perpendicular to $`e`$ by connectedness and analytic continuation, since the sphere dimension is $`m-1\ge2`$ and the excluded set is finite. Project $`M`$ along $`e`$ onto $`P\subset e^\perp`$. The endpoint graphs are $`X_\pm(y)=y+f_\pm(y)e`$ over the interior, where $`f_+`$ is concave and $`f_-`$ convex. Each edge fiber is a singleton by strict convexity. At both types of fibers the endpoint maps are continuous, with the two agreeing at the edge. For the edge this follows by compactness and uniqueness. Interior endpoints have $`\partial_e p\ne0`$, since a supporting plane with normal perpendicular to the fiber would put $`y`$ on the edge.

Cut $`v`$ off smoothly near the contact rays to give $`v_j\to v`$ in the energy space, eventually equal to $`v`$ on each compact free patch, as in B1 §3. On the surface put
$$
                       w_j(X)=-v_j(X)/\partial_e p(X).
$$
The quotient extends smoothly through free edge points. There the denominator vanishes, and its derivative along the tangent vector $`e`$ is $`p_{ee}>0`$ by free curvature and $`e`$ not being radial. Its zero set on the surface is exactly the free edge there. The numerator vanishes on this set by the hypothesis on $`g`$. Division in the local coordinate $`\partial_e p`$, by integrating the normal derivative of the numerator in that coordinate, gives the smooth extension. Use zero where the cutoff vanishes near the contact rays. Extend $`w_j`$ smoothly to an ambient function of compact support away from those contacts, by a thin collar of its compact free support.

For fixed $`j`$ and small real $`\tau`$ the ambient map $`X\mapsto X+\tau w_j(X)e`$ is increasing on every projection line and is a diffeomorphism. The moved boundary bounds a feasible convex body. Indeed it is unchanged near contacts and remains strictly positively curved on the affected compact part by smoothness, with uniform slack in the original wall there. Radial projection of the moved surface to the sphere is still a diffeomorphism of the needed finite regularity, being $`C^1`$-close as a parametrized map to the original radial projection, which was invertible. Equivalently, compose with the original inverse, then use local invertibility and degree one. The new positive gauge has nonnegative homogeneous Hessian by this curvature check and agrees with $`p`$ elsewhere, which proves convexity. Its derivative at zero is $`v_j`$ by differentiating the boundary condition. The second gauge derivative is supported on a compact free patch, so free stationarity identifies the area second derivative with $`Q(v_j,v_j)`$.

The moved endpoints are exactly $`f_\pm+\tau w_j(X_\pm)`$ in fiber coordinates. Their area integrands on the interior are
$$
          (\det(\mp D^2(f_\pm+\tau w_j(X_\pm))))^{1/(m+2)} .
$$
This is the graph area formula used in Note [B1](B1-AnalyticAll.md), with derivatives in $`y`$. The free edge has surface measure zero since it is locally the regular zero set above, and the remaining edge points are among finitely many contacts. The same holds for its smooth ambient motion. Off the finitely many projected contacts both endpoint graphs are smooth with positive signed Hessians. Concavity of determinant to this power gives nonpositive centered second differences of the integrands. On any compact subdomain $`P'`$ of the open projection missing projected contacts, retain just that subdomain's second differences and take their limit. Strict quadratic negativity at the positive matrices gives
$$
              -Q(v_j,v_j)\ge c_{P'}\int_{P'}\sum_\pm
                                         |D^2(w_j(X_\pm))|^2
$$
with $`c_{P'}>0`$ independent of $`j`$.

The left side tends to zero, so $`w_\pm=-v(X_\pm)/\partial_e p(X_\pm)`$ are affine functions on the interior minus those projections, which is connected. The quotient for $`v`$ has the same smooth edge extension on each free patch. Thus the two affine functions agree at the free edge and hence on the entire edge by density, so are one affine function. There is a contact $`n\in E`$ with $`e\cdot n\ne0`$, since the normals span. Its projection is interior by uniqueness of the normal and the endpoint there has $`\partial_e p(n)\ne0`$. In coordinates $`X=(n+x)/p(n+x)`$, projection to $`e^\perp`$ has invertible derivative $`\pi|_{n^\perp}`$ at zero since the chart gauge equals $`1+O(|x|^{m^2/2})`$. Any nonzero affine quotient would give a nonzero constant or linear leading term of $`v(n+x)`$. Neither belongs to the energy space requiring $`r^{-m^2/4}v(n+x)`$ in cylinder $`L^2`$. The quotient must vanish, and hence so does $`v`$ by continuity. This proves the claimed infinitesimal injectivity.

## 3. Uniform finite tests

If (1) fails, take the first $`j`$ points of the list, $`C=j,\ \epsilon\downarrow0`$, and violating examples $`M_j,L_j,z_j,z'_j,\iota_j`$. Write $`D_j=d_H(L_j,M_j)>0`$. Then
$$
  \Delta_{z'_j}(L_j)=o(\Phi(D_j)),\qquad |z_j-z'_j|=o(D_j),\qquad
 \max_{\text{first }j}|h_{L_j}(\iota_j u)-h_{M_j}(\iota_j u)|=o(D_j).
$$
Here $`\Phi`$ is increasing and comparable under any fixed positive rescaling on bounded arguments. Pass to limits of the frames and bodies by compactness. By Note [M1](M1-Moving.md) §6 and upper semicontinuity the two limiting bodies are old maximizers. If distinct, their supports agree on the entire indicated open patch in the limiting frame by density and continuity. This violates Note [G1](G1-FreeRegularity.md) G3. Thus $`D_j\to0`$, with common limit $`M`$.

Use the single chart $`P(k,z)`$ of Note [M1](M1-Moving.md) based at $`M`$. By its (3), writing $`k_j=\ell(p_{M_j}-p_M)`$, $`k'_j=\ell(p_{L_j}-p_M)`$, one has
$$
    p_{M_j}=P(k_j,z_j),\qquad
    p_{L_j}=P(k'_j,z'_j)+o(D_j)
$$
in sup norm. Indeed $`J(P(k'_j,z'_j))\le A(z'_j)`$. All nearby bodies have common ball bounds so the gauges exist and gauge sup distance is comparable with Hausdorff distance. In particular $`k'_j-k_j=O(D_j)`$. After extraction, the normalized gauge differences converge uniformly to
$$
 \frac{p_{L_j}-p_{M_j}}{D_j}\ \longrightarrow\
        v=D_k P(0,0)\,\lim_j\frac{k'_j-k_j}{D_j}\ne0.
$$
Use continuous differentiability in fixed coordinates from M1 and $`|z'_j-z_j|=o(D_j)`$. The limit is a nonzero old kernel direction by M1 and the lower comparability bound.

The normalized support differences then converge uniformly on the sphere to $`g(u)=-h_M(u)v(X(u))`$. In fact maximize $`u\cdot x/p_L(x)`$ over unit $`x`$ and bound the difference using maximizing directions at both ends. For $`u_j\to u`$, any such maximizing directions for the two bodies converge to the unique radial direction of $`X(u)`$ by strict convexity at the limit. The quotient bound gives exactly the formula, even for nonsmooth $`L_j`$. Compactness yields uniform convergence. Hence $`g`$ vanishes on the limiting projected patch, contrary to §2. This proves T1's first assertion.

For the erasure assertion suppose the estimate fails along a subsequence of sample sets, with $`C\to\infty`$ and $`\epsilon\downarrow0`$ as before. On the fixed frame sphere the normalized differences then converge uniformly on a subsequence to either the nonzero normalized support difference of two old maximizers restricted to the limiting frame, or the restriction of $`g`$ from §2. Both limits vanish on sets of surface measure zero. Indeed for the latter the analytic function is nonzero on the connected projected sphere off the finitely many old contacts. In a countable analytic atlas its zeros are covered by countably many smooth hypersurface pieces, by choosing at each zero a derivative vanishing there with nonzero gradient, using finite vanishing order and the implicit function theorem. For the former use G3. The retained measurements have normalized absolute discrepancies tending uniformly to zero. Thus every closed sublevel set of the absolute limit function at a strictly positive level eventually contains at least a fraction $`\theta`$ of each sample set. Its limiting probability is at least $`\theta`$ by weak convergence on closed sets. Sending the level to zero contradicts absolute continuity.

For the one-sided estimate use the very same contradiction with the fixed $`U`$. In the distinct-limit case the old one-sided estimate Note [V1](V1-SelectionAll.md) (1) applies to the two global maximizers, and in the coalescing case $`U`$ detects a strictly positive value of $`g`$ by V1's kernel test. Thus that estimate persists, including when $`z=z'`$. Applying it in both orders proves noncontainment. A competitor inside the added supporting planes has zero one-sided excess, giving the asserted selection and the same comparison on every intermediate wall.

There is also an ambient gauge test. Fix a relatively compact nonempty open subpatch of the prescribed ambient patch with closure missing $`E`$. In the same contradiction argument use gauges evaluated at a dense list there, restricting for now to pairs of maximizers. Distinct limiting gauges are analytic off $`E`$ by Note [G1](G1-FreeRegularity.md) and radial transversality. They cannot agree on the patch by analytic continuation. A nonzero kernel limit cannot vanish there either, by analyticity off $`E`$ as in Note [V1](V1-SelectionAll.md) §2. This gives
$$
       d_H(M,M')\le C'\big(|z-z'|+|\eta(p_M)-\eta(p_{M'})|\big)             \tag{4}
$$
for a finite list, with the reverse Lipschitz bound on the measurements from the common ball bounds. This proves the metric part of (2).

## 4. Finite-dimensional sets and stability of their graph

Choose the disjoint coordinate cutoffs in Note [M1](M1-Moving.md) §3 to avoid the closed ambient gauge subpatch, reducing the neighborhoods as needed. Its construction allows this since the subpatch stays off $`E`$. Thus all the gauges in the finite family of M1 §6 are analytic in $`(k,z)`$ into $`H^s`$ on this fixed subpatch. In particular each component of $`\eta(P_j(k,z))`$ is real analytic in the parameters, since evaluation there is continuous linear in this Sobolev space. We make no analytic assertion about evaluation at a moving singular point in fixed coordinates.

Use the small closed parameter balls of M1, on each of which $`J_j(k,z)=J(P_j(k,z))`$ is analytic on a neighborhood. By M1 (4), $`A`$ is a continuous maximum over this finite collection of compact domains. Its graph is compact subanalytic. Indeed achievable value pairs $`(z,a')`$ with $`a'=J_j(k,z)`$ are projections of compact semianalytic sets. Exclude pairs for which a strictly larger value is achieved in any chart by projection and the complement theorem. All domains here are bounded with compact closure within the neighborhoods of analyticity. We use Bierstone–Milman §§3 and 6 as specified below. In each chart the set
$$
        S_j=\{(k,z): J_j(k,z)=A(z)\}
$$
on the closed balls is compact subanalytic. Its images under $`(k,z)\mapsto(z,\eta(P_j(k,z)))`$ form (2)'s image, proving the subanalytic assertion. Every optimizing body appears, and repetitions are identified exactly by (4).

The projection of this image onto the wall parameter has a uniform bound on the number of connected components in its fibers by Bierstone–Milman Theorem 3.14 and compactness. By (4) this is the same bound as for the original maximizing families. Each fixed wall cuts out in each parameter ball a semianalytic zero set of $`J_j(k,z)-A(z)`$. If the family is infinite, one such set is infinite and contains an analytic arc by finite local analytic stratification and compactness. The arc can be taken injective on a subinterval in that chart, and distinct parameters there represent distinct gauges by the moment identity. Otherwise the cardinality is bounded by the component bound. For each integer $`n`$, existence of $`n`$ distinct maximizers is subanalytic by projecting $`n`$ copies of the compact measured image at equal $`z`$ with pairwise inequalities of their vectors. This and the component bound give the cardinality assertions by taking differences.

To prove (3), in each ball with nonempty $`S_j`$ use the subanalytic Łojasiewicz inequality
$$
          A(z)-J_j(k,z)\ge c_j\,\operatorname{dist}((k,z),S_j)^{\nu_j}.
$$
It applies to the nonnegative continuous functions on the compact domains with compact subanalytic graphs, by Bierstone–Milman Theorem 6.4 and Remark 6.5. Empty zero sets can instead be handled by a positive lower bound. Let the distance inside parentheses on the right of (3) be $`\delta(z,L)`$. Whenever a competitor lies in the comparison neighborhood of chart $`j`$, with moments $`k`$ in its chosen closed ball, Note [M1](M1-Moving.md) (3) and Lipschitz dependence of the chart give
$$
 \begin{split}
 \Delta_z(L)&\ge A(z)-J_j(k,z)+c'_j\Phi(\|p_L-P_j(k,z)\|_\infty),\\
 \delta(z,L)&\le C_j\left(\|p_L-P_j(k,z)\|_\infty+
                           \operatorname{dist}((k,z),S_j)\right)
 \end{split}
$$
when $`S_j\ne\varnothing`$. Increase the exponent to a common finite value at least $`m+2`$ and all the $`\nu_j`$ to obtain (3) locally. The comparison neighborhoods with moments in the interiors of the balls cover the maximizing graph after shrinking the wall range, by M1 §6. The remaining competitor pairs lie in a compact class disjoint from that graph, using Hausdorff compactness and closed feasibility for the variable walls. Their deficit is bounded away from zero by continuity of $`A`$ and upper semicontinuity of $`\Omega`$, proving (3).

## 5. Real analytic paths

Restrict to a small compact path interval $`0\le t\le t_0`$ on which all the above statements hold. The cardinality classes pull back to subanalytic sets of $`t`$, by restriction of the analytic map and bounded projection. These have finitely many connected components here. Hence exactly one of the finitely many possibilities holds for all small positive $`t`$.

Take a positive integer $`r`$ no larger than this eventual cardinality. Choose $`r`$ distinct maximizers along a sequence $`t_i\downarrow0`$ and pass to fixed representing chart indices $`j_1,\ldots,j_r`$. In the product of their compact parameter balls with the closed time interval impose
$$
           (k_a,z(t))\in S_{j_a}\qquad(1\le a\le r).
$$
The resulting set $`X`$ is compact subanalytic. In this definition coincidences are allowed. The analytic function
$$
  H=t\prod_{a<b}
       |\eta(P_{j_a}(k_a,z(t)))-\eta(P_{j_b}(k_b,z(t)))|^2
$$
is nonnegative on $`X`$, and positive on the chosen sequence. For $`r=1`$ use $`H=t`$.

By the uniformization theorem of Bierstone–Milman, Theorem 0.1, there is a proper analytic map from an analytic manifold onto the closed subanalytic set $`X`$. Lift the sequence and pass to a limit upstairs by properness. The pullback of $`H`$ is a nonzero analytic germ there, since it is positive along the sequence. In local coordinates choose a line through the point on which its first nonzero homogeneous Taylor term is nonzero. On the resulting analytic arc for small positive parameter $`s`$ we have $`H>0`$. The time coordinate is real analytic, vanishes at zero and is positive for $`s>0`$, so has the form $`s^q u(s)`$ with $`q\ge1,\ u(0)>0`$. An invertible analytic reparametrization by $`s\,u(s)^{1/q}`$ gives $`t=s^q`$. These are the required distinct analytic parameter branches, exhausting the family when the finite number is used. Any one gives the asserted expansion of $`A`$. Between any two branches the vector of sample differences is analytic in $`s`$ and nonzero for positive small $`s`$, so its norm is comparable to $`s^j`$ for some integer $`j\ge0`$. Now (4) gives the Hausdorff order $`t^{j/q}`$. T1 and the ordinary upper bound by Hausdorff distance give the same order uniformly over frames. This proves T3.

## 6. Scope and inputs

* Note [M1](M1-Moving.md), M1–3. The measurements of the gauges for (2) are taken in fixed coordinates off all the localized chart motions. Upper semicontinuity on a containing ball and the variable-wall limit argument are used as in M1 §6.
* Note [G1](G1-FreeRegularity.md), G2 via §2A and G3 on the original walls. Note [B1](B1-AnalyticAll.md), B1 and the proof in §3. Note [V1](V1-SelectionAll.md), V1 and §2 for kernel analytic support variation and the signed chamber list.
* For graph combinations with equal projections compare [Hoehner and Xing, New fiber and graph combinations of convex bodies, arXiv:2503.05392v3](https://arxiv.org/pdf/2503.05392v3#page=13), Definition 3.1 and Theorem 3.5. We prove the infinitesimal test directly at the old optimizer. Arbitrary competitors in (1) need not have equal projections.
* [Bierstone and Milman, Semianalytic and subanalytic sets, Publ. Math. IHÉS 67 (1988)](https://www.numdam.org/item/10.1007/BF02699126.pdf). Theorem 0.1 for uniformization of closed subanalytic sets, Corollary 2.11 on semianalytic stratifications, Definitions 3.1–2 and accompanying properties, Theorems 3.10 and 3.14 on complements and uniform fiber component bounds, and Theorem 6.4 and Remark 6.5 for (3).

A test on the edge division is an infinitesimal shear along $`e`$, which has affine quotient and preserves projection. The interior graph argument by itself cannot eliminate it. The excluded constant and linear traces at a pole projecting to the interior do so. For the multiplicity argument it matters that simultaneous maximizing parameter tuples are closed even when two bodies meet. Imposing strict distinctness before the proper uniformization step could discard the required limiting point.

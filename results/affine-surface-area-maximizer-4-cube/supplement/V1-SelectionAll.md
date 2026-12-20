# Note V1. Selecting a specified maximizing body by asymmetric cuts in every dimension at least four

## 1. Statements

Put $`m=d-1\ge3`$, and take $`K`$ a centered cube or regular simplex of inradius one. Denote by $`G`$ its orthogonal symmetry group and by $`E`$ its set of unit facet normals. Write $`A`$ for the maximum generalized affine surface area among nonempty compact convex subsets $`L\subseteq K`$, $`\mathcal M`$ for the entire family of maximizers, and $`\Delta(L)=A-\Omega(L)`$, using zero area on thin sets. Define
$$
  \Phi_m(t)=
  \begin{cases}
   t^2 &m=3,\\
   t^2/(1+\log^+(1/t)) &m=4,\\
   t^{m/2} &m>4
  \end{cases}
  \quad(t>0),\qquad \Phi_m(0)=0 .
$$
Fix a single open chamber $`\mathcal D`$ on $`\mathbb S^m`$ for $`G`$. For the cube take strictly decreasing positive coordinates, and for the simplex use strictly decreasing coordinates in its sum-zero representation in $`\mathbb R^{m+2}`$, or any group images of these choices. Thus a nonidentity element of $`G`$ maps $`\mathcal D`$ disjointly from itself. The translates cover a dense subset of the sphere.

**V1.** There is a nonempty finite $`U\subset\mathcal D`$ and $`c>0`$ such that simultaneously for every $`M\in\mathcal M`$ and $`L\subseteq K`$ as above, with support functions $`h`$,
$$
 \Delta(L)+\Phi_m\left(\max_{u\in U}(h_L(u)-h_M(u))_+\right)
                             \ge c\,\Phi_m(d_H(L,M)).                    \tag{1}
$$
The same $`U`$ detects both signs of every nonzero infinitesimal support variation from the full second-variation kernel at every $`M`$. One may take $`U`$ from any prescribed dense subset of the chamber.

**V2.** For each $`M\in\mathcal M`$ let
$$
 P_M(s)=K\cap\bigcap_{u\in U}\{x:x\cdot u\le h_M(u)+s_u\}.
$$
For $`s=0`$, every displayed constraint and every original constraint defines a facet. The affine automorphism group of $`P_M(0)`$ is trivial. Every wall between $`M`$ and $`P_M(0)`$ by inclusion has unique maximizer $`M`$, with deficit at least $`c\Phi_m(d_H(L,M))`$ for every compact convex competitor in that wall. The order is sharp even among competitors inside $`M`$.

**V3.** For $`\epsilon=\max |s_u|`$ sufficiently small, $`P_M(s)`$ is still full-dimensional with the same facet directions and trivial affine automorphism group. For its enclosed maximum $`A_s`$ and **every** maximizer $`L_s`$,
$$
                  0\le A-A_s\le C \Phi_m(\epsilon),\qquad
                  d_H(L_s,M)\le C\epsilon.                             \tag{2}
$$
If all $`s_u\le0`$ the matching $`A-A_s\ge c\Phi_m(\epsilon)`$ holds. The constants and smallness threshold may be chosen uniformly over $`M\in\mathcal M`$.

**V4.** For the local estimate at a fixed $`M`$, let $`l`$ be the dimension of the full energy kernel in Note [B1](B1-AnalyticAll.md). If $`l>0`$, $`l+1`$ additional tangencies from the prescribed dense set suffice for (1) with this $`M`$ and all $`L`$ sufficiently close to it. If $`l=0`$, none is needed. When $`3\le m\le7`$ and $`l>0`$, at least $`l+1`$ additional active halfspace constraints are necessary for the local bound $`\Delta(L)\ge c\Phi_m(d_H(L,M))`$ on competitors satisfying the cuts, among finite systems of halfspaces containing $`M`$ added to $`K`$.

**V5.** Fix $`M`$, use the local comparison gauges $`p(k)`$ of Note [B1](B1-AnalyticAll.md) centered there, and write $`h(k)`$ for their supports. Put
$$
  \Psi(k)=A-J(p(k)),\quad
  T_u b=Dh(0,u)b,\qquad
  e_s(k)=\max_{u\in U}(h(k,u)-h_M(u)-s_u)_+ .
$$
On a sufficiently small fixed closed parameter ball about zero, for all small shifts,
$$
                     A-A_s\ \asymp\ \inf_k \{\Psi(k)+\Phi_m(e_s(k))\}.    \tag{7}
$$
For $`s=t y`$, $`t\downarrow0`$ and fixed $`y\in\mathbb R^U`$, there is the following dichotomy when $`3\le m\le11`$. If $`Tb\le y`$ has a solution $`b`$, additionally required to have $`\Psi_4(b)=0`$ when $`8\le m\le11`$, then $`A-A_{ty}=o(\Phi_m(t))`$. Otherwise $`A-A_{ty}\asymp\Phi_m(t)`$. Here $`\Psi_4`$ is the homogeneous degree-four Taylor term at zero, possibly identically zero. Section 6 also gives a test for a fixed arbitrary finite list of local cuts, using a finite Taylor polynomial in all dimensions.

The offsets $`h_M(u)`$ are existential and depend on the specified body. The statements do not decide uniqueness for the original wall, for the shifted walls or globally for the minimal local list in V4. The proof extends Note [P1](P1-Selection.md) and uses the all-dimensional results of Note [Z1](Z1-Balance.md), B1 and U1.

## 2. Sign of every kernel direction

Fix $`M`$ with gauge $`p`$. Let $`p(k)`$ be the analytic comparison family of Note [B1](B1-AnalyticAll.md) with its invariant moment coordinates $`\ell`$, and write $`M(k)`$, $`h(k)`$ for its bodies and supports. Let $`v=Dp(0)b\ne0`$ range over the full kernel, and $`g=Dh(0)b`$ on $`D=\mathbb S^m\setminus E`$. With $`h=h_M`$ and $`X(u)`$ the unique support point at $`u`$,
$$
                              g(u)=-h(u)v(X(u)).                          \tag{3}
$$
Indeed differentiate the maximum of $`u\cdot z/p(k,z)`$ over the radial unit sphere. On compact free patches the maximizing directions vary smoothly to the order needed by positive curvature and the implicit function theorem. Thus $`g\ne0`$, is $`G`$-invariant and analytic on $`D`$. For analyticity, $`v`$ solves the elliptic fourth-order linearization at the analytic base gauge on compact free patches by B1 (3)–(4) and kernel membership. Its principal scalar symbol is a nonzero multiple of $`(\xi^T A_p^{-1}\xi)^2`$. Analytic interior regularity applies. The inverse Gauss map on the free part is analytic by G1a.

Use $`Hz=\nabla^2_S z+zI,\ B=Hh,\ \beta=1/(m+2),\ a_0=(\det B)^{-\beta}`$, and $`R_z=B^{-1/2}(Hz)B^{-1/2}`$. For every $`\psi\in C_c^\infty(D)`$ one has
$$
 \int_D (\det B)^{1-\beta}
      \{(1-\beta)\operatorname{tr}R_g\operatorname{tr}R_\psi
                             -\operatorname{tr}(R_g R_\psi)\}=0.          \tag{4}
$$
In fact use the support path $`h(tb)+s\psi`$ for small $`s,t`$. This is a valid convex body path because the perturbation in $`s`$ is on a compact patch with positive radii uniformly for small $`t`$, and leaves the rest of the support unchanged. In radial coordinates the derivative in $`s`$ and its mixed derivative are on a fixed compact free patch, by the regularity of the support point correspondence on a buffered patch. The gauges there depend differentiably to the required orders by B1 with Sobolev order chosen large, and by radial transversality. The mixed derivative of area at zero in gauge coordinates vanishes by $`Q(v,\cdot)=0`$ and free stationarity on the mixed acceleration. In support coordinates differentiating $`(\det Hh)^{1-\beta}`$ on this compact patch and dividing by $`1-\beta`$ gives (4).

Set $`r`$ equal to the nearest pole distance near $`E`$, $`q=m^2/(m^2-2),\ \tau=2-q,\ \sigma=m(m-2)/(m^2-2)`$. The estimates of H1, B1 and Z1 give
$$
 B\asymp r^{-\tau}I,\qquad
 |\nabla^j a_0|=O(r^{\sigma-j}),\qquad
 |\nabla^j g|=O(r^{q-j})\quad(0\le j\le2),\qquad \operatorname{tr}R_{a_0}=0 .
$$
For the bound on $`g`$, in the support chart of a pole $`n`$, the support point $`X`$ at displacement $`r`$ differs from $`n`$ by $`O(r^{q-1})`$, with the same bound after fixed annular derivatives. Its tangential component has size comparable to $`r^{q-1}`$, by the smooth rescaled radial law of H1. The degree-one $`v`$ in the corresponding radial chart is $`O_*(|x|^{m^2/2})`$ through at least order two by B1 (1). In (3) this gives the claimed power since $`(q-1)m^2/2=q`$.

Take $`\psi=\chi_\epsilon a_0`$ in (4), with cutoff zero in $`r\le\epsilon`$, one beyond $`2\epsilon`$ and derivative bounds $`O(\epsilon^{-j})`$ for $`j=1,2`$. We have $`R_g=O(1)`$ and $`R_\psi=O(r^{\sigma-q})`$. The powers in the integral are summable because $`m-m\tau(1-\beta)+\sigma-q=\sigma>0`$. Passing to the limit leaves only the last term there. Using the mixed discriminant normalized to determinant on equal entries gives
$$
 \begin{split}
 0&=m(m-1)\int_D a_0[Hg,Ha_0,B,\ldots,B]\\
  &=m(m-1)\int_D g[Ha_0,Ha_0,B,\ldots,B]\\
  &=-\int_D g\det B\, |R_{a_0}|^2 .                                     \tag{5}
 \end{split}
$$
For the exchange in the second line, first place $`\chi_\epsilon a_0`$ outside and transfer $`H`$ from $`g`$ to this compactly supported function by the polarized divergence-free identity in Z1 §3. The second line and its cutoffs are integrable by $`m+q-m\tau+2(\sigma-q)=\sigma>0`$. The trace-zero relation gives the determinant polarizations in the first and last equalities. By Z1 (10) the density in the last integral is positive almost everywhere. Consequently $`g`$ has both signs, hence both signs on any dense subset of $`\mathcal D`$ by invariance.

## 3. Local tests and their number

At a fixed $`M_0\in\mathcal M`$, use the parameter ball and supports of §2 based there. Suppose $`l>0`$. The vectors $`T(u)\in\mathbb R^l`$ representing $`b\mapsto Dh(0,u)b`$ have a finite subset from the prescribed dense set with zero in the interior of its convex hull. In fact (5) gives strictly positive evaluation for each unit $`b`$, and compactness of the unit parameter sphere yields finitely many sites and a positive uniform lower bound for their maximum. This condition is equivalent to containing a ball about zero in the convex hull, by separation.

One can perturb the finite list within the prescribed dense set, keeping the strict bound, so that every sublist of size at most $`l`$ is linearly independent. Indeed any fixed proper linear subspace has preimage under $`T`$ with empty interior in the chamber, since a nonzero annihilating functional gives a nontrivial analytic support variation on connected $`D`$. Each such preimage is relatively closed. Choose the perturbed sites successively avoiding the finitely many spans of earlier sublists of size less than $`l`$. By Carathéodory's theorem a sublist of at most $`l+1`$ vectors has zero in its convex hull. Independence implies it has exactly $`l+1`$ vectors, its positive relation uses them all and they span. Thus this sublist has zero in the interior of its convex hull.

Write $`F_0`$ for the corresponding $`l+1`$ sites. On a sufficiently small convex parameter ball,
$$
                 \max_{u\in F_0}(h(k,u)-h(k',u))\ge c_0 |k-k'|.          \tag{6}
$$
Choose the site for $`k-k'`$ at zero, use continuity of the finitely many derivatives and integrate on the segment. If $`l=0`$ the parameter difference is always zero and the local positive-part penalty can be omitted.

For $`M\in\mathcal M`$ and $`L\subseteq K`$ both sufficiently close to $`M_0`$, Note [U1](U1-StabilityAll.md) (2) in this fixed chart gives
$$
  M=M_0(k'),\qquad \Phi_m(d_H(L,M_0(k)))\le C_0\Delta(L),\qquad
                \|p_L-p(k)\|_2^2\le C_0\Delta(L),
$$
with $`k',k`$ the respective moment coordinates. Here $`M_0(k)`$ means the comparison body based at $`M_0`$. The first equality uses maximality of $`M`$, and both bounds use feasibility of the comparison bodies. By (6), the Hausdorff formula for supports and Lipschitz dependence on parameters,
$$
 d_H(L,M)\le C_1\left\{d_H(L,M_0(k))+
                         \max_{u\in F_0}(h_L(u)-h_M(u))_+\right\}.
$$
This holds with the maximum omitted if $`l=0`$. Since $`\Phi_m`$ is increasing and comparable under fixed rescalings near zero, this proves (1) locally, including the sufficiency in V4.

These sites also detect the signs of the kernel at every maximizing member $`M=M_0(k')`$ in this smaller neighborhood. To see the point for $`m\ge4`$, use the $`L^2`$ term of U1 to control first derivatives. Take the comparison path centered at $`M`$ with arbitrary nonzero kernel derivative $`v`$. Its loss is $`o(t^2)`$ in its path parameter $`t`$, since the comparison family's area is analytic with vanishing gradient and Hessian there by B1 (5) and the implicit construction. Indeed the derivative of the multiplier $`\Lambda=\nabla J`$ in parameter coordinates vanishes at the base. The $`L^2`$ estimate in the $`M_0`$ chart implies
$$
                          v=Dp(k')\,\ell(v)
$$
first in $`L^2`$ and then by continuity, where $`\ell`$ is the list based at $`M_0`$. Hence $`\ell(v)\ne0`$ and the support derivative is measured by $`Dh(k')\ell(v)`$ at the sites by (3). The derivative bound behind (6) applies to both signs there. In a zero-dimensional chart this argument forces zero kernel at every maximizing member in the neighborhood.

For necessity in V4 take any finite list of additional halfspaces containing $`M`$. Ignore those strictly slack at $`M`$ and those duplicating original constraints. All remaining active normals are free. If their derivative evaluations on the parameter space fail to have zero in the interior of their convex hull, there is a nonzero $`b`$ for which all these derivatives are nonpositive. This includes the empty list when $`l>0`$. For any list of at most $`l`$ such a direction exists by dimension and separation. On $`p(tb)`$ with $`t>0`$, the loss is $`O(t^4)`$. Indeed the analytic loss is nonnegative with zero constant, linear and quadratic terms, so its cubic term vanishes by considering both signs. The violations of the active free inequalities are at most $`O(t^2)`$ by the smooth finite-site support expansion.

These violations can be repaired by adding $`C_2 t^2 b_0`$ to $`p(tb)`$, where $`b_0`$ is a nonnegative smooth gauge variation of compact free support equal to one on neighborhoods of the radial directions of all these supporting points for $`M`$. Such directions are off the poles by uniqueness of the normal at each pole. In each formula $`\max_z u\cdot z/p(tb,z)`$ the complement of the chosen neighborhoods has a fixed positive gap at $`t=0`$, hence for small $`t`$. Inside, positive near-maximal quotients decrease by at least $`c C_2 t^2`$ for fixed sufficiently large $`C_2`$ by the uniform upper and lower bounds on the gauges and support values. Thus all cuts hold eventually. If there are no active free cuts use the zero correction. Convexity holds by the uniform positive gauge Hessian on the compact support of the correction, and feasibility in the original wall is preserved by nonnegativity. The linear area term of the correction is $`O(t^4)`$ by B1 (2) and $`\Lambda(tb)=O(t^2)`$, and the quadratic error on its compact free support is $`O(t^4)`$. The resulting bodies still have distance comparable to $`t`$ from $`M`$, by their nonzero gauge derivative and gauge equivalence. When $`3\le m\le7`$, $`t^4=o(\Phi_m(t))`$, disproving the required lower bound for this list. Thus at least $`l+1`$ additional tangencies are necessary in those dimensions.

## 4. Global tests and the selecting walls

Take finitely many local neighborhoods covering the compact family $`\mathcal M`$ and use the union of their sites. The bound (1) applies on a neighborhood of the diagonal $`L=M`$ in the product of $`\mathcal M`$ with the compact competitor class. Add finitely many sites giving the signed test Note [Z1](Z1-Balance.md) (2) for distinct maximizing pairs. They can come from our prescribed dense set by applying Z1 to its translates under $`G`$ and transporting the sites back by invariance. Add one arbitrary prescribed site if necessary so $`U`$ is nonempty. On the compact complement of the diagonal neighborhood, the left hand side in (1) is lower semicontinuous by upper semicontinuity of affine area. A zero there would require a distinct maximizing $`L`$ with $`h_L\le h_M`$ on $`U`$, impossible by Z1. The positive minimum there, when nonempty, and boundedness of distances prove V1.

Each unit normal in $`E\cup U`$ supports $`M`$ at a point satisfying every other defining inequality strictly, by the unique outer normal there. This yields a relative neighborhood in the corresponding plane inside $`P_M(0)`$, proving the facet claim. The uniqueness and lower bound in V2 follow immediately from (1) since the excess is zero.

Any affine automorphism of $`P_M(0)`$ preserves $`M`$ by affine covariance and uniqueness. On $`M`$ the points where the second form degenerates are exactly the original contacts $`E`$. Indeed the free part has positive curvature by G1a. The graph at each contact is $`C^2`$ with zero Hessian there by the differentiated annular estimates of H1 and $`m^2/2>2`$. An invertible affine map preserves this degeneracy property, since the second form changes by congruence and a nonzero scalar factor. Thus the automorphism permutes $`E`$. The average of $`E`$ is zero and $`\sum_{n\in E} n\otimes n`$ is a positive multiple of $`I`$ for both the cube and simplex. So the map is linear orthogonal and belongs to $`G`$, since the original wall is given by the unit inequalities in $`E`$. It must also permute $`U`$. Every element of $`U`$ lies in the same open chamber, so only the identity is possible.

This asymmetry and the presence of all facets persist uniformly for small $`\epsilon`$. All original strict margins at the specified support points against the other inequalities have a common positive lower bound by continuity, compactness of $`\mathcal M`$ and finiteness of the list. Move each such point by $`s_u u`$ for a shifted plane, leaving original points fixed, to retain a relative neighborhood on its plane. A common inner ball about zero remains. If nontrivial automorphisms existed for shifts tending to zero, take a subsequence with $`M`$ converging to a maximizing body. The polytopes converge to the corresponding unshifted one by convergence of the offsets and the common inner ball, for example by sandwiching with small dilations. Uniform inner and outer ball bounds give uniform bounds for the affine coefficients of the maps and their inverses by comparing images of differences of points in the inner ball. Take a convergent subsequence to an invertible automorphism of the limiting polytope, hence the identity. The induced permutation of the fixed finite set of distinct unit facet normals must therefore be the identity eventually, by continuity of the normalized inverse transpose action. Preserving each original oriented halfspace fixes their intersection $`K`$, and the only affine automorphism of a cube or simplex fixing all its facets individually is the identity since it fixes their vertices. This is a contradiction.

## 5. Perturbing the offsets

The supports $`h_M`$ converge smoothly with $`M`$ on compact free patches as in Note [Z1](Z1-Balance.md) §2. Hence we have uniform positive bounds for their curvature matrices $`Hh_M`$ on disjoint small closed free patches about $`U`$, and common inner and outer bounds. On each patch choose a nonnegative smooth support bump $`b_{u,\epsilon}`$ of height $`\epsilon`$ at $`u`$, supported in its interior, with sufficiently small uniform $`C^2`$ norm and squared $`H^2`$ norm $`O(\Phi_m(\epsilon))`$. These are the same scalar bumps as in Note [U1](U1-StabilityAll.md) §7 using the Note [SC1](SC1-Stationary.md) §6 construction. In dimension $`m=3`$ they are fixed bumps times $`\epsilon`$, in $`m>4`$ use scale $`C_3\sqrt\epsilon`$ for sufficiently large fixed $`C_3`$, and in $`m=4`$ use the logarithmic cutoff there in a fixed coordinate ball. No pairing by symmetry is required here.

Then $`h_M-\sum b_{u,\epsilon}`$ is the support of a body $`L\subseteq M`$. In fact its degree-one extension remains locally convex away from zero by the positive curvature matrix on the affected patches and equality to the old support elsewhere. Positivity on opposite rays and homogeneity give convexity also on lines through zero. The resulting body satisfies all the shifted constraints. Its distance from $`M`$ is $`\epsilon`$. On the affected patches use the smooth area density $`(\det Hh)^{1-\beta}`$. The first variation vanishes by free stationarity and Taylor expansion gives
$$
                         0\le \Delta(L)\le C_4\Phi_m(\epsilon).
$$
Outside those patches the supports and their boundary data agree, including at the unchanged poles. This proves sharpness in V2 and the upper bound for the deficit in V3. Existence of maximizers in the shifted walls follows by compact upper semicontinuity. In (1) their positive excess is at most $`\epsilon`$, so the lower bound in (1) gives $`d_H(L_s,M)\le C_5\epsilon`$. Here $`\Phi_m(t)/t`$ is increasing, which suffices to invert a fixed multiplicative comparison. If all shifts are inward, the penalty is zero and a site attaining the largest inward shift forces $`d_H(L_s,M)\ge\epsilon`$. This proves the matching bound.

## 6. The reduced cost and a finite Taylor test

Fix $`M`$ and the analytic comparison family centered there. First consider any finite list of distinct free normals, using $`e_s(k)`$ as in V5 with this list and with value zero for an empty list. For nearby $`L`$ obeying the shifted cuts, pass to $`k`$ by its moments. By Note [U1](U1-StabilityAll.md) (2), for some $`c_6>0`$,
$$
 \Delta(L)\ge \Psi(k)+c_6\Phi_m(d_H(L,M(k)))
                         \ge\Psi(k)+c_6\Phi_m(e_s(k)).                   \tag{8}
$$
We prove the converse in order for each small prescribed $`k`$, allowing the moments to change in the recovery. There is a feasible body $`L`$ obeying these cuts, with
$$
 d_H(L,M(k))\le e_s(k),\qquad \Delta(L)\le C_6\{\Psi(k)+\Phi_m(e_s(k))\}.  \tag{9}
$$
If the excess is zero take $`M(k)`$. Otherwise apply the support bump construction of §5 to $`h(k)`$ on disjoint free patches about the sites, with common height $`e=e_s(k)`$, and let $`B_e`$ be the sum of the bumps. The patches have common positive curvature bounds for small $`k`$ by B1 and the free coordinate transformations. Convexity, containment in $`M(k)`$, the shifted inequalities and the distance bound follow as in §5. Choose the fixed parameter ball and shift range small enough that every such $`e`$ is in the regime of this construction.

The linear area term at $`h(k)`$ now requires an estimate. Let $`v`$ be the gauge derivative of the support variation $`-B_e`$. It vanishes near the poles. By the same formula as (3),
$$
                    v(X_k(u))=B_e(u)/h(k,u)
$$
at the support point $`X_k(u)`$ of $`M(k)`$. On the affected patches the change from normal to radial coordinates and its inverse have uniformly bounded derivatives. In particular $`|\ell(v)|\le C\|B_e\|_2`$ by homogeneity. By B1 (2) the linear area term is $`\Lambda(k)\cdot\ell(v)`$, where $`\Lambda=-\nabla\Psi`$. The nonnegative smooth function $`\Psi`$ satisfies $`|\nabla\Psi(k)|\le C\sqrt{\Psi(k)}`$ on a smaller ball. Indeed Taylor's upper bound at $`k`$ with step $`-c\nabla\Psi(k)`$ and fixed sufficiently small $`c>0`$ gives this by nonnegativity, since the gradient vanishes at zero and the Hessian is bounded. The linear term is therefore bounded in absolute value by $`C(\Psi(k)+\|B_e\|_2^2)`$. The quadratic remainder in support coordinates is at most $`C\|B_e\|_{H^2}^2\le C'\Phi_m(e)`$. This proves (9). For the global list $`U`$, V3 ensures the maximizing $`L_s`$ is in the chosen neighborhood and its moments are in the ball for all small shifts. Equations (8)–(9) give (7).

The analytic function $`\Psi`$ is nonnegative with no terms below degree four by §3. For the directional assertion in V5, if $`b`$ as required exists take $`k=tb`$. Then $`e_{ty}(k)=O(t^2)`$. Also $`\Psi(tb)=O(t^4)`$, improved to $`O(t^6)`$ when $`\Psi_4(b)=0`$, since the degree-five coefficient on that line must then vanish by nonnegativity. These bounds in (9) give the asserted little-oh estimate in the stated dimensions. Conversely, if the cost ratio tends to zero on any sequence, use maximizing bodies and their moment parameters $`k_t=O(t)`$ by V3 and gauge comparability. Along a subsequence $`k_t/t\to b`$. Equation (8) gives $`e_{ty}(k_t)=o(t)`$ by the fixed-rescaling property of $`\Phi_m`$, hence $`Tb\le y`$. For $`8\le m\le11`$, $`\Psi(k_t)=o(\Phi_m(t))`$ implies $`\Psi_4(b)=0`$ by division by $`t^4`$. This proves the claimed dichotomy using the upper bound of V3.

For an arbitrary fixed finite list of local cuts containing $`M`$, remove inactive inequalities and duplicates of the original facets, as in §3. Define $`\mathcal T`$ to be all unit limits of $`k_i/|k_i|`$ for $`0\ne k_i\to0`$ with $`\Psi(k_i)=o(\Phi_m(|k_i|))`$. It is empty in a zero-dimensional parameter space. The local bound on bodies satisfying the cuts in V4 holds **if and only if** for every $`b\in\mathcal T`$ at least one active free normal has $`T_u b>0`$.

Indeed if this condition fails, choose the sequence for that direction. Then $`e_0(k_i)=o(|k_i|)`$. The bodies from (9) have deficit $`o(\Phi_m(|k_i|))`$ and distance comparable to $`|k_i|`$ from $`M`$ since the parameters are recovered by bounded moments and the comparison map is Lipschitz. They satisfy the initially inactive cuts eventually as well. Conversely a sequence violating the local bound at distances $`t_i\downarrow0`$ has $`d_H(L_i,M(k_i))=o(t_i)`$ by (8), hence $`|k_i|\asymp t_i`$. Its deficit bounds both $`\Psi(k_i)`$ and $`c_6\Phi_m(e_0(k_i))`$. A subsequential direction in $`\mathcal T`$ therefore has all active $`T_u b\le0`$, as claimed. For $`m\le7`$ every unit direction belongs to $`\mathcal T`$. For $`8\le m\le11`$ it is exactly the unit zero set of $`\Psi_4`$ by the preceding Taylor argument. For $`m\ge12`$ the definition is unchanged on replacing $`\Psi`$ by its Taylor polynomial through degree $`\lfloor m/2\rfloor`$, by the uniform higher-order remainder. These are local criteria, without a computation of the coefficients or of the kernel dimension.

## 7. Inputs and checks

* Note [G1](G1-FreeRegularity.md), G2 by §2A using Note [Lat-R2](Lat-R2-Gauges.md) R7, and G3 for free stationarity.
* Note [H1](H1-ContactAll.md), H1, smooth normalized annuli with the common radial leading term.
* Note [Z1](Z1-Balance.md), Z1–2 and §§2–3, for the pair sign test, diagonal weight and cofactor calculus. The $`L^1`$ continuity there is for the weight multiplied by $`r^q`$.
* Note [B1](B1-AnalyticAll.md), B1–3, the full kernel, analytic comparison family and its pressure.
* Note [U1](U1-StabilityAll.md), U1–3, compactness and upper semicontinuity as in §6, and the bump construction in §7 using Note [SC1](SC1-Stationary.md) §6. The $`L^2`$ part of U2 is important for transferring kernel directions also when $`m\ge4`$.
* Note [P1](P1-Selection.md), four-dimensional cube antecedent. The linearized analytic regularity in §2 uses [Morrey §6.7 Theorem 6.7.6](https://www.math.sci.hokudai.ac.jp/~jimbo/morrey.pdf#page=141), scan.

When $`l=0`$, the local bound has no need of a cut, whereas the global construction deliberately uses a nonempty list for asymmetry. When $`m=8`$ the exponent $`m/2`$ coincides with four. A fourth-order loss therefore need not contradict the local target, which accounts for the upper cutoff on the unconditional counting necessity in V4. The estimates in (7) are up to fixed factors, without an exact leading coefficient.

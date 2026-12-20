# Note Lat-G1. Generic convergence of the unrestricted lattice hull law

## 1. Statements

Fix $`d\ge3`$, $`m=d-1`$, $`\theta=1/(d+1)`$, $`b=m/(d+1)`$, $`\tau=db`$. Let $`\mathscr K`$ be the space of compact convex bodies with interior in $`\mathbb R^d`$, metrized by Hausdorff distance. For a nonempty compact convex set $`L`$ let $`\Omega(L)`$ be its generalized affine surface area $`\int\kappa^\theta\,d\mathcal H^m`$ on the boundary, zero for thin sets. Define $`A(K)=\max_{L\subseteq K}\Omega(L)`$, $`\mathcal M(K)=\{L\subseteq K:\Omega(L)=A(K)\}`$. Denote the sole member by $`M(K)`$ when unique.

**G1.** The set of $`K`$ with a unique maximizer is a dense $`G_\delta`$ in $`\mathscr K`$. The same holds relative to the subspace of walls invariant under any prescribed collection of orthogonal reflections through linear hyperplanes. At each uniqueness wall, every choice of maximizers of converging walls tends to its maximizer, with no symmetry requirement on the approaching walls.

**G2.** Thus [Bárány–Bureaux–Lund, §6 Question 1](https://arxiv.org/pdf/1610.06400v2#page=17) has an affirmative answer on those residual sets. Specifically $`P_n`$, uniform over all geometrically distinct nonempty polytopes with vertices in $`K\cap n^{-1}\mathbb Z^d`$, satisfies for every $`a>0`$
$$
 \limsup n^{-\tau}\log\Pr(d_H(P_n,M(K))\ge a)
 \ \le\ -\pi_d\Big[A(K)-\sup_{\substack{L\subseteq K\\d_H(L,M(K))\ge a}}\Omega(L)\Big]<0 .
                                                                            \tag{17}
$$
All ranks and placements count. This bound holds also with **arbitrary** $`K_n\to K`$ replacing the sampling wall and with grids $`x_n+s_n^{-1}T_n\mathbb Z^d`$, where $`s_n\to\infty`$, $`T_n`$ are unimodular real matrices in any fixed compact set and $`x_n`$ arbitrary. In this case replace $`n^{-\tau}`$ by $`s_n^{-\tau}`$, still measuring distances to $`M(K)`$. The positive constant $`\pi_d`$ is from Note [Lat-T1](Lat-T1-Transfer.md).

**G3.** For every wall $`K`$, even with ties, a maximizer is determined within $`\mathcal M(K)`$ by its support $`h_M`$ wherever it is sufficiently close to the wall support $`h_K`$, in the precise sense of (22) below. Given any $`o\in{\rm int}\,K`$ and $`0<s<1`$, some $`M\in\mathcal M(K)`$ is the **unique** maximizer in
$$
                      K'=\operatorname{conv}(M\cup [o+s(K-o)]) .            \tag{18}
$$
In particular $`A(K')=A(K)`$. If $`K`$ is smooth with positive curvature, this construction preserves all specified reflections fixing $`o`$ and preserving $`K`$.

These statements concern residual sets in the stated Hausdorff spaces. There is no measure assertion, no assertion about generic polytopes of prescribed combinatorial type, and no implication of ordinary convergence for every tied wall.

## 2. Normals at corners and a section argument at endpoints

We prove the following auxiliary assertion, including the endpoint convention. If a finite convex function $`u`$ on an open ball of $`\mathbb R^m`$ satisfies $`{\rm MA}[u]\ge c\,dy`$ for $`c>0`$, the union of **all nondegenerate affine intervals of $`u`$, including their endpoints inside the ball**, has zero $`\mathcal H^{m-1}`$ measure. Here $`{\rm MA}[u](E)=|\partial u(E)|`$ is the Aleksandrov measure.

By [Mooney, *Partial regularity for singular solutions to the Monge–Ampère equation*, Theorem 1.1](https://arxiv.org/pdf/1304.2706v3#page=1), after rescaling, this holds for the set where every supporting affine function has another contact. His definition of strict convexity at a point only requires the existence of one affine support with singleton contact. We must also treat a point $`x`$ where one slope $`p`$ supports at both $`x`$ and $`z\ne x`$ and another slope $`p'`$ supports at $`x`$ alone. Any affine interval gives such a common slope at its endpoints by supporting at an interior point. We use [Mooney, Lemma 2.2](https://arxiv.org/pdf/1304.2706v3#page=4), which gives
$$
          |\{y:u(y)-u(x)-p\cdot(y-x)<h\}|\le C_{c,m}h^{m/2}
                                                                            \tag{20}
$$
in the ball, even for sections reaching its boundary.

Work on countably many compact product cylinders with interior covering the domain, writing $`x=(y,t)`$. The last coordinate can be chosen among the coordinate axes. At the points in question the slopes differ, so use countably many choices of axis and rationals $`a<b`$ strictly between the minimum and maximum vertical slope there. For a cylinder with vertical interval $`I`$ put
$$
         f_a(y)=\min_{\tau\in I}\{u(y,\tau)-a\tau\},\qquad
         g(y)=\frac{f_a(y)-f_b(y)}{b-a}.
$$
Define $`f_b`$ in the same way. These two partial minima are convex in the base variable by joint convexity. At each point under consideration $`t=g(y)`$ and $`u(y,g(y))=f_a(y)+a g(y)`$, because both minima are taken at $`t`$. Work with the Borel set $`Y`$ of base points where $`(y,g(y))`$ is interior to the cylinder and this equality holds. The graph is locally Lipschitz. We can therefore discard the graph over the Lebesgue null subset of $`Y`$ where $`y`$ fails to be a density point or either convex partial minimum lacks a second-order expansion.

At a remaining $`y`$, let $`T`$ be the tangent vector space to this graph. For every supporting slope $`v`$ at $`x=(y,g(y))`$, the nonnegative gap
$$
 f_a(y')+a g(y')-u(x)-v\cdot((y',g(y'))-x),\qquad y'\in Y ,
$$
vanishes at $`y`$ and has an expansion there. Its linear term is zero by density of $`Y`$, since a nonzero linear term would be negative in a fixed cone. Consequently $`(p-p')\perp T`$ and the gap for $`p`$ on $`Y\cap B_\rho(y)`$ is at most $`C\rho^2`$. But $`(p-p')\cdot(z-x)>0`$ by the strict inequality for $`p'`$. Hence $`z-x`$ is transverse to $`T`$.

Choose $`m-1`$ points $`y_i\in Y`$ with $`(y_i-y)/\rho`$ approaching the respective standard basis vectors in $`\mathbb R^{m-1}`$ as $`\rho\downarrow0`$, possible by density. The simplex with vertices $`x,(y_i,g(y_i)),z`$ has volume at least $`c_x\rho^{m-1}`$ for small $`\rho`$ by transversality. It lies in the section of slope $`p`$ at height $`C'\rho^2`$ by convexity, using the gap bound with $`2\rho`$. This contradicts (20) for small $`\rho`$. This proves the assertion. The hypothesis on the determinant matters, as $`u(y,t)=|y|^2+|t|`$ has affine segments emanating from the whole central slice.

Now let $`M\in\mathcal M(K)`$ with an interior origin. Write $`\Sigma_M`$ for the set of normals at points of $`\partial M`$ having at least two unit outer normals. We claim
$$
                             \mathcal H^{m-1}(\Sigma_M)=0 .                \tag{21}
$$
First, by Note [Lat-R2](Lat-R2-Gauges.md) (R6) the spherical area of the union of all normals at points of any compact $`E\subseteq\partial M`$ is at most $`C_M\mathcal H^m(E)`$. To check this, cover the surface with finitely many compact radial chart patches $`X=(y,1)/\phi(y)`$, $`\phi(y)=P_M(y,1)`$, allowing rotations. The parameter maps in both directions are Lipschitz on the patches. The supporting forms of $`M`$ with value one at $`X`$ are
$$
                         (p,\phi(y)-p\cdot y),\qquad p\in\partial\phi(y).
$$
On each patch the last component is Lipschitz as a function of $`p`$ alone, by applying the two subgradient inequalities at any two such parameters and using their boundedness. Normalizing the form to unit length is Lipschitz here since the form has norm bounded below. Thus the spherical area in question on the patch is at most a constant times the subgradient-image volume of the parameters of $`E`$. Apply R6.

In turn consider the convex support chart $`u(y)=h_M(y,1)`$ with the support extended homogeneously. For each compact $`B`$ in a bounded parameter ball, the union $`E`$ of exposed faces for $`(y,1)`$, $`y\in B`$, is compact. Its horizontal projection equals $`\partial u(B)`$, by the supporting inequality for the support function. Its vertical coordinate is Lipschitz as a function of the horizontal coordinate by the two support inequalities and the uniform bound on $`|y|`$. Thus
$$
          c|B|\le \mathcal H^m(\text{normals at }E)
                     \le C\mathcal H^m(E)\le C'|\partial u(B)| ,
$$
where the first inequality uses the smooth chart $`y\mapsto(y,1)/|(y,1)|`$ with bounded inverse derivative there. Regularity of the measures gives a positive lower bound for $`{\rm MA}[u]`$ on each bounded ball. At a normal of a point with another normal, a nontrivial initial interval toward that other normal lies in the same open hemisphere after normalization. In chart coordinates the common contact gives an affine interval of $`u`$ with the first parameter as endpoint. The auxiliary assertion, rotations and a countable cover prove (21).

If $`n\notin\Sigma_M`$ and $`h_M(n)<h_K(n)`$, every point of the face of $`M`$ in this direction has only the normal $`n`$. None belongs to $`\partial K`$, since any supporting normal of $`K`$ there must also support $`M`$. Thus at any such point the union of all its incident exposed faces is just this free face. Note [Lat-R2](Lat-R2-Gauges.md) (R7) gives positive analytic curvature near the point. In particular that face is a singleton. By the analytic inverse function theorem for the Gauss map, and closedness of the contact graph, the support function is analytic on a neighborhood of $`n`$.

The complement on the unit sphere of any set of zero $`\mathcal H^{m-1}`$ measure is dense and path connected. For example in a stereographic chart containing two given points, radial projection of the exceptional set from each point has $`(m-1)`$-area zero by a countable cover away from the point. Thus almost every intermediate point gives two straight segments avoiding the set. Here $`m\ge2`$.

In particular for a polytope wall the support of each optimizer is analytic with positive support Hessian on an open set whose complement has zero $`\mathcal H^{m-1}`$ measure. Indeed a wall contact with a unique normal of $`M`$ must lie in the relative interior of a facet, giving only finitely many additional normals to discard. Distinct optimizers then have unequal supports at almost every direction. On the connected dense complement of the two exceptional sets and the finite facet normals, the two functions have analytic neighborhoods, so equality on an open patch would force equality everywhere by continuation. If the equality set had positive spherical area, a common connected analytic neighborhood would have a positive-measure zero set of the difference, which gives the same conclusion by the zero-set theorem for real analytic functions.

We record two regularity consequences. For every wall the a.e. determinant of $`\nabla_S^2 h_M+h_M I`$ is bounded below by a positive constant depending on $`M`$, on the whole sphere up to a null set. Indeed in the support chart the a.e. Hessian determinant is the density of $`{\rm MA}[u]`$. At a second-order point it is also the spherical determinant times $`(1+|y|^2)^{-(m+2)/2}`$ by homogeneity. The Euclidean homogeneous Hessian restricts to the spherical matrix divided by $`|(y,1)|`$ on the normal's orthogonal complement, and projection to that complement from the chart plane has determinant magnitude $`1/|(y,1)|`$. Use finitely many buffered charts. For a polytope wall we have in addition $`h_M\in W^{2,1}(\mathbb S^m)`$. In each such chart the positive trace measure $`\Delta u`$ gives any small radius-$`\rho`$ ball on the patch mass at most $`C\rho^{m-1}`$, by a smooth cutoff and the gradient bound. Thus it gives zero mass to the exceptional set in (21) and the finite facet normals. Elsewhere $`u`$ is analytic locally. The full positive semidefinite matrix measure is controlled by its trace, proving the assertion after the smooth change to spherical coordinates.

## 3. Selecting by a collar of support values

If two maximizers $`M,N`$ have identical support functions on a nonempty open neighborhood of all normals where either support meets $`h_K`$, they coincide. Indeed let $`U`$ consist of all normals about which their supports agree locally. At any boundary point of $`U`$ outside $`\Sigma_M\cup\Sigma_N`$ both supports are strictly below $`h_K`$, hence real analytic in a common connected neighborhood by §2. Equality on a nonempty open part gives equality on that neighborhood. Thus $`U`$ intersects the dense connected complement of $`\Sigma_M\cup\Sigma_N`$ in a relatively open and relatively closed set. This intersection is nonempty, hence dense on the sphere, giving equality everywhere by continuity. Every maximizer does have a contact normal, since otherwise a small dilation about an interior point remains feasible and strictly increases the positive area.

Translate $`o`$ to zero. In particular for every $`0<s<1`$ the continuous map
$$
        \Phi_s:\mathcal M(K)\longrightarrow\mathscr K,\qquad
                   M\longmapsto\operatorname{conv}(M\cup sK)                 \tag{22}
$$
is injective. Equality of its support functions gives equality of the two original supports on the open set where their common truncated support strictly exceeds $`s h_K`$. This set contains all contact normals of either optimizer since $`h_K>0`$.

The maximizing family is compact by Note [Lat-T1](Lat-T1-Transfer.md). Choose $`M`$ minimizing over that family the continuous quantity
$$
              J_s(L)=\int_{\mathbb S^{d-1}}(h_L-s h_K)_+\,d\sigma ,
$$
where $`\sigma`$ is spherical area. Any maximizer $`N`$ in (18) is one in $`K`$, by the two inclusions $`M\subseteq K'\subseteq K`$. It satisfies $`h_N\le\max(h_M,s h_K)`$, hence $`J_s(N)\le J_s(M)`$. Equality of integrals forces equality of the continuous positive parts everywhere, since their difference has fixed sign. It follows that $`h_N=h_M`$ on
$$
                         V=\{e:h_M(e)>s h_K(e)\}.
$$
As $`h_K>0`$, this open set contains every contact normal of $`M`$ or $`N`$. The preceding argument gives $`N=M`$. We have proved (18) without making a uniqueness assumption on $`K`$. Observe that the selected $`M`$ can depend on $`s`$.

## 4. Reflections

For the relative result it suffices to prove that every maximizer inherits the indicated reflections when the **initial** wall is smooth with positive curvature. The following is a direct proof in this case of the reflection principle of Note [Projection](Projection.md). Fix reflection across $`e^\perp`$. We work with an invariant smooth positively curved $`K`$ and an arbitrary maximizer $`M`$. By Note [Lat-R2](Lat-R2-Gauges.md) (R8), $`M`$ is strictly convex, $`C^1`$, analytic with positive curvature on the free part, and has two-sided quadratic separation at wall contacts. The last hypothesis there holds with $`p=2`$ by the positive second form of $`K`$.

Over the interior of its orthogonal projection $`D`$ onto $`e^\perp`$ write the fibers as $`[u(y),-v(y)]`$, where $`u,v`$ are convex. Both functions are locally $`C^1`$ since the normal has nonzero vertical component there. Each has positive definite a.e. Hessian and locally absolutely continuous distributional Hessian. Here are details for $`u`$. On the free part the assertion follows from smooth positive curvature. At any contact $`y_0`$ the quadratic bounds in R8 imply
$$
 c|y-y_0|^2\le u(y)-u(y_0)-\nabla u(y_0)\cdot(y-y_0)\le C|y-y_0|^2          \tag{19}
$$
locally, with point-dependent constants. In the normal gauge chart the value excess is comparable to distance from the supporting plane, and the change to this ordinary graph is locally bi-Lipschitz by transversality. This proves (19), giving positivity at contact points of second-order expansion. Testing $`\Delta u`$ against a smooth nonnegative cutoff equal to one on $`B_\rho(y_0)`$, supported on $`B_{2\rho}(y_0)`$, with second derivatives $`O(\rho^{-2})`$, after subtracting the tangent plane, gives $`\Delta u(B_\rho(y_0))\le C'\rho^m`$. Thus $`\Delta u`$ charges no null subset of the contacts. For instance group the centers by uniform bounds and radii, take a small open cover of a null set in each group and select disjoint balls inside it whose fivefold dilates cover the set, retaining the bound on those dilates. The matrix measure is positive semidefinite and controlled by its trace. This proves the claimed absolute continuity. The same applies to $`v`$.

The part over $`\partial D`$ contributes zero area. Its points have horizontal normal. On the free part use the smooth locally invertible Gauss map and the null horizontal equator. At contacts the unique normal also supports $`K`$, so use instead the smooth inverse Gauss map of $`K`$. The body formed by averaging corresponding endpoints of $`M`$ and its reflection, with closure over the interior, is feasible by convexity of $`K`$. It has symmetric fibers with lower graph $`(u+v)/2`$. The two graph contributions of $`M`$ are the integrals of $`(\det D^2u)^\theta,(\det D^2v)^\theta`$ at a.e. expansion points. Strict concavity of $`(\det B)^\theta`$ on positive definite matrices, from determinant-root concavity with proportionality in equality and $`m\theta<1`$, forces $`D^2u=D^2v`$ a.e. Otherwise the averaged body improves the sum, even ignoring any edge contribution. Thus the averaged body $`M_*`$ also maximizes, and $`\ell=(u-v)/2`$ is affine on $`{\rm int}\,D`$ by absolute continuity of the distributional Hessians. Extend $`\ell`$ affinely over the projection plane. On $`M_*`$ the two shears $`y+ze\mapsto y+(z\pm\ell(y))e`$ both take values in $`K`$, by the fibers and closure. Strict convexity of $`K`$ therefore forces $`\ell(y)=0`$ at every contact of $`M_*`$.

The contacts of any maximizing body $`Q`$ in $`K`$ span the whole affine space. If they lay in $`\{a\cdot X=b_0\}`$ with $`|a|=1`$, expand by $`S_t X=X+t(a\cdot X-b_0)a`$ for $`t>0`$. The excess $`\sup_{|n|=1,X\in Q}(n\cdot S_tX-h_K(n))_+`$ is $`o(t)`$. Indeed every limit of pairs with positive excess is a contact pair on which the coefficient of $`t`$ vanishes. Contracting about a fixed interior point of $`K`$ by a factor $`1-o(t)`$ then fits the image inside $`K`$, by its fixed inball. The determinant gain is $`1+t+o(t)`$, which strictly increases area by affine covariance $`\Omega(TQ+x)=|\det T|^b\Omega(Q)`$, impossible. Applied to $`M_*`$ this forces $`\ell=0`$. The original maximizer is reflection invariant as claimed, and (18) preserves the reflections when $`o`$ is fixed by them.

## 5. Density and the countable intersection

Smooth positively curved walls are dense, including in the reflection subspaces. To see the equivariant approximation, convolve the support with a smooth nonnegative approximate identity on $`O(d)`$ concentrated near the identity, invariant under conjugation, then add a small constant on the sphere. The average of rotated supports is a support, and conjugation invariance preserves all prescribed orthogonal symmetries. The added ball makes the spherical Hessian plus the value times the identity positive definite, giving a smooth positively curved body. Such approximate identities can be formed from normalized smooth cutoffs in the squared matrix distance to the identity. Uniform convergence of supports is Hausdorff convergence.

For each of those walls use (18) as $`s\uparrow1`$ with $`o`$ the centroid, which is fixed by all the symmetries. The resulting walls have unique maximizers and converge to the smooth wall since they lie between its indicated homothet and itself. This proves density.

If $`K_i\to K`$, after translating an interior point of $`K`$ to zero one has $`(1-\eta_i)K\subseteq K_i\subseteq(1+\eta_i)K`$ for $`\eta_i\to0`$, by the positive lower bound on $`h_K`$. Monotonicity of $`A`$ and homogeneity of degree $`\tau`$ give its continuity. Every subsequential Hausdorff limit of $`M_i\in\mathcal M(K_i)`$ belongs to $`\mathcal M(K)`$ by upper semicontinuity of $`\Omega`$, with subsequential compactness from the common bounding ball. It follows both that the asserted convergence holds at uniqueness walls and that $`\{K:\operatorname{diam}\mathcal M(K)<1/j\}`$ is open for every positive integer $`j`$. Their intersection is the stated dense $`G_\delta`$. The spaces used are Baire, being open subspaces of the complete Hausdorff spaces of nonempty compact convex sets with the indicated closed symmetry conditions.

## 6. Moving walls and grids

We give details to ensure the conclusion concerns actual unweighted grids even if every mesh has a different shift or orientation. Use Note [Lat-T1](Lat-T1-Transfer.md) for the fixed standard grid. Pass in any subsequence to one with $`T_n\to T`$. By reducing $`x_n`$ modulo the sampling lattice assume $`x_n=O(1/s_n)`$. Put $`k_n=\lfloor s_n\rfloor`$ and use the exact affine map
$$
                     B_n(X)=(s_n/k_n)T_n^{-1}(X-x_n) .
$$
This bijects the grid onto $`k_n^{-1}\mathbb Z^d`$, preserving all ranks and placements under the bijection. On bounded sets $`B_n\to B=T^{-1}`$ uniformly, and $`B_n K_n\to BK`$. In particular the site sets are eventually nonempty. Fix a large closed ball containing these walls.

For an ambient closed restriction $`\mathcal F`$ on original hulls, every limiting transformed hull lies in the compact set
$$
                    \mathcal L=\{BL:L\subseteq K,\ L\in\mathcal F\}
$$
of convex sets, with nonempty sets understood throughout. If this set is empty the event is eventually empty. Otherwise all transformed event hulls are eventually in its closed $`\eta`$-neighborhood for each fixed $`\eta>0`$. Use the closed count bound of Note [Lat-T1](Lat-T1-Transfer.md) in the large ball, then let $`\eta\downarrow0`$ and use upper semicontinuity. Since $`|\det B|=1`$ and $`k_n/s_n\to1`$, the normalized log-count limsup is at most $`\pi_d\sup_{L\subseteq K,L\in\mathcal F}\Omega(L)`$.

For the whole count take any maximizer in $`BK`$, shrink it slightly toward a fixed interior point of $`BK`$, and take a small open Hausdorff neighborhood in the large ball. Its hulls lie in $`B_n K_n`$ eventually by the positive interior margin. Apply the lower bound of Note [Lat-T1](Lat-T1-Transfer.md) and let the shrink tend to zero to get normalized log liminf at least $`\pi_d A(K)`$. These estimates on each convergent matrix subsequence imply the same for the full sequence. Taking $`\mathcal F=\{L:d_H(L,M(K))\ge a\}`$ proves (17) by subtraction and the strict compact gap. No uniformity over unbounded anisotropy has been used.

## 7. Reproduction and limits

The transfer and upper semicontinuity use Note [Lat-T1](Lat-T1-Transfer.md) (T1)–(T2). The analytic input is Note [Lat-R2](Lat-R2-Gauges.md) (R6)–(R8). The section input is Mooney arXiv:1304.2706v3, Theorem 1.1 and Lemma 2.2, PDF. The endpoint argument is given separately in §2. The reflection principle in §4 is an independent smooth-wall specialization of Note [Projection](Projection.md) §§1–3. The affine scaling rule follows at second-order points from the surface Jacobian $`|\det T||T^{-t}n|`$ and curvature factor $`|\det T|^{-2}|T^{-t}n|^{-(d+1)}`$; the null exceptional set stays null. When the wall itself is the unique optimizer, (18) gives back the whole wall. More generally, replacing the positive-part integral by an arbitrary support minimum is insufficient because it need not enforce equality on an open neighborhood of every contact normal. The count transfer shrinks the reference optimizer **before** choosing the open neighborhood in the lower bound. The fixed tolerance in (17) does not give a rate at vanishing tolerances.

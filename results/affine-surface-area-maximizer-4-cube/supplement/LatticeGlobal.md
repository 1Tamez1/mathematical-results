# Note LatticeGlobal. All lattice polytopes and the enclosed affine-area law

For the full family in [Bárány–Bureaux–Lund §6, Question 1](https://arxiv.org/pdf/1610.06400#page=17) the logarithmic count and set of maximizing shapes have a common variational principle with the iid uniform root problem. The result below gives a single limit shape whenever the enclosed affine-area maximizer is unique. It does not assume or prove general uniqueness. The lattice-zonotope subclass has a different speed and a different variational principle.

## 1. Statement

Let K be any compact convex body with interior in fixed dimension $`d\ge2`$. Write $`m=d-1,\ b=(d-1)/(d+1),\ \beta=1/(d+1),\ \tau=db`$. Use
$$
  d\nu_L=\kappa_L^\beta\,dS_{\partial L},\qquad
  \Omega(L)=\nu_L(\mathbb R^d),\qquad
  A(K)=\max_{L\subseteq K}\Omega(L),
$$
with a.e. generalized curvature on convex bodies and zero mass on nonempty compact convex sets without interior. Let $`\mathcal P(K,n)`$ be the geometrically distinct polytopes with vertices in $`K\cap n^{-1}\mathbb Z^d`$, retaining different placements. Either all dimensions or only full-dimensional polytopes give the same conclusions. Vertex sets have no labels. The results are uniform if the underlying lattice is translated arbitrarily and its unimodular shape ranges over a fixed nonempty compact set. They hold for real $`n\to\infty`$.

The universal finite positive constant $`\mathfrak p_d(0)`$ is defined by [LatticeLocal (P2)](LatticeLocal.md). Then
$$
              \boxed{\quad
     \lim_{n\to\infty} n^{-\tau}\log\#\mathcal P(K,n)
                    =\mathfrak p_d(0)\,A(K).\quad}                         \tag{LP1}
$$
For $`d=3`$ the exponent is $`3/2`$. No universal constant from labelled volume is inserted into this unlabelled lattice count.

More generally, for a continuous real vertex weight g on K, give P weight $`\exp(\sum_{x\in V(P)}g(x))`$, with $`V(P)`$ its vertex set. Put
$$
                \Phi_g(L)=\int\mathfrak p_d(g(x))\,d\nu_L(x).
$$
Use the product Hausdorff topology on the nonempty compact convex subsets L of K and nonempty compact subsets Z of K. Call a pair admissible if
$$
                    \operatorname{ext}L\subseteq Z\subseteq\partial L.     \tag{LP2}
$$
The boundary here is in ambient space, so $`\partial L=L`$ for a thin set. For any closed set F and any open set G in this product, the sums $`W_n`$ restricted by $`(P,V(P))`$ satisfy
$$
 \begin{split}
 \limsup_n n^{-\tau}\log W_n(F)&\le
          \sup_{(L,Z)\in F\ {\rm admissible}}\Phi_g(L),\\
 \liminf_n n^{-\tau}\log W_n(G)&\ge
          \sup_{(L,Z)\in G\ {\rm admissible}}\Phi_g(L).
 \end{split}                                                               \tag{LP3}
$$
Use $`-\infty`$ for the log of an empty sum and for an empty supremum. Consequently normalized weighted counts have good rate $`\max_{M\subseteq K}\Phi_g(M)-\Phi_g(L)`$ on admissible pairs, infinity otherwise. For $`g=0`$ the hull concentrates exponentially at speed $`n^\tau`$ in each neighborhood of the compact affine-area maximizing family. If the unique maximizer is strictly convex, the entire vertex set converges to its boundary in the same sense. For an ellipsoid the maximizer is the entire wall by the classical affine isoperimetric inequality, giving this conclusion in all dimensions.

## 2. Inputs, and why the same functional occurs

The graph estimates are the geometric parts of Note [Boundary](Boundary.md) (B4)–(B7), (B9)–(B10), with Note [BoundaryErratum](BoundaryErratum.md). I state the necessary estimates below to make the discrete argument checkable. That correction concerns outer integrals for arbitrary witness restrictions. Here all counts at each n are finite. No continuous probability limit is an assumption. The local input for counting is entirely (P2)–(P3), including the arithmetic equidistribution step.

On a compact interior subchart of the boundary, write $`z=\varphi(u)`$ with interior above, in orthonormal coordinates. Such charts with fixed larger buffers cover the surface since an inward axis can point to the center of an inscribed ball. In the compact subchart all supporting normals have negative vertical component bounded away from zero. The [Alexandrov expansion](https://arxiv.org/pdf/2303.06265#page=1) holds at almost every u with Hessian $`H(u)\ge0`$, and
$$
        d\nu_L=(\det H(u))^\beta\,du.
$$
Use a tangent function T there. In a tile with positive-definite G use
$$
   u'=u+hG^{-1/2}v,\qquad z=T(u')+h^2w,\qquad v\in D.
$$
The projected volume is $`B=h^m/\sqrt{\det G}`$, the affine determinant is $`V=h^{d+1}/\sqrt{\det G}`$, and
$$
             V^b=B(\det G)^\beta .
$$
Under this change to tile coordinates the lattice has mesh parameter $`N=n V^{1/d}`$ and unimodular shape fixed up to the initial compact family. Thus
$$
               N^\tau/n^\tau= V^b .                                       \tag{LP4}
$$
This volume power is obtained directly from the lattice partition and its scale. There is no factorial or allocation entropy. A bounded linear change of coordinates and a fixed tile are chosen before taking n large.

Upper semicontinuity of $`\Phi_g`$, including thin sets, follows from [Compactness (K2)](Compactness.md), since $`\mathfrak p_d`$ is continuous and positive. The mass is finite. The admissibility constraints are closed. Indeed $`\operatorname{conv} Z=L`$ is equivalent to extreme-point containment for compact $`Z\subseteq L`$ by finite-dimensional convexity, and the convex hull map is Hausdorff continuous. Boundary containment passes to the limit by choosing a converging subsequence of supporting unit normals for each limiting point. Every actual pair is admissible.

## 3. Upper count near a given hull

If L is thin, put it inside arbitrarily small-volume open boxes. All nearby hulls lie in these boxes. Use (P3) with parameter $`\|g\|_\infty`$, then let the volume decrease to zero. Suppose L has interior. Split its boundary into finitely many disjoint relatively open graph pieces with the indicated chart buffers up to a null set. For instance cut by a fine generically translated ambient grid with null intersection area on its faces. Discard the exceptional points of the quadratic expansion and Lebesgue differentiation of the graph density, as well as Hessians with norm above a fixed large M, losing less than a prescribed area $`\zeta`$.

At the remaining points with $`H\ge rI,\ 0<r<1`$, use $`G=H`$. On the doubled tile the scaled graph is within an arbitrarily small $`\xi`$ of Q by the expansion. Every scaled subgradient at $`v\in\overline D`$ differs from v by at most $`l/2+2\xi/l`$ for $`0<l<1/2`$, by the supporting inequality at $`v\pm l e`$ for unit e. For any fixed $`\eta>0`$ we may therefore ensure the height and slope conditions of (P1) with strict slack, including at nonsmooth neighbors. Use the open conditions on point and normal pairs for the interior of this tile. The normal is changed by the transpose of the tile map and normalized to last component $`-1`$. Also require g within a prescribed small s of its value at the tile center on K. For a finite choice of such tiles the same small $`\eta`$ can be used in (P2) to approximate the local constant from above with controlled error, as detailed in §4 below. Each vertex of an actual hull has a unit normal strictly exposing it. Restricting to vertices assigned to a tile gives a set in (P1). The local normalized log bound is the corresponding local pressure times $`V^b`$ by (LP4).

At the other retained points take $`G=H+rI`$. The rescaled quadratic then has norm at most one, so the tile is covered by an open box in the scaled coordinates of bounded volume. Apply (P3) to its physical image with parameter $`\|g\|_\infty`$. The normalized log cost is at most
$$
                   C B\,[2r(M+1)^{m-1}]^\beta .                            \tag{LP5}
$$
At fixed r and M these tile families have bounded projected eccentricity in each chart. At the positive-definite good centers take the tiles fine enough that the absolute difference between $`B(\det H)^\beta`$ and their $`\nu_L`$-mass is at most $`s B`$. The Vitali covering theorem gives disjoint tiles up to a null set of the retained centers. Use finitely many and if necessary shrink slightly, with all estimates chosen with slack, to leave a compact residual set of surface area $`O(\zeta)`$. The sum of projected volumes B of the chosen tiles is bounded by the surface area.

To bound the residual set, let $`\mu=\Delta\varphi`$, a locally finite nonnegative measure in each larger chart. For a base cube U of side t, subtract a support at its center to get $`w\ge0`$ vanishing there. The estimate
$$
                       \sup_U w\le C_m t^{2-m}\mu(C_m U)
$$
follows by convex averaging and the divergence theorem. In detail the supremum is bounded by a constant times the spherical average at radius $`R=2\sqrt m\,t`$ by averaging on balls of radius $`R/2`$, then bounding the mean on the larger ball by its outer spherical mean. The spherical mean is even convex in radius. For smooth mollifications its value at R is at most the value at zero plus R times its derivative there at R, the latter derivative being the integral of the mollified Laplacian in the ball divided by the sphere area. Let the mollification parameter tend to zero and enlarge the ball once to control this integral. Cover the compact residual by grid cubes with total projected volume $`O(\zeta)`$ per chart, using closed subpatches before projecting. The sheared boxes above them have volumes at most $`C t^2\mu(C_m U)`$ before padding. Hölder, $`m(1-b)=2b`$, and bounded overlap of the enlarged grid cubes show that the sum of b-powers of volumes is $`O_L(\zeta^{1-b})`$. Pad the finitely many boxes to be open, with at most $`\zeta`$ additional cost, and use (P3). This step charges even a ridge with positive singular trace to a vanishing area budget.

## 4. The compact lattice issue in the upper bound

There is a potential circularity in §3. Making h smaller to approximate the graph changes the normalized lattice. The tolerance in (P2) for an arbitrary compact family need not work on the whole lattice space. This cannot be settled by saying just that the final collection is finite.

Here is the required scale selection. It suffices to prove a local upper along any sequence with initial lattice shapes $`\Lambda_n\to\Lambda`$, translating arbitrarily. A subsequence of this kind exists for a putative failure of uniformity, by compactness, including for shrinking hull neighborhoods. In a fixed chart write $`\Lambda^0`$ for the limit in chart coordinates. Reflections, if used, preserve unimodular covolume. Put $`p=\nabla\varphi(u)`$. For positive-definite G the new unimodular shape after the affine tile change in §2 is
$$
  D_G B_h S_p\Lambda^0,\qquad
  D_G=(\det G)^{-1/(2d)}\operatorname{diag}(G^{1/2},1),                    \tag{LP6}
$$
where $`B_h,S_p`$ are the diagonal and shear in [LatticeLocal §2](LatticeLocal.md). This follows by multiplying the inverse linear tile map by $`V^{1/d}`$. The $`D_G`$ range over a compact set if $`rI\le G\le MI`$.

Fix a compact continuity set $`\mathcal B\subset X_d`$ of positive invariant measure. For almost every p in the bounded slope range of the chart there are arbitrarily large integers j with
$$
                             B_{2^{-j}} S_p\Lambda^0\in\mathcal B .         \tag{LP7}
$$
Indeed (P4) applies also with the base indicator of any bounded measurable set of slopes, by $`L^1`$ approximation of that indicator in the same theorem. If the set of slopes with only finitely many visits had positive measure, its integral against the visit indicator would tend to zero by dominated convergence. Equidistribution gives instead its measure times $`\omega(\mathcal B)>0`$. This argument needs no independence of visits.

The exceptional set of slopes pulls back to a null set of positive-definite second-order base points. The gradient map on these points is countably Lipschitz with approximate differential H. For instance at a point of quadratic expansion the error after its tangent is bounded by $`C|v|^2`$ in some ball. Comparing supports at a nearby point and at its translates of step equal to its distance from the center gives a $`C'`$-Lipschitz bound relative to the center. Group by common bound and radius and split into small pieces. Comparing to the quadratic with a step equal to a small fixed fraction of this distance, then letting that fraction decrease, gives the differential H there. Apply the area formula piecewise, since $`\det H>0`$. This is the same local argument as in [Global §3](Global.md).

Thus, at almost every required good center we can impose (LP7) and still have a fine Vitali family. Before choosing $`\eta`$, fix a compact neighborhood containing in its interior all the $`D_G\mathcal B`$ in (LP6) for the retained Hessian range. Apply (P2) to this **one** compact neighborhood and a finite s-net of possible upper activity values, covering the range of g from above. Monotonicity and the Lipschitz bound on $`\mathfrak p_d`$ allow the error to be made $`O(s)`$ for every center. Now choose h from the visits in (LP7) sufficiently small for the geometric tolerances. Once the resulting tiles have been reduced to a finite family, (LP6) and $`\Lambda_n\to\Lambda`$ place every corresponding actual lattice in the chosen compact neighborhood eventually. The degenerate and residual boxes use only (P3) for fixed regions, with its universal constant. This proves the claimed order of choices even if the original lattices vary.

The good open point-normal conditions and the other open boxes cover every supporting pair of L. They also cover all supporting pairs of any sufficiently close hull, by passing to limits of points and normals and using uniform convergence of support functions. Choose for each vertex one strict normal and one containing set, resolving ties deterministically. The resulting tuple of restricted sets determines the original polytope. Multiplication of the independent upper sums is a bound with no extra assignment factor, even on overlapping regions. It overcounts possible tuples. By (LP4) the summed good coefficient is at most $`\Phi_g(L)+O_L(s)`$, using uniform continuity of g and the tile mass control. The other costs are bounded by (LP5) summed over projected area and $`O_{L,g}(\zeta^{1-b}+\zeta)`$. At fixed $`\zeta`$ and its M, first make r small, then s small and select the compact family, tolerances and finite tiles as above. Finally take n large with the hull sufficiently close. Sending the error budgets to zero proves the local upper bound. Compactness and a finite subcover of each closed set in the admissible pair space give the upper half of (LP3).

## 5. Lower count and control of the vertex set

Fix an admissible pair $`(L,Z)`$ with L full-dimensional and a prescribed open neighborhood. Choose a finite net $`x_j`$ of distinct points of Z sufficiently fine that their convex hull is near L, and choose a unit outer normal $`n_j`$ of L at each. These anchors will also ensure the desired approximation of Z even on flat faces.

If $`\Omega(L)>0`$, restrict to almost all its mass on points with $`rI\le H\le MI`$ for suitable finite cutoffs. The graph expansion with positive-definite Hessian implies contact with the tangent only at this point, since a second contact would give a straight boundary segment contradicting the expansion. Such a point lies in $`\operatorname{ext} L\subseteq Z`$ and, apart from the finite anchors themselves, satisfies all the strict inequalities $`n_j\cdot x<n_j\cdot x_j`$. Take arbitrarily small good tiles as in §3, using $`G=H`$. There is **no** compact visit restriction for these lower tiles, since (P2) gives the same lower constant at every fixed tolerance for every fixed shape. Impose small mesh, accurate integral replacement, and the strict anchor inequalities throughout the closed possible point regions. All can be imposed by taking h sufficiently small at each center. A finite selection with disjoint closed graph traces captures all but arbitrarily small mass by Vitali and absolute continuity. In each tile all allowed points will therefore be close to Z. If $`\Omega(L)=0`$, use no tiles.

Here is the precise interaction argument. Fix $`0<\sigma<1/4,\ \eta<\sigma/100`$. On twice the base take the scaled graph error below $`\eta^2`$. Use a set allowed by (P1) with tolerance $`\eta`$, compressed horizontally by $`1-\sigma`$, vertically by $`(1-\sigma)^2`$ and then translated upwards by $`3\eta^2`$ in the scaled coordinates. The input lattice is the inverse image of the actual lattice under this full affine map, so the resulting points **already belong to the requested lattice**. They are above the scaled lower graph by between $`\eta^2`$ and $`5\eta^2`$ and inside L by the common upper column margin, for small h. The scaled slope error is at most $`\eta`$. At a certificate point of scaled base v, the gap from the certificate plane to the scaled true graph at y is bounded below by
$$
                  |y-v|^2/2-\eta |y-v|-5\eta^2 .
$$
This is positive on $`\partial D`$. A point of L violating strict exposure cannot project outside D by the segment argument through its boundary. Inside D it must have base within $`5\eta`$ of v, at most $`6\eta^2 h^2`$ vertically from the true graph in physical coordinates. Any nearest boundary point is then in the chart by the fixed buffer and in the tile interior since its scaled base shifts by at most $`6\sqrt M\eta^2 h`$. This holds for the certificate point itself as well. Disjoint graph traces imply that points from different tiles cannot violate these certificates and that all their allowed regions are disjoint. The same small-h reasoning works in each tile separately.

It remains to place **strictly exposed lattice anchors** without spoiling these certificates. Translate the origin to an interior point of L just for the following construction, translating the lattice with it. Then $`h_j=n_j\cdot x_j>0`$. Put
$$
  y_j=\frac{x_j}{1+\epsilon |x_j|^2},\qquad
  a_j=\frac{h_j}{1-\epsilon |x_j|^2},\qquad
  m_j=n_j+2\epsilon a_j x_j .                                               \tag{LP8}
$$
For small positive $`\epsilon`$, all $`y_j`$ are in the interior, and
$$
  a_j-m_j\cdot y_i=
    \frac{h_j-n_j\cdot x_i+\epsilon a_j|x_i-x_j|^2}{1+\epsilon |x_i|^2}
$$
is zero at j and strictly positive otherwise. This single formula works even when several anchors belong to one face and an endpoint is a corner. An inward displacement along independently chosen normals would have no such common sign. Choose $`\epsilon`$ sufficiently small **after** the tiles. The anchor certificates continue to beat all possible tile points by the finite strict margins. Every closed trace avoids the original anchors, by taking the initial tile diameters small compared to each center's distance from this finite set. Every nearest boundary point to any $`y_j`$ is near $`x_j`$, hence outside all traces. Thus the tile certificates beat these anchors by the preceding geometric criterion. All these conditions persist when rounding $`y_j`$ to a nearest lattice site for large n, since the mesh radius is uniformly $`O(1/n)`$, the anchors have interior slack, and the criterion uses separation from closed traces. Distinct anchors stay distinct.

If needed, choose the original net sufficiently fine to guarantee a full-dimensional hull, since the convex hull of Z has interior. All choices of the tile sets, including empty ones, give different polytopes. All their points remain vertices and the fixed anchors lie in separate regions. The Hausdorff targets follow from the fine net and proximity of every point to Z. The extra weights of the finitely many anchors contribute $`O(1)`$ to the log count.

By (P2) and (LP4) each tile has lower normalized log cost at least
$$
              (1-\sigma)^m V^b\,\mathfrak p_d(g(x)-s),
$$
where x is its center and s bounds the variation on the allowed region. Here the factor is $`(1-\sigma)^{(d+1)b}=(1-\sigma)^m`$. All tiles are fixed before the n limit, and the compact-state lower bound includes arbitrary shifts. Multiply the counts. Let the missed mass, integral errors, weight variation and $`\sigma`$ tend to zero to get the claimed lower value. This proves it also when the mass is zero, using just the anchors.

For a thin L take a finite net in Z. Contract toward an interior point of K to ensure an arbitrarily small positive interior margin in K. The contracted points all lie on a hyperplane. In that plane take distinct points very near them, adding a few near one of them as necessary. Lift them to a shallow strictly convex quadratic graph over the plane, with arbitrarily small displacement. They are all strictly exposed by the graph tangents and can be made affinely spanning. For example include near one of the planar points a translated small multiple of $`0,e_1,\ldots,e_m,2e_1`$ in the plane, whose lifted points are affinely independent. Rounding preserves these finite strict inequalities and interior margins for large n. Their weighted normalized log count is at least zero in liminf. Their hull approximates L since $`\operatorname{conv}Z=L`$. This finishes (LP3).

## 6. Consequences and boundaries

Taking the full product gives (LP1) since every L occurs in (LP2), for instance with $`Z=\partial L`$. A positive competitor is a small ball. Compactness and upper semicontinuity then give the rate and exponential concentration statements. Applying (LP3) to $`\lambda+t g`$ gives another useful check. If $`\mathfrak p_d`$ is differentiable at $`\lambda`$, the measures
$$
                    n^{-\tau}\sum_{x\in V(P)}\delta_x
$$
under constant log weight $`\lambda`$ concentrate jointly with the hull on the family $`(L,\mathfrak p_d'(\lambda)\nu_L)`$ for maximizing L. To see the fixed-distance exponential bound, take a pair with maximizing L and a different finite candidate measure. Separate it by a continuous test g and choose the sign so the tested mass is strictly larger than the candidate value from the derivative. The local upper bound at L with activity $`\lambda+t g`$ for small positive t, minus t times the forced mass, gives a strict deficit by differentiation at $`t=0`$. Nonmaximizing L already have a deficit. Use compactness from the uniform cardinality bound in (P3). The target graph is closed since curvature measures converge weakly along converging maximizers by (K2) and equality of masses. This argument does **not** establish differentiability at zero. Convexity ensures differentiability except possibly countably many parameters.

For comparison only, the uniform-density law in Note [Boundary](Boundary.md) (B1) uses $`c_d A(K)^{1/b}/|K|`$ with iid labels. Here (LP1) uses $`\mathfrak p_d(0) A(K)`$ with no labels. The variational optimizers agree, while the constants, exponents, scaling regimes and uses of vertex frequency differ. For an ellipsoid the common optimizer follows from [the affine isoperimetric inequality](https://arxiv.org/pdf/1908.07897#page=8). For the cube in $`d\ge3`$, (C1) and upper semicontinuity give a strict exponential deficit for all-lattice-polytope counts in some neighborhood of the BBL zonotope limit. The zonotope counting speed $`n^{d/(d+1)}`$ is strictly smaller than $`n^\tau`$ in these dimensions.

**Reproduction and remaining questions.** The proof is analytic. Check first the arithmetic lattice comparison in (P4)–(P7), then the order of choices in (LP6)–(LP7). Omitting the return to a common compact set would leave a genuine uniformity gap at nonsmooth varying scales. Finally verify the fixed anchor and disjoint-certificate tests around (LP8). No uniqueness conclusion for a general wall, no exact value of the lattice constant, no formula at fixed vertex count and no machine verification of homogeneous dynamics are claimed. A single typical hull in every wall would require uniqueness of the maximizing shape or an additional selection argument. Even then the full vertex set requires the extreme-point condition beyond any empirical convergence statement.

# Note G1. Regularity of free boundary patches in cubes and simplices

## 1. Statements

Put $`d=m+1\ge4`$. Take a cube or a regular simplex $`K`$ centered at zero with inradius one. Denote the unit outer facet normals by $`E`$, $`N=|E|`$, and let $`M`$ be **any** maximizer of the generalized affine surface area
$$
             \Omega(M)=\int_{\partial M}\kappa_M^{1/(m+2)}\,dS
$$
among compact convex subsets of $`K`$. Put $`h=h_M`$, $`Hf=\nabla^2_S f+fI`$, $`\beta=1/(m+2)`$.

**G1.** There is a punctured neighborhood of each contact in which the boundary of $`M`$ is smooth with positive definite second form. Section 2 gives a local argument using a minimum dimension of normal cones. This part is independent of the 2026 Plateau theorem. The same local smoothness, with uniform annular estimates, is already included in Note [Lat-R1](Lat-R1-Profiles.md) by another method.

**G2.** $`M`$ is strictly convex, its boundary is $`C^1`$ everywhere and real analytic with positive definite second form outside its $`N`$ contacts. Its support is real analytic with $`Hh>0`$ on $`D=\mathbb S^m\setminus E`$.

**G3.** The following statements hold.

* For any two distinct maximizers and every linear hyperplane $`V`$, their supports on $`\mathbb S^m\cap V`$ agree on a set of Hausdorff dimension at most $`m-2`$.
* Writing $`S=(\det Hh)^{-\beta}\operatorname{cof}Hh`$ on $`D`$, with round area $`d\omega`$, for all smooth tests
$$
                    \int_D S:H\phi\,d\omega
                          =\frac{m\Omega(M)}{N}\sum_{n\in E}\phi(n).         \tag{1}
$$
In each affine chart $`p\mapsto n+p`$ at a pole, $`g(p)=h(n+p)-1`$, this means
$$
           \operatorname{div}\operatorname{div}
                \big((\det D^2 g)^{-\beta}\operatorname{cof} D^2 g\big)
                                     =\frac{m\Omega(M)}N\,\delta_0           \tag{2}
$$
on $`\mathbb R^m`$. In (1)–(2) the pressure is written before the first-variation factor $`1-\beta`$.

The regularity and projection assertions transport to nonsingular affine images, with directions transformed by the dual map. The pressure formula uses the stated centered normalization. No uniqueness is claimed. There are two independent routes to G2. Section 2A invokes Note [Lat-R2](Lat-R2-Gauges.md) (R7) with Note [C1](C1-Contacts.md), without using the 2026 preprint. Sections 3–4 use G1 and the 2026 general Plateau theorem, including its admissible class convention, without Note [Lat-R2](Lat-R2-Gauges.md). Section 5 works with either route. In dimension four for the cube the conclusions were already obtained by Note [W1](W1-Separation.md).

## 2. A local argument at the removed caps

Note [C1](C1-Contacts.md) gives the exact contact set $`E`$ in these coordinates, a single support point for each facet normal, and an inward graph $`u`$ at $`n`$ with
$$
                    c|x|^{m^2/2}\le u(x)\le C|x|^{m^2/2}.                 \tag{3}
$$
It follows that the normal is unique there. Fix an open graph patch about $`n`$, small enough that the wall meets it only at $`n`$. Every support face incident to any sufficiently nearby point is wholly inside the patch. Otherwise one could pass to a limiting supporting plane at $`n`$ with a contact outside the patch, contradicting uniqueness of both plane and point. No such face at a nearby point different from $`n`$ can meet $`n`$.

On any relatively compact open graph region disjoint from contacts, $`u`$ is affine maximal for convex variations supported on compact subsets. To see this, first take a sufficiently small positive fraction of the variation to preserve all wall constraints and the strict gap from the opposite fiber endpoint. The lower graph patches convexly by collar agreement. Concavity of $`(\det A)^\beta`$ on positive semidefinite matrices, by the concavity of $`(\det A)^{1/m}`$ and $`m\beta<1`$, gives the full comparison.

Call a point bad if it lacks a neighborhood of smoothness with positive definite second form. In the smaller punctured open neighborhood above suppose there is a bad point. Choose such a point $`x`$ of smallest dimension of its normal cone $`C_x`$ in the ambient space. For any point $`y\ne x`$ sharing a supporting plane with $`x`$, all points $`z`$ in the open segment $`xy`$ are bad, and $`C_z=C_x\cap C_y`$. Take $`z`$ close enough to $`x`$ to stay in the smaller punctured neighborhood. Minimality implies $`C_x\subseteq C_y`$. Indeed $`C_x\cap C_y`$ is cut out of $`C_x`$ by $`\nu\cdot(y-x)=0`$, with the whole cone lying on one side, so a proper cut lowers dimension.

Thus the union of **all** support faces through $`x`$ is a single compact convex face $`F`$, the intersection of those faces. It lies inside the graph patch and misses the wall. Its projection to graph coordinates is compact convex. Choose a bounded convex open domain around this projection with closure inside the patch and disjoint from the projected contact, for instance a sufficiently small open thickening. At the projection of $`x`$ the graph lies strictly below the cone from that point to its boundary values, except at the vertex. Equality at an intermediate point would force linearity on the full radial segment to a domain boundary point. A support at an interior point of that segment then supports at both ends, contrary to $`F`$ being strictly inside. Apply [Sheng, Trudinger and Wang, Lemma 2.3 and Proposition 2.1](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=5) in these graph coordinates. This contradicts badness, proving G1. The minimum is local to the indicated open neighborhood, so no regularity of endpoints of $`F`$ was required.

## 2A. A direct route to G2 by the free point criterion

Here the inputs are Note [C1](C1-Contacts.md) and Note [Lat-R2](Lat-R2-Gauges.md), R7. By C1 the only wall contacts are the facet centers. At each the estimate (3) gives a unique supporting normal, and the supporting face is a singleton. An exposed face through a noncontact point therefore cannot contain a contact, since its plane would be the unique supporting plane there and the face would be that singleton. Consequently the whole union of exposed faces through any noncontact point lies in the interior of $`K`$. These are exactly the hypotheses of R7 at that point. R7 gives real analyticity and positive definite second form locally. We use no contact assertion from R8, whose wall power condition does not apply on a flat facet.

There are now no boundary line segments, since none can contain a contact and each noncontact point has positive curvature. Every point has a unique normal, so the closed normal graph gives $`C^1`$ regularity. At each normal off $`E`$ the support point is free, and the analytic inverse function theorem for the Gauss map gives an analytic support with positive radii there. This proves G2 directly. The next two sections give the alternative Plateau argument.

## 3. A smooth reference for a central Plateau problem

For each $`n\in E`$ cut off a small open cap of the boundary by a plane $`x\cdot n=1-b_n`$, $`b_n>0`$. Make the closed caps disjoint and inside the respective graph patches in §2. Their rims and collars on both sides are smooth with positive definite second form on the surface. Indeed the rims are the boundaries of small sublevel sets of $`u`$, regular since $`\nabla u(x)\cdot x\ge u(x)>0`$ there. Each closed cap is a disk. Write $`Y`$ for the remaining compact surface, retaining the rims. It is connected, as can be seen by radial projection, deleting the interiors of finitely many disjoint disks in a sphere of dimension at least two.

Construct a connected smooth locally uniformly convex reference surface $`Y_0`$ with the same boundary and matching $`Y`$ on collars of all its boundary components. Here are details ensuring the required Gauss image condition. On the full sphere take the gauge $`p`$ of $`M`$. On the directions of the rims and their collars it is smooth with $`Hp>0`$, by radial transversality and positive curvature. Approximate it by averaging rotations with a smooth approximate identity and adding a small positive constant on the sphere, giving $`p_j`$ with $`Hp_j>0`$. This converges in $`C^2`$ on smaller closed collar regions. Use a smooth cutoff to keep $`p`$ on the removed caps and smaller rim collars, and take $`p_j`$ on the rest of the core. Put all transitions compactly in the regions of $`C^2`$ convergence with $`Hp>0`$. For large $`j`$ the patched positive gauge $`p_0`$ has strictly positive spherical Hessian on the core and its collars. It remains convex globally by local convexity of the homogeneous extension away from zero and positivity on opposite rays. The central portion of its unit surface is $`Y_0`$.

For every $`s\in[0,1]`$ the gauge $`(1-s)p_0+sp`$ yields a closed convex hypersurface unchanged on the fixed caps and their collars. Its central portion $`Y_s`$ has the prescribed boundary and is locally convex. These surfaces vary continuously in radial coordinates. The normal image of $`Y_0`$ is the complement of the normals of the open caps in $`\mathbb S^m`$. In fact every normal supports the closed reference body, and a normal at a point of an open cap has a unique support point, by positive curvature off the tip and strict contact at the tip. At the tip, retaining its local strict inequality suffices for global uniqueness by convexity. The same observation for every $`s`$ shows that the images for $`Y_s`$ are contained in that of $`Y_0`$. Each removed image contains its pole as an interior point, by compactness, unique support there and the openness of the cap in the surface. The facet normals positively span the ambient space. Every hemisphere contains at least one of them in its interior, so the Gauss image of $`Y_0`$ contains no hemisphere.

## 4. Comparing the Plateau competitors

Use [Trudinger and Wang, The higher dimensional affine Bernstein and Plateau problems, arXiv:2610.09385v1, pp. 6–7, Theorem 2.4](https://arxiv.org/pdf/2610.09385v1#page=6). Use the admissible class $`S[Y_0]`$ of their variational problem (2.5), consisting of oriented locally convex immersions of the fixed compact connected parameter manifold with the prescribed boundary, continuously deformable from $`Y_0`$ through locally convex hypersurfaces with Gauss images in that of $`Y_0`$ at intermediate times. Here take the parameter manifold to be the closed radial direction domain of the central portion, a sphere with the open cap disks removed. Its boundary is mapped to the fixed rims by the common radial parametrization. The deformations of §3 use exactly this manifold and boundary data. In particular $`Y`$ belongs. We use explicitly the collar property of this class stated in [their §6, p. 43, paragraph immediately after Lemma 6.2](https://arxiv.org/pdf/2610.09385v1#page=43). A smooth locally uniformly convex enlargement past the prescribed boundary supplies a common locally convex extension for each admitted competitor, with the added part unchanged. See also [the 2005 Plateau paper, §3 after Lemma 3.2](https://arxiv.org/pdf/math/0405541#page=12) for the extension convention. Only a fixed narrow smooth collar inside each removed cap is used as the enlargement. We do not apply this property to unrestricted surfaces with just the same boundary.

For any competitor $`Z\in S[Y_0]`$ extend by these collars, then complete each collar with the original cap. This gives a connected compact locally convex immersed hypersurface without boundary. Local convexity at the first seams is precisely the cited extension property. At the second seams it follows from agreement with the old cap on a whole collar. Self-intersections have not been assumed absent. This immersion is complete for the induced length metric, by compactness and local convex graph charts, and has a strict local supporting plane in a smooth cap annulus. By [van Heijenoort's theorem, as stated by Alexander and Ghomi, Lemma 4.1](https://ghomi.math.gatech.edu/Papers/ConvexHullProblem.pdf#page=11), it is embedded and bounds a convex body. The body lies in $`K`$, since the unchanged tip of each cap has the corresponding facet plane as a local support, and this is therefore a global support with the same side. There is no area contribution from any seam, a finite union of smooth sets of dimension $`m-1`$. Subtracting the common cap areas from the enclosed comparison gives
$$
                                \Omega(Z)\le\Omega(Y).
$$

Thus $`Y`$ is a maximizer for the precise Plateau problem of the 2026 theorem. The reference is bounded, connected, smooth, locally uniformly convex up to its smooth boundary, and its normal image contains no hemisphere. Theorem 2.4 gives strict convexity and smoothness in the interior. Local free graph maximality and STW Proposition 2.1 give positive definite second form. Together with §2 and (3), this gives strict convexity everywhere and a unique supporting normal at every point. The normal is continuous by compactness and the closed normal graph.

In inward graph coordinates the free equation is
$$
                (\operatorname{cof}D^2u):D^2[(\det D^2u)^{\beta-1}]=0 .
$$
This follows by compactly supported smooth variations and divergence freedom. Its order-four symbol at $`A=D^2u>0`$ is $`(\beta-1)(\det A)^\beta(\xi^TA^{-1}\xi)^2`$. The coefficients are analytic there. By [Morrey, §6.7, Theorem 6.7.6](https://www.math.sci.hokudai.ac.jp/~jimbo/morrey.pdf#page=141) the graph is real analytic. The analytic inverse for its gradient and the local Legendre transform give G2 for the support.

## 5. Projection and pressure

The restriction of a support difference to $`(\mathbb S^m\cap V)\setminus E`$ is analytic on a connected manifold since $`m-1\ge2`$. If it vanished identically, continuity would give identical projections, hence identical maximizing bodies by Projection §§1–3. Otherwise at each zero there is a finite first nonvanishing derivative. Some derivative of one order less has a regular zero there, so the zeros are contained in a countable union of hypersurface charts. This proves the claimed dimension bound, including the finite excluded set.

The proof of (1) is included to avoid regularity assumptions on the support at the poles. In the normal chart $`p\in n^\perp`$ set $`B=D^2g,\ T=(\det B)^{-\beta}\operatorname{cof} B`$. The affine area element is $`(\det B)^{1-\beta}dp=(\det Hh)^{1-\beta}d\omega`$. Indeed the degree-one Hessian restricts to $`Hh`$ on the tangent plane, and the chart pullback to $`n^\perp`$ involves the scalar $`|n+p|^{-1}`$ and orthogonal projection with determinant $`|n+p|^{-1}`$. Thus $`\det B=|n+p|^{-(m+2)}\det Hh`$ and $`d\omega=|n+p|^{-(m+1)}dp`$. This, or the area formula of the support parametrization, gives the identity. Differentiating on compact free regions, for a test extended homogeneously we have $`S:H\phi\,d\omega = T:D^2(\phi(n+p))\,dp`$. This first variation vanishes upon integration for tests away from the poles. Indeed they perturb the support in either sign by small amplitudes, preserving the facet constraints and convexity by uniform positive radii on the varying patch and unchanged support elsewhere.

Near a pole, $`g(0)=0,\ \nabla g(0)=0`$. Write $`\epsilon_r=\sup_{|p|<r}|\nabla g(p)|\to0`$. The factor $`(\det B)^{-\beta}`$ is bounded by the inward graph determinant estimate of [STW, Lemma 3.2, (3.6)](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=8) in a small cap, using inverse Hessians on its punctured part. This lemma uses the inward replacements of a convex lower graph with constant boundary value and applies without a uniform convexity hypothesis on the wall. The a.e. determinant upper bound there extends on the punctured patch by continuity. Since $`\nabla g+tp`$ is injective for $`t>0`$,
$$
 t\int_{|p|<r}\operatorname{tr}\operatorname{cof}B
      \le \int_{0<|p|<r}\det(B+tI)
      \le |B_1|(\epsilon_r+tr)^m .
$$
Choosing $`t=\epsilon_r/r>0`$ gives $`\int_{|p|<r}\operatorname{tr}T=O(r\epsilon_r^{m-1})=o(r)`$. Cutoffs at radius $`r`$ on a test vanishing at the pole have second derivatives $`O(1/r)`$ in this chart, and hence give vanishing contributions. Consequently only value evaluations occur in (1). All coefficients are equal by the facet symmetry of every maximizer.

To compute the coefficient, test with the support modified in each chart to $`1+(1-\chi_r)g`$, where $`\chi_r`$ equals one near zero and vanishes beyond $`2r`$ with derivative costs of orders $`r^{-1},r^{-2}`$. The pole values are one. Terms where a derivative hits the cutoff are bounded by $`C(\epsilon_{2r}/r)\int_{|p|<2r}\operatorname{tr}T=o(1)`$. The main integrand tends in integral to $`m`$ times the affine area density. Thus the common coefficient is $`m\Omega(M)/N`$. The open hemisphere of the chart contains no other facet normal, proving (2) on the full chart.

## 6. Checks and provenance

* Note [C1](C1-Contacts.md), for all maximizing bodies via Projection §§1–3. Its auxiliary inputs are Notes Rigidity and Hessian. Note [Lat-R1](Lat-R1-Profiles.md), already gives G1 and stronger estimates by simultaneous approximation. The proof here uses the local STW criterion directly. The pressure argument extends the method in Note [W1](W1-Separation.md).
* The 2026 preprint above is v1, 7 October 2026, PDF. Its general Theorem 2.4 concerns a smooth **reference**, not just a set of nonsmooth Plateau data. The construction in §3 supplies it. We have used the theorem and extension property as external inputs. This is not an independent verification of the full preprint.
* Other source PDF hashes are STW, 2005 Plateau paper, Alexander–Ghomi and Morrey. The proof uses STW Lemma 2.3 in its stated form, independent of the exponent misprint just after its (2.12).
* In the 4D cube $`m=3,N=8`$ give $`3\Omega/8`$ in (1) and $`3\Omega/10`$ after multiplication by $`1-\beta`$, as required. The projection dimension argument needs connectedness after removing finitely many poles, and the collar argument needs positive spanning of the removed normals.

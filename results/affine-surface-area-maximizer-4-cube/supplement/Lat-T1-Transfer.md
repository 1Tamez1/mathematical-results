# Note Lat-T1. The standard-grid hull count in every fixed dimension
## Statement

Let $`K\subset\mathbb R^d`$ be compact and convex with interior, $`d\ge2`$. Write $`q=d-1,\ b=q/(d+1),\ \beta=1/(d+1),\ \tau=db`$. Use all nonempty compact convex subsets of $`K`$, with Hausdorff distance. For a body $`L`$ put
$$
  \Omega(L)=\int_{\partial L}\kappa_L^\beta\,d\mathcal H^q
$$
using a.e. generalized curvature, and set it to zero on thin sets. Define $`C_n(E)`$ as the number of geometrically distinct nonempty polytopes $`P\in E`$ with vertices in $`K\cap n^{-1}\mathbb Z^d`$, including all dimensions and locations. Use $`\log 0=\sup\varnothing=-\infty`$.

There is a constant $`0<\pi_d<\infty`$ such that, for every closed $`F`$ and open $`G`$,
$$
 \limsup n^{-\tau}\log C_n(F)\le \pi_d\sup_F\Omega,\qquad
 \liminf n^{-\tau}\log C_n(G)\ge \pi_d\sup_G\Omega.                         \tag{T1}
$$
The two local bounds below also give upper semicontinuity of $`\Omega`$. Thus $`A(K)=\max\Omega>0`$, and $`\mathcal M(K)=\{\Omega=A(K)\}`$ is nonempty compact. With $`P_n`$ uniform on the entire finite collection for large $`n`$,
$$
 \limsup n^{-\tau}\log\Pr\{d_H(P_n,\mathcal M(K))\ge a\}
 \le -\pi_d\,[A(K)-\sup_{d_H(L,\mathcal M(K))\ge a}\Omega(L)]<0
 \quad(a>0).                                                               \tag{T2}
$$
Here the distance to a family is the infimum of distances to its members. Consequently a unique maximizer answers [Bárány–Bureaux–Lund, §6 Question 1](https://arxiv.org/pdf/1610.06400v2#page=17) affirmatively for that $`K`$. Conversely, concentration at a single shape with a strictly negative upper exponent at this speed for every fixed positive tolerance implies uniqueness. Every neighborhood of each maximizer has probability of logarithmic order zero at this speed, by (T1). Ordinary convergence in probability alone need not have this exponential strength. No assertion of uniqueness is made.

This proof specializes the arguments identified at the end. Its aim is a checkable implication using zero activity and a fixed grid. It needs no labelled law, differentiability of pressure, joint vertex-set statement, or a separate compactness theorem for the curvature functional.

## 1. Two inputs and a local comparison

Write $`D=(-1/2,1/2)^q,\ Q(x)=|x|^2/2`$. For a translate $`a+N^{-1}\Lambda`$ of a scaled unimodular lattice in $`\mathbb R^d`$, let $`F_\eta(N,\Lambda,a)`$ be $`N^{-\tau}`$ times the log number of finite subsets, empty allowed, satisfying for every point $`(x,z)`$ in the subset
$$
 x\in D,\quad |z-Q(x)|<\eta^2,\quad
 \exists g,\ |g-x|<\eta,\quad w-z>g\cdot(y-x)
 \ \text{for all other points }(y,w).                                    \tag{1}
$$
Here $`0<\eta<1`$. These sets are convexly independent. $`N>0`$ can be real. We show that for every nonempty compact family of initial lattices, with unrestricted translates,
$$
 \lim_{\eta\downarrow0}\limsup_{N\to\infty}\sup_{\Lambda,a}F_\eta
 =
 \lim_{\eta\downarrow0}\liminf_{N\to\infty}\inf_{\Lambda,a}F_\eta
 =\pi_d.                                                                  \tag{2}
$$
Only the lower inequality at fixed $`\eta`$ and the upper inequality after shrinking $`\eta`$ will be used.

**Coarse count.** In any fixed bounded convex box of volume $`V>0`$, the log count of convexly independent subsets divided by $`N^\tau`$ has limsup at most $`C_d V^b`$, uniformly for the compact family and translates. Indeed an affine map of determinant magnitude $`N^d`$ takes the affine lattice to $`\mathbb Z^d`$. There are $`O(N^d)`$ candidate sites and a spanning set for all large $`N`$ by the shortest vector and covering radius bounds on the compact family (use finitely many bounded basis charts). Integer-coordinate volumes of full-dimensional hulls are in $`(1/d!)\mathbb N`$ by triangulation and at most $`N^d V`$. [Bárány–Vershik, GAFA 2 (1992), Theorem 1, (1.3)](https://users.renyi.hu/~barany/cikkek/52.pdf#page=1) bounds the log count of affine lattice equivalence classes at fixed positive volume $`W`$ by $`C_d(1+W^b)`$. Sum over polynomially many volumes. The locations of $`d+1`$ designated affinely independent vertices of a representative determine any embedded copy, giving a polynomial factor in $`N`$. Extend a thin nonempty convexly independent set by at most $`d`$ successive pyramid apices among the sites. The extra sites can be deleted in polynomially many ways. Include the empty set separately. The log cost of all polynomial factors vanishes after normalization. The coefficient is independent of the family and box, the starting threshold need not be.

**Arithmetic input.** Let $`X_d`$ denote unimodular lattices with invariant probability $`\omega`$. Set
$$
 B_t=\operatorname{diag}(t^{1/d}I_q,t^{-q/d}),\qquad S_x(y,w)=(y,w-x\cdot y).
$$
For every bounded measurable $`U\subset\mathbb R^q`$ and $`\omega`$-continuity set $`E\subset X_d`$,
$$
 \int_U1_E(B_tS_x\Lambda)\,dx\ \longrightarrow\ |U|\,\omega(E) \quad(t\downarrow0)                 \tag{3}
$$
uniformly on compact sets of starting lattices. Use [Kleinbock–Margulis, arXiv:math/0702433v4, (1.1),(1.2), Theorem 1.2](https://arxiv.org/pdf/math/0702433#page=2) with the last coordinate first, block sizes $`1,q`$, row $`-x^T`$, positive exponent $`s=(q/d)\log(1/t)`$, and $`q`$ negative exponents $`-s/q`$. All required absolute exponents tend to infinity. Coordinate permutation preserves the law, by conjugation on the group and on the integer subgroup even for negative determinant. The base density is integrable. For positive $`|U|`$, convergence on compactly supported continuous tests for the normalized pushforward implies weak convergence since the limiting mass is one. Apply this to any sequence of initial states in the given compact set to get uniformity for the fixed continuity set. The zero-measure case is immediate. The conjugation $`B_t S_x B_t^{-1}=S_{x/t}`$ checks the expansion direction.

For a child centered at $`x`$ of side $`t`$, the map
$$
  (y,w)\longmapsto (x+ty,Q(x)+t x\cdot y+t^2 w)
$$
takes slope $`g`$ to $`x+tg`$ and scales height errors by $`t^2`$. Its inverse has linear part $`\operatorname{diag}(t^{-1}I_q,t^{-2})S_x`$. Hence the child lattice is translated, with
$$
 M=Nt^{(d+1)/d},\quad \Lambda'=B_tS_x\Lambda,\quad M^\tau=N^\tau t^q.       \tag{4}
$$
The shift is the full inverse affine image of $`a`$, modulo $`M^{-1}\Lambda'`$.

Fix small $`\epsilon,\delta>0`$, say $`<1/10`$. Partition all but $`\delta`$ in $`\omega`$-mass into finitely many disjoint relatively compact Borel continuity cells $`E_j`$ such that any two lattices in one cell are related by a determinant-one map $`A`$ with $`\|A-I\|\le c_d\epsilon^2`$. Here $`c_d>0`$ can be as small as needed. Cover a large compact set by small basis chart balls with null boundaries and take successive differences. Write $`E_0`$ for the remainder. For nonempty cells $`j>0`$ put
$$
 w_j(M)=\sup_{\Lambda'\in E_j,\ a'} F_\epsilon(M,\Lambda',a'),\qquad
 A_{\epsilon,\delta}=\limsup_{M\to\infty}\sum_{j>0}\omega(E_j)w_j(M).
$$
These scores eventually lie in $`[0,C]`$, with $`C`$ depending only on $`d`$, by the coarse count in a common bounding box.

Every target lattice of parameter $`M`$, arbitrary shift, in cell $`j>0`$, admits log count at least $`M^\tau w_j(M)`$ in the enlarged base $`(1+\epsilon)D`$ with tolerance $`2\epsilon`$, for all sufficiently large $`M`$. Indeed transform a source by $`A`$, then translate it to the desired coset by a vector of length $`O(1/M)`$ using the common covering-radius bound. This single map transfers every source set injectively. On the bounding box the displacement is $`O_d(c_d\epsilon^2)+O(1/M)`$. The exposing covector $`(g,-1)`$ transforms by $`A^{-T}`$, with slope change $`O_d(c_d\epsilon^2)`$ after normalization because the slopes are bounded. All strict inequalities survive exactly. The displacement and the bounded local Lipschitz constant of $`Q`$ give the enlarged tolerances by choosing $`c_d`$ small then $`M`$ large. Take the supremum over sources. No selection of a measurable maximizing shift is required.

**Upper comparison.** Denote the left side in (2) by $`U_*`$. At fixed $`0<t<1/4,\ \eta\le t\epsilon`$, cut $`D`$ by a grid of side $`t`$ with common uniform offset in its period cell. For each fixed parent lattice almost every offset avoids all possible parent points on the grid faces. Retain the full cubes meeting $`D`$. Each restriction of a parent set is allowed in the child by (4). The tuple determines the parent by union, so one may multiply the upper counts. At this fixed $`t`$ all child states for centers in $`2D`$ stay in a compact set. For large $`N`$, charge the same universal $`C`$ (enlarged once) in $`E_0`$ by the coarse count. The threshold may depend on $`t`$. Averaging the resulting upper bound over the offset gives
$$
 F_\eta\le\int_{(1+t)D}\left(C1_{E_0}+\sum_{j>0}w_j(M)1_{E_j}\right)(B_t S_x\Lambda)\,dx .
$$
Indeed integrating the sum over centers per period and dividing by period volume converts it to the spatial integral times $`t^{-q}`$, canceled by (4). The strip outside $`D`$ costs $`O_d(Ct)`$. On $`D`$, (3) incurs error bounded by $`C`$ times the sum of the finitely many absolute mass errors, uniformly in the varying bounded scores. Take $`N\to\infty`$ first at fixed $`t`$, then $`\eta\downarrow0`$, then $`t\downarrow0`$. Thus $`U_*\le A_{\epsilon,\delta}+C\delta`$.

**Lower comparison.** Denote the second iterated limit in (2) by $`L_*`$, possibly with another initial compact family. Fix a sufficiently large real $`M`$ first. Take $`t=(M/N)^{d/(d+1)}`$ and grid spacing $`t(1+9\epsilon)`$, keeping enlarged bases $`x+t(1+\epsilon)D`$ contained in $`D`$. Fill only $`j>0`$ cells using the transferred families, others empty. Errors in the parent slope and height are bounded by $`2t\epsilon,4t^2\epsilon^2`$, so any fixed parent tolerance works eventually. At horizontal separation $`r\ge8t\epsilon`$ the gap above a certificate from another child is at least $`r^2/2-2t\epsilon r-8t^2\epsilon^2>0`$. The unions are injectively encoded because the bases are disjoint. The lower log bound holds at every offset. Averaging gives the normalized lower bound
$$
 (1+9\epsilon)^{-q}\int_{(1-t(1+\epsilon))D}
        \sum_{j>0} w_j(M)1_{E_j}(B_t S_x\Lambda)\,dx
$$
(up to null choices of centers). Use (3) now as $`N\to\infty`$ at fixed $`M`$, losing a vanishing strip. Let the parent tolerance decrease. The result holds for every sufficiently large $`M`$, so $`L_*\ge(1+9\epsilon)^{-q} A_{\epsilon,\delta}`$. Consequently $`U_*\le(1+9\epsilon)^qL_*+C\delta`$, and sending both parameters down proves (2) since the compact families were independent. Positivity follows already at a single fixed large $`M`$ before taking its limsup, by shifting a source to contain the origin and using the empty and singleton choices. Finiteness follows from the coarse count.

## 2. Boundary charts and scale choices

For a fixed body $`L`$, cover its boundary by finitely many patches compactly buffered in lower convex graph charts $`z=\varphi(u)`$ in orthonormal coordinates. At each center choose the vertical axis toward an interior ball center. Over a small projected disk the ball supplies uniform upward margin above the lower graph. Convexity gives local Lipschitz bounds, and every supporting unit outer normal there is proportional to $`(p,-1)`$ for a bounded subgradient $`p`$. Split up to surface area zero into disjoint relatively open pieces inside these charts by a fine generically translated ambient cubical grid. The grid faces can be taken null by averaging. Retain also a finite cover by closed subpatches for the residual estimate below.

By [Alexandrov's theorem, e.g. Azagra–Cappello–Hajłasz, Theorem 1.1](https://arxiv.org/pdf/2303.06265v2#page=1), a.e. in each piece
$$
 \varphi(u+y)=T_u(u+y)+\tfrac12 y^THy+o(|y|^2),\qquad H\ge0 .
$$
For the global version of that theorem extend the function from a smaller disk by the supremum of its bounded supporting planes there. Here $`T_u`$ is the tangent and $`p=\nabla\varphi(u)`$. The graph metric $`I+pp^T`$ and the normal quadratic form $`H/\sqrt{1+|p|^2}`$ give curvature $`\det H/(1+|p|^2)^{(q+2)/2}`$. Thus the graph area formula gives $`\kappa^\beta\,d\mathcal H^q=f\,du`$, with $`f=(\det H)^\beta`$. It is integrable on the buffered pieces. Indeed $`\mu=\Delta\varphi`$ is a locally finite nonnegative measure by convexity, $`\operatorname{tr}H\,du\le\mu`$ by Fatou on coordinate second differences tested against nonnegative smooth functions, and $`f\le(\operatorname{tr}H/q)^b`$.

Use tiles
$$
 u'=u+hG^{-1/2}v,\qquad z=T_u(u')+h^2w,\qquad v\in\overline D .
$$
For positive definite $`G`$, write $`P=h^q/\sqrt{\det G}`$, $`V=h^{d+1}/\sqrt{\det G}`$ for the base volume and affine Jacobian. Then $`V^b=P(\det G)^\beta`$. The transformed lattice has parameter $`N=n V^{1/d}`$ and state
$$
 D_G B_h S_p\Lambda^0,\qquad
 D_G=(\det G)^{-1/(2d)}\operatorname{diag}(G^{1/2},1),                      \tag{5}
$$
where $`\Lambda^0`$ is the fixed grid rotated into the chart. This follows by multiplying the inverse linear tile map by $`V^{1/d}`$. The shift may depend on $`n`$, as allowed by (2).

To apply the upper half of (2) at arbitrarily small regular scales, fix a compact continuity set $`\mathcal B\subset X_d`$ of positive probability. For a.e. slope in the chart range, $`B_{2^{-j}} S_p\Lambda^0\in\mathcal B`$ for infinitely many positive integers $`j`$. Indeed the bounded set of slopes with only finitely many visits is measurable. In (3) take this set as $`U`$ and $`\mathcal B`$ as $`E`$. Dominated convergence would give zero, forcing $`|U|=0`$.

Here is a direct null pullback check. At second-order points with $`H\ge rI,\ r>0`$, the graph lies above its tangent by at least $`r|y|^2/4`$ for sufficiently small $`y`$. Group by a common radius $`1/k`$ where this estimate holds and cut into countably many sets of diameter less than $`1/k`$. For two points $`u,v`$ in one such set, add the two tangent inequalities to get
$$
 (\nabla\varphi(v)-\nabla\varphi(u))\cdot(v-u)\ge (r/2)|v-u|^2.
$$
The inverse gradient on the image of each set is $`2/r`$-Lipschitz. It takes slope-null sets to base-null sets by the ball-cover definition of outer measure. Thus the good scales give a fine family at almost every required regular base point, without any requirement on individual rational slopes.

At fixed $`0<r<1<M_0`$, all $`D_G\mathcal B`$ for $`rI\le G\le M_0 I`$ lie in one compact set. Choose the upper tolerance $`\eta`$ of (2) for this set **before** choosing the fine return scales $`h=2^{-j}`$ in (5).

**Finite covering convention.** All projected closed tiles used within a piece have bounded eccentricity at fixed cutoffs. Choose them inside the piece and with doubled base within the chart. These form a fine cover of the desired centers. A disjoint family covering them up to base measure zero can be selected by decreasing dyadic diameter classes, greedily taking maximal disjoint closed tiles compatible with earlier choices in each class. Each class contributes finitely many by its positive volume lower bound. If a desired center is missed, it is at positive distance from any finite initial segment. An arbitrarily small eligible tile there must meet a chosen one of at least half its diameter, necessarily in the tail for sufficiently small tiles. Hence the missed centers lie in the union of balls of radii a fixed multiple of the selected diameters from every tail. Their total volume tends to zero by disjointness and bounded eccentricity. Across pieces the graph traces are disjoint. Boundaries are null. A finite subfamily suffices for any positive missed area or integrable mass budget. No resizing of a selected return scale is necessary.

**Residual estimate.** Suppose a compact residual set has surface area at most $`c\zeta`$. Intersect with the fixed closed subpatches and project. In each chart cover the compact projection by grid cubes $`U`$ of side $`l`$ meeting it, of total volume $`O(\zeta)`$ at sufficiently small $`l`$. For $`w`$ the graph minus a supporting plane at the cube center $`x`$, $`w\ge0,\ w(x)=0`$, and
$$
 \sup_U w\le C_q l^{2-q}\mu(C_q U).                                       \tag{6}
$$
In fact take $`R=2\sqrt q\,l`$. Jensen averaging on balls of radius $`R/2`$ centered in the cube bounds the supremum by $`2^q`$ times the mean on $`B(x,R)`$, itself at most the spherical mean at $`R`$ by even convexity of the radial mean. For a mollification of $`w`$, that spherical mean is bounded by the value at zero radius plus $`R`$ times its derivative at $`R`$. By the divergence theorem the derivative is the integral of the mollified Laplacian over the ball divided by sphere area. Bound the integral by $`\mu(B(x,2R))`$ for sufficiently small mollifier, then pass to the limit. The calculation includes $`q=1`$. The resulting sheared graph boxes have volume at most $`C l^2\mu(C_q U)`$. The sum of their $`b`$-powers is $`O_L(\zeta^{1-b})`$ by Hölder, bounded overlap of the uniformly enlarged grid cubes and $`q(1-b)=2b`$. Pad the finite boxes to be open, with additional cost at most $`\zeta`$, including zero-height cases. Constants depend on the fixed charts, independently of Hessian cutoffs. This controls singular trace even on null sets.

## 3. Upper near a prescribed hull

For every $`L`$ and $`e>0`$ there is a Hausdorff neighborhood with upper normalized log count at most $`\pi_d\Omega(L)+e`$ in limsup. For thin $`L`$, enclose it in an open box of arbitrarily small positive volume and use the coarse count. Otherwise discard the null exceptions in the chart calculations, non-Lebesgue points of $`f`$, and points with $`\|H\|>M_0`$, losing less than $`\zeta`$ area by taking $`M_0`$ large.

At retained points with $`H\ge rI`$ take $`G=H`$ and good return scales. On $`2\overline D`$ the scaled graph differs from $`Q`$ by arbitrarily small $`\xi`$, by the expansion. Every scaled subgradient at $`v\in\overline D`$ differs from $`v`$ by at most $`l/2+2\xi/l`$, by the subgradient inequalities at $`v\pm l a`$ for all unit $`a`$ and $`0<l<1/2`$. Make the graph and slope errors strictly smaller than $`\eta^2,\eta`$. Thus all supporting pairs above the tile interior satisfy the open conditions on point and normal from (1), transforming covectors by the transpose of the tile map and normalizing the last component to $`-1`$. Ensure also $`|P f(u)-\int_{\text{base}} f|\le sP`$ at these centers by bounded eccentricity and differentiation. Choose $`\eta`$ for upper coefficient at most $`\pi_d+s`$ in (2); the normalized cost per tile is at most $`(\pi_d+s)V^b`$.

At the remaining retained points use $`G=H+rI`$. The scaled quadratic has operator norm at most one, so for small $`h`$ an open box of volume $`C_d V`$ in physical coordinates covers the graph trace. The coarse cost is at most
$$
 C_d P\big[2r(M_0+1)^{q-1}\big]^\beta
$$
since one eigenvalue of $`H`$ is less than $`r`$. No return condition is used here.

Select finitely many disjoint closed graph tiles of both kinds as in §2. The complement of their relative interiors is compact of area $`O(\zeta)`$. Apply (6) and the coarse count there. The open good pair conditions and open boxes (all normals allowed) now cover every supporting pair $`(x,\nu)`$ of $`L`$, $`|\nu|=1`$. They cover all supporting pairs of every sufficiently close hull, since a convergent sequence of supporting pairs passes to a supporting pair of the limiting hull by uniform convergence of support functions. Choose a strict exposing normal for each vertex and deterministically assign it to an eligible region. The tuple of restricted vertex sets determines the original hull. Each good restriction satisfies (1) and the others are convexly independent. The product of counts suffices with no assignment factor.

Summing, since $`\sum P\le\mathcal H^q(\partial L)`$, the limsup is bounded by
$$
 (\pi_d+s)(\Omega(L)+s\mathcal H^q(\partial L))
 +C_{L} [2r(M_0+1)^{q-1}]^\beta+C_L(\zeta^{1-b}+\zeta).
$$
Choose $`\zeta`$ then $`M_0`$, then $`r,s`$, then the compact family, tolerance, scales, finite selections and neighborhood, all before the mesh limit. This proves the claimed local upper bound.

## 4. Lower in every hull neighborhood

If $`L`$ is thin or $`\Omega(L)=0`$, a finite net in $`L`$ contracted slightly towards an interior point of $`K`$ and rounded to the lattice supplies at least one nearby hull for all sufficiently large $`n`$. Now assume positive mass. Fix the neighborhood. Choose a finite set in the interior of $`L`$ whose hull is strictly within the given tolerance of $`L`$, by contracting a sufficiently fine net. Round these **inner** sites for large $`n`$; their distance to $`\partial L`$ remains at least some $`a>0`$. Their being vertices is unnecessary.

Retain almost all the affine area on Lebesgue and expansion points with $`rI\le H\le M_0 I`$, using suitable cutoffs. Take $`G=H`$ and the same finite disjoint tile selection and integral approximations. No compact returns are needed here. Fix $`0<\sigma<1/4,\ 0<\eta<\sigma/100`$. On twice each base require graph errors below $`\eta^2`$. Within each scaled tile apply
$$
 (v,w)\mapsto ((1-\sigma)v,(1-\sigma)^2w+3\eta^2)
$$
to a set satisfying (1). Use the inverse image of the **actual** lattice under the entire composed map as the input lattice. For each fixed tile the normalized input shape is fixed, and the arbitrary shift is allowed. All resulting sites lie in $`L`$ by the column margin for small $`h`$, at scaled heights $`2\eta^2`$ to $`4\eta^2`$ above $`Q`$, with slope errors below $`\eta`$.

For a resulting point with scaled base $`v`$, a certificate plane $`\ell`$ and any $`y\in\overline D`$, the scaled graph minus $`\ell(y)`$ is at least
$$
 |y-v|^2/2-\eta|y-v|-5\eta^2 .
$$
This is positive on $`\partial D`$ because $`v\in(1-\sigma)D`$. A point of $`L`$ on or below the plane cannot project outside the tile, by intersecting the segment from the certificate point to it with a base boundary column. Inside the tile such a point has $`|y-v|<5\eta`$ and lies vertically within $`6\eta^2 h^2`$ of the physical graph (maximize the negative of the last display). Every nearest boundary point is therefore in the same chart by its buffer, and in the tile interior since its scaled horizontal shift is at most $`6\sqrt{M_0}\eta^2 h`$. These conditions, and $`6\eta^2 h^2<a`$, can be imposed for all eligible tiles before selection. This applies also to the certificate point itself.

It follows that distinct tile regions are disjoint and no point from another tile violates a chosen certificate, since every nearest boundary point would have to belong to two disjoint traces. The rounded inner sites violate none by their depth. Thus every selected tile point remains a strict vertex. Taking the hull with the fixed inner sites gives an injection of tuples into the requested neighborhood, since the tile vertices can be recovered and the hull lies between the inner hull and $`L`$. By (2) at fixed tolerance, the normalized liminf from each tile is at least $`\pi_d (1-\sigma)^q V^b`$, using the extra Jacobian $`(1-\sigma)^{d+1}`$. Multiply counts for finitely many fixed tiles, then let missed mass, integral error and $`\sigma`$ tend to zero. This yields the local lower bound $`\pi_d\Omega(L)`$.

## 5. Conclusion and controls

For any $`L'`$ in the open neighborhood from the upper bound at $`L`$, the lower bound there applied to $`L'`$ implies $`\pi_d\Omega(L')\le\pi_d\Omega(L)+e`$. Positivity proves upper semicontinuity directly. A finite subcover of each closed family by the upper neighborhoods, centered in that family, proves (T1) by Blaschke compactness. The lower bound follows pointwise in every open family. Apply (T1) to the whole space and to the closed sets in (T2). A ball in $`K`$ provides positive mass. The conclusions follow.

For a check at $`d=2`$, the exponent is $`2/3`$, as in [Bárány (1997), Theorems 1–3](https://users.renyi.hu/~barany/cikkek/68.pdf#page=2). His affine perimeter on the smooth disk is the curvature integral by (2.5). For the unit disk wall, his unique maximizer is the disk by rotations and homogeneity. Our maximum is also attained at the disk since the perimeter of every competitor is at most $`2\pi`$ by the projection formula and the integral of a.e. curvature is at most the total turning $`2\pi`$, so Hölder gives $`\Omega\le2\pi`$. Thus the two log counts agree with $`\pi_2=3(\zeta(3)/(4\zeta(2)))^{1/3}`$. Thin planar sets contribute only polynomially many counts. This check is separate from the proof. In all dimensions the lattice-zonotope question concerns another family.

For reproduction, check the $`d+1`$ powers in (4), the expanding conjugation, the factors $`t^{-q}`$ and $`[t(1+9\epsilon)]^{-q}`$ in the two averages, and the positive cross-child gap $`8t^2\epsilon^2`$ at minimum separation. A rational slope $`p`$ for the standard lattice has a nonzero integer vector $`(v,p\cdot v)`$ becoming horizontal of length $`h^{1/d}|v|`$ after $`B_h S_p`$. Thus a requirement of compact returns at every center would fail. Check the inverse gradient argument, residual bound independent of $`M_0`$, and depth of the inner sites for arbitrarily unequal tiles. The proof gives no shrinking tolerance, finite-size error, or tie breaking at a smaller exponent.

**Provenance.** The local comparison and the return argument reconstruct Note [LatticeLocal](LatticeLocal.md) (P1–7), and Note [LatticeGlobal](LatticeGlobal.md) (LP1–7). The geometric estimates reconstruct Note [Boundary](Boundary.md) (B4–7, B9–10), with Note [BoundaryErratum](BoundaryErratum.md). The erratum concerns arbitrary restrictions of continuous witness events. Only finite counts appear here. The null pullback, inner net and upper semicontinuity arguments above avoid extra prerequisites.

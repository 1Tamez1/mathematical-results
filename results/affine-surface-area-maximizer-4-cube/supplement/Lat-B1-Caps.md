# Note Lat-B1. A lower bound on Hausdorff fluctuations from rational lattice layers

## 1. Statements

Let $`K\subset\mathbb R^d`$ be compact and convex with interior, $`d=m+1\ge3`$. Take $`P_n`$ uniform on **all distinct nonempty embedded polytopes** with vertices in $`K\cap n^{-1}(\mathbb Z^d+v_n)`$, with arbitrary shifts $`v_n`$. Keep lower ranks and every placement. The standard lattice takes $`v_n=0`$. Write $`\mathcal M(K)`$ for the maximizers among nonempty compact convex subsets of $`K`$ of the a.e. affine surface area
$`\Omega_d(L)=\int_{\partial L}\kappa^{1/(d+1)}\,dS`$, zero on thin sets. The distance to a family is the infimum of Hausdorff distances to its members.

* **Free boundary.** If $`\mathcal F`$ is any compact subset of $`\mathcal M(K)`$ not containing $`K`$, then for some $`c_0,c_1>0`$ and every sufficiently large $`n`$,
$$
 \Pr\{d_H(P_n,\mathcal F)\le c_0 n^{-2/(d+1)}\}
              \le \exp\{-c_1 n^{(d-1)^2/(d+1)}\}.                         \tag{B1}
$$
In particular take the full maximizing family when $`K`$ does not itself maximize. No geometric regularity of the wall is required here.
* **A flat facet.** If $`d\ge4`$ and $`K`$ is a fixed affine image of a cube or simplex with at least one rational facet normal direction, then with $`\mathcal F=\mathcal M(K)`$ the stronger bound is
$$
 \Pr\{d_H(P_n,\mathcal F)\le c_0 n^{-\lambda}\}
          \le \exp\{-c_1 n^{(d-1)(1-\lambda)}\},\qquad
             \lambda=\frac{d-1}{(d+1)(d-2)} .                            \tag{B2}
$$
For the four-dimensional cube these powers are $`3/10`$ and $`21/10`$. Only a direction proportional to a nonzero integer vector is required. The facet offset may be irrational.

Both bounds are uniform in shifts. They give a lower bound on the scale of the distance, with no matching upper bound asserted. They are compatible with convergence in probability to a deterministic maximizer. In particular neither proves nonuniqueness or failure of ordinary limit-shape selection.

Here is the common local criterion. Choose an inward unit vector $`e`$ in a rational direction. Each candidate $`M\subseteq K`$ in a nonempty family $`\mathcal F`$ has a point $`o_M`$ and coordinates $`o_M+x+ze`$, $`x\in e^\perp\simeq\mathbb R^m`$, with $`M\subseteq\{z\ge0\}`$. For some fixed $`b,H>0`$ assume
$$
 \begin{split}
 &\{|x|\le b,\ 0\le z\le H\}\subseteq K,\qquad
 M\cap\{|x|\le b,\ 0\le z\le H\}=\{|x|\le b,\ u_M(x)\le z\le H\},\\
 &c|x|^p\le u_M(x)\le C|x|^p<H\qquad (|x|\le b),\qquad p>1,\quad c>0.   \tag{B3}
 \end{split}
$$
Use the same $`b,H,c,C,p`$ in this family. Assume that for every sequence $`M_j,\ r_j\downarrow0`$, some subsequence of $`u_{M_j}(r_j X)/r_j^p`$ converges locally uniformly to a convex $`V`$ on $`\mathbb R^m`$, smooth with positive Hessian off 0. No particular limit function or uniqueness of the normalized profile is required. We prove
$$
 \Pr\{d_H(P_n,\mathcal F)\le c_0 n^{-\lambda}\}
 \le \exp\{-c_1 n^{m(1-\lambda)}\},\qquad
        \lambda=(m+1-m/p)^{-1}.                                           \tag{B4}
$$
The condition is unchanged if the family is split into finitely many such families with the same $`p`$ and different rational directions, by taking a union bound. The proof replaces all vertices at heights below a cutoff, leaving every higher vertex intact.

## 2. Two counts within a horizontal layer

Write $`h=m(m-1)/(m+1)`$, $`\rho=m/(m+1)`$. Work in $`\mathbb R^m`$ with any fixed unimodular lattice $`\Lambda`$ at real scale $`N\to\infty`$, and arbitrary translate $`a_N+N^{-1}\Lambda`$. For a smooth compact convex body $`D`$ with positive curvature, $`H_D(\theta)`$ denotes its support function. We use $`\pi_m>0`$ of Note [Lat-T1](Lat-T1-Transfer.md) in dimension $`m`$.

**Upper count.** Suppose each point of a bounded finite set has a strictly exposing unit vector among its own set, and every such chosen point-normal pair lies within $`o(1)`$ of the set of supporting pairs of $`D`$. The log count of the possible sets including empty, divided by $`N^h`$, has limsup at most $`\pi_m\Omega_m(D)`$. The same holds for $`D`$ varying in a compact smooth positive-curvature family, with the corresponding right hand side and an $`o(1)`$ error. This is the upper argument of Note [Lat-T1](Lat-T1-Transfer.md) §3. Its finite open cover of all supporting pairs works on a neighborhood of those pairs. The product of restricted counts uses only the chosen point-normal conditions and strict exposures within the set. It does not require the entire set to approximate $`D`$. The tile calculation there and the coarse count are for arbitrary fixed lattice shape and translates. For uniformity pass to a convergent sequence of $`D`$'s, using convergence of the pairs to the limiting supporting-pair set and continuity of area under smooth positive-curvature convergence. We also use the coarse $`O(N^h)`$ log bound on all convexly independent sets in a fixed bounded box from Note [Lat-T1](Lat-T1-Transfer.md) §1.

**Lower count.** For any $`\epsilon_0>0`$ there is a constant $`B<\infty`$ such that at least
$$
                      \exp\{N^h(\pi_m\Omega_m(D)-\epsilon_0)\}             \tag{B5}
$$
sets are available, each point $`x`$ having a strictly exposing unit vector $`\theta`$ among its set with
$$
        \operatorname{dist}(x,D)\le B N^{-2\rho},\qquad
        |\theta\cdot x-H_D(\theta)|\le B N^{-2\rho}.                      \tag{B6}
$$
These estimates hold uniformly for $`D`$ in a compact family of smooth bodies with positive curvature, using $`C^2`$ convergence in local graph charts. One can include the empty set. There is no requirement that the selected points lie on the inside of $`D`$.

Here are details because a fixed-thickness lower bound would not suffice. It is enough to argue for any sequence of bodies converging in these charts to such a body. Indeed failure of uniformity would give a contradicting sequence with $`B\to\infty`$, $`N\to\infty`$, admitting such a subsequence. Use a finite collection of disjoint compact lower graph pieces of the limit body. On each use orthonormal coordinates $`(y,z)`$, $`z=\phi(y)`$, followed by an affine base change $`\widehat y=G^{1/2}y`$, $`G`$ a nearby value of the original positive Hessian. Write $`g=\sqrt{\det G}`$. Choose the pieces so that, in the new coordinates, the graph Hessian differs from the identity by at most $`\delta^2/(10m)`$ in norm, for small fixed $`\delta>0`$, on a buffer of each piece and eventually for the varying bodies. This can be done with pieces over closed rectangles and missed area as small as desired. For instance partition first by a fine translated cubical grid with null boundary traces inside buffered charts with small Hessian oscillation. Inside each open trace take finitely many closed rectangles in the normalized base with arbitrarily small missed area, shrinking them slightly to separate them. Across distinct pieces the tangent inequalities have a uniform strict gap by positive curvature, compactness and separation.

In one such rectangle, still writing $`\phi`$ for the varying transformed graph, the lattice has fixed shape and scale $`N'=Ng^{-1/m}`$. Choose a compact Borel continuity set of unimodular lattices with invariant probability greater than $`1-\delta`$. By Note [Lat-T1](Lat-T1-Transfer.md) (2), at a sufficiently large **fixed** scale $`M`$, the log count in the unit tangent paraboloid patch, base $`(-1/2,1/2)^{m-1}`$, tolerance $`\delta`$ in slope and $`\delta^2`$ in height, is at least $`M^h(\pi_m-\delta)`$ on that compact set, for every translate. Put
$$
                    l=(M/N')^{m/(m+1)},\qquad M^h=(N')^h l^{m-1}.
$$
Center patches at points $`y`$ of a grid of spacing $`l(1+20\delta)`$ in the rectangle, retaining cubes of side $`l`$ contained there. The site map from the unit patch is
$$
     (Y,Z)\longmapsto
     (y+lY,\ \phi(y)+l\nabla\phi(y)\cdot Y+l^2 Z).
$$
Its inverse gives the child lattice of Note [Lat-T1](Lat-T1-Transfer.md) (4) with shape $`B_l S_{\nabla\phi(y)}\Lambda^0`$ for the fixed normalized initial shape $`\Lambda^0`$. For some grid offset at least a fraction $`1-\delta-o(1)`$ of the rectangle volume divided by the period volume gives usable centers with shape in the chosen compact set. Indeed average over the offset and apply Note [Lat-T1](Lat-T1-Transfer.md) (3) after the change of variables to $`\nabla\phi`$. The pushforward densities converge in $`L^1`$ for varying graphs by uniform positive Hessian, $`C^2`$ convergence and the change of variables theorem. To see the image assertion, points outside the compact limiting gradient image are eventually outside, and points in the image of the interior are eventually in by strict minimization after subtracting the given slope. The limiting image of the rectangle boundary is null. The bounded inverse Jacobians converge pointwise in the interior image by convergence of the inverse points. The fixed limiting density is handled by approximation with simple functions in (3). The lost boundary strip is $`o(1)`$.

Select the patch sets independently at usable centers. Their height errors relative to $`\phi`$ are at most $`2\delta^2 l^2`$, and the errors of the exposing slopes relative to the graph gradients at the sites at most $`2\delta l`$, by the Hessian tolerance. Between sites in distinct cubes of this rectangle at horizontal distance $`s\ge20\delta l`$, the gap above a chosen certificate is at least $`s^2/4-2\delta l s-4\delta^2 l^2>0`$. The gap between pieces persists as well. The same strong convexity estimate against the graph on the buffered piece gives support deficit $`O(l^2)`$, since the minimum of $`s^2/4-2\delta l s-2\delta^2 l^2`$ has that order. The rest of the boundary outside the buffer cannot violate the bound by the strict tangent gap. Returning to the original coordinates and normalizing the exposing vectors changes only the constants, giving (B6). The tuple of patch choices is recoverable by disjointness of the site regions, with positive gaps between cubes and fixed compact piece separation.

The resulting normalized lower coefficient in this rectangle is at least
$$
       \frac{(1-\delta-o(1))(\pi_m-\delta)}{(1+20\delta)^{m-1}}\,
          g^{-h/m}\,|\text{normalized rectangle}|.
$$
The Jacobian for base volume is $`g`$, and $`g^{1-h/m}=(\det G)^{1/(m+1)}`$. Thus the sum approximates $`\pi_m\Omega_m(D)`$ to the desired accuracy by choosing $`\delta`$ and missed area small and then holding the choices fixed before $`N\to\infty`$. This proves (B5)–(B6).

## 3. Reduction to one normalized profile

Suppose (B4) fails, allowing arbitrary shifts. For $`j\to\infty`$, take $`s_j=\delta_j=1/j`$, and choose arbitrarily large $`n=n_j`$, after fixing $`j`$, with the following notation
$$
 t=s_j n^{-\lambda},\qquad r=t^{1/p},\qquad
       L=nt\,D_0,\qquad N=nr\,D_0^{-1/m}.
$$
Here $`D_0=|u|`$ where $`u`$ is the primitive integer vector in direction $`e`$. Coordinates at a center $`o`$ are normalized by $`X=x/r,\ Y=z/t`$. The lattice layers parallel to $`e^\perp`$ have normalized spacing $`1/L`$ in $`Y`$ and a translate of a fixed unimodular lattice at scale $`N`$ in $`X`$. Indeed $`u\cdot\mathbb Z^d=\mathbb Z`$, and its kernel lattice has covolume $`D_0`$ in the hyperplane by completing a basis with an integer vector of dot product one. All offsets are allowed.

Both $`L,N`$ can be taken to tend to infinity, and
$$
  L^2N^{-2\rho}=O(s_j^{\,2(1-\rho/p)})\longrightarrow0,\qquad
  LN^h=D_0^{1-h/m}s_j^{1+h/p}n^{m(1-\lambda)} .                           \tag{B7}
$$
These use $`1-\lambda=\rho(1-\lambda/p)`$. By the failure assumption we can require that the probability of being within $`\delta_j t/2`$ of $`\mathcal F`$ is at least $`\exp(-LN^h/j)`$. Indeed for each $`j`$ the distance coefficient and the positive log-probability coefficient relative to the powers of $`n`$ in (B4) are fixed.

For each such hull choose one witness $`M`$ with distance at most $`\delta_j t`$. Partition by a grid on the centers $`o_M`$ of diameter at most $`\delta_j t`$, at a cost polynomial in $`n`$ for each fixed $`j`$. Partition also by a $`\delta_j`$-net in sup norm on $`\overline B_j`$ for the normalized functions $`u_M(rX)/t`$. This net can be fixed independently of $`n`$ once $`j`$ is fixed, by the growth bound on $`B_{2j}`$ and convexity. Choose $`n`$ sufficiently large that the combined log cost is at most $`LN^h/j`$. Keep a largest class of hulls $`\mathscr P_j`$, of probability at least $`\exp(-2LN^h/j)`$. Use as common center $`o`$ the center of one of its witnesses. After a subsequence all its witnesses in normalized coordinates converge locally to the same epigraph
$$
                     \mathcal E=\{(X,Y):Y\ge V(X)\}
$$
by (B3) and the profile assumption. The shifts of origins among them are $`o(1)`$ in both coordinates. The same holds for all hulls in $`\mathscr P_j`$, since the scaled Hausdorff errors are $`O(\delta_j)`$. Precisely, any converging sequence of their points has limit in $`\mathcal E`$, and each fixed point of $`\mathcal E`$ is approximated by points of any such sequence of hulls. This follows directly by convergence of the graphs and the upper column heights tending to infinity.

There are also uniform bounds for every point in these hulls
$$
            Y\ge-o(1),\qquad |X|\le C'(1+|Y|^{1/p}).                       \tag{B8}
$$
For the unscaled witnesses the estimate $`z\ge c'|x|^p`$ holds throughout with possibly smaller $`c'`$. Near the center use (B3) and the height $`H`$, and outside the disk first contract along a ray toward the center into that disk and then use bounded diameter. The approximation and recentering give (B8).

## 4. A change of levels with strictly larger integrated count

For $`y>0`$ let $`D_y=\{X:V(X)\le y\}`$, $`I(y)=\Omega_m(D_y)`$. These are smooth positively curved level bodies by the profile condition and the unique minimum at 0. In particular $`\nabla V\ne0`$ on their boundaries. They form a compact smooth family over every compact positive interval. Thus $`I`$ is continuous and positive there. Also $`I(y)\to0`$ as $`y\downarrow0`$ by upper semicontinuity of affine area from Note [Lat-T1](Lat-T1-Transfer.md), since $`D_y\to\{0\}`$.

Choose a smooth nonincreasing $`\psi:[0,\infty)\to[0,1]`$, equal to 1 up to $`1/4`$ and zero from $`3/4`$ onwards. For a small fixed $`b_0>0`$ put $`f(a)=a-b_0\psi(a)`$, $`W=f(V)`$. Then $`f'\ge1`$ and $`W`$ has positive Hessian off zero. In fact only on a fixed compact annulus is the Hessian changed, where positivity persists for small $`b_0`$. Near zero $`W=V-b_0`$, so the entire function is convex. The auxiliary epigraph is allowed to reach negative levels. We will insert points only at positive levels. With $`D'_y=\{W\le y\}`$, $`I'(y)=\Omega_m(D'_y)`$ (a new function, no derivative), the gain is
$$
 \int_0^1 I'(y)\,dy-\int_0^1 I(y)\,dy
        = b_0\int_{1/4}^{3/4}(-\psi'(a)) I(a)\,da-\int_0^{b_0}I(a)\,da>0 . \tag{B9}
$$
Indeed $`D'_y=D_{f^{-1}(y)}`$, and the last integral is $`o(b_0)`$. Fix $`b_0`$ giving this strict gain, then choose $`0<\eta<1/8`$ so
$$
                \int_\eta^{1-\eta} I'(y)\,dy > \int_0^1 I(y)\,dy .          \tag{B10}
$$

Delete from each hull in $`\mathscr P_j`$ the **vertices** with $`Y<1`$, keeping the remaining vertex set $`Q`$. For any one $`Q`$, an upper bound on the number of source hulls giving it is
$$
                \exp\big\{LN^h(\pi_m\int_0^1 I(y)\,dy+o(1))\big\}.          \tag{B11}
$$
To see this, on each removed layer at height $`y\in[\xi,1)`$, $`\xi>0`$ fixed, expose every original vertex strictly by a unit vector in the normalized full coordinates. Every subsequential limit of such points and vectors is a supporting pair of $`\mathcal E`$, by local convergence and (B8). Its vector is proportional with positive factor to $`(\nabla V(X),-1)`$ and has nonzero horizontal part. Hence the normalized horizontal components give strict exposing vectors in the layer and the horizontal pairs are $`o(1)`$-close to the supporting pairs of $`D_y`$. The assertion is uniform by compactness, including levels tending to 1. Use the upper count in §2 and sum by Riemann sums with spacing $`1/L`$. On the remaining at most $`(\xi+o(1))L+O(1)`$ removed layers all vertices stay in a fixed bounded horizontal box by (B8). Use the coarse bound there. The hull is recovered from $`Q`$ and the layer sets, including possible empties. Let $`\xi\downarrow0`$ for (B11).

## 5. Counting replacements and preserving all the vertices

For every distinct $`Q`$, insert independent sets from (B5)–(B6) for $`D'_y`$ on every layer of height $`\eta\le y\le1-\eta`$. Use fixed $`\epsilon_0>0`$ much smaller than $`\pi_m`$ times the gap in (B10). The number of tuples per $`Q`$ is at least
$$
        \exp\big\{LN^h(\pi_m\int_\eta^{1-\eta} I'(y)\,dy-\epsilon_0-o(1))\big\}. \tag{B12}
$$
The sites are on the actual input mesh and lie in $`K`$ by (B3), since the common center is a witness center and the new horizontal coordinates are bounded. The sets $`Q`$ are nonempty eventually by local convergence, for instance near $`(0,2)`$.

For a horizontal unit vector $`\theta`$ write $`H(y,\theta)=H_{D'_y}(\theta)`$. For $`y\in[\eta,1-\eta]`$ it has $`H_y>0,\ H_{yy}<0`$ uniformly away from zero in absolute value. Indeed at the unique maximizing point $`X(y,\theta)`$, $`\nabla W(X)=a\theta`$, $`a>0`$. These equations with $`W(X)=y`$ are smooth and nonsingular by the positive Hessian. Differentiating gives $`H_y=1/a`$ and $`D^2W\,X_y=a_y\theta`$, so $`a_y>0`$. Compactness gives the uniform bounds.

For an inserted point at $`y`$ with certificate $`\theta`$, use the full linear functional with coefficients
$$
                              (\theta,-H_y(y,\theta)).
$$
It strictly exposes that point in its own layer. On each other inserted layer $`\widetilde y`$ the gap is at least
$$
         c_2(\widetilde y-y)^2-2 B N^{-2\rho}
                \ \ge\ c_2 L^{-2}-2 B N^{-2\rho}>0
$$
eventually, by (B6), the Taylor inequality for $`H`$, and (B7). The distance part of (B6) gives the upper support estimate in the direction $`\theta`$ for the other layer, irrespective of its chosen certificates. These functionals strictly beat all points of $`Q`$ as well. If a sequence of competing points has $`Y\to\infty`$, (B8), $`p>1`$ and the uniform positive lower bound on $`H_y`$ force their values to tend to $`-\infty`$. Otherwise a limit belongs to $`\mathcal E`$ with height at least 1, hence also to the epigraph of $`W`$. The limiting functional is tangent to the latter at the inserted layer, with limiting value there by (B6). Strict convexity of $`W`$ gives a strict gap at any competing point. Strict convexity follows also along lines through zero, since there is no nontrivial affine interval.

Conversely, retain a strictly exposing unit vector from the old full hull for each kept vertex in $`Q`$. If inserted points could violate one of these strict inequalities, pass to limits of those points and vectors. The limiting nonzero linear functional would be bounded above on $`\mathcal E`$, with supremum at most its value at the limiting inserted point. Its vertical coefficient must be negative since $`\mathcal E`$ projects onto all of $`\mathbb R^m`$ and contains vertical rays. The kept vertices in question then have bounded height by (B8), since their values dominate points approximating $`(0,2)`$. Pass to a limit. The resulting supporting pair of $`\mathcal E`$ is on its graph at height at least 1. There $`V=W`$ on a neighborhood, so this is also a supporting pair of the epigraph of $`W`$. By (B6) the limiting inserted point is in this epigraph and has height at most $`1-\eta`$. Strict convexity contradicts the violation.

Thus every point in the new tuple and in $`Q`$ is a vertex of the new hull. One can recover $`Q`$ by taking the vertices at heights at least 1, and recover the inserted sets layer by layer. This gives an injection over **all** the distinct $`Q`$'s simultaneously, with no counting of exposing vectors. Dividing the source bound (B11) by (B12) gives $`\Pr(\mathscr P_j)\le \exp(-c_3 LN^h)`$ with $`c_3>0`$ fixed, a contradiction. This proves (B4).

## 6. Applications to maximizing bodies

For (B2) fix one rational facet normal and use the barycenter of that facet. Use orthonormal coordinates in the actual wall. The two-sided order is preserved under fixed affine images as in Note [C1](C1-Contacts.md). The unique supporting direction at the contact implies that a short inward normal segment enters the body interior. Uniform height and disk margins then follow by compactness, since a compact disk in that interior persists under Hausdorff convergence. Note [C1](C1-Contacts.md) gives (B3), with uniform graph patches and $`p=m^2/2`$, for all the maximizers in the stated bodies. Note [Lat-R1](Lat-R1-Profiles.md) gives the compactness of the rescaled profiles off zero and the required locally uniform convergence. Inserting $`p=m^2/2`$ in (B4) gives (B2).

For (B1) we justify carefully the common rational directions needed over a compact family. All bodies in $`\mathcal M(K)`$ have interior by positivity of the maximum, and that family is compact by Note [Lat-T1](Lat-T1-Transfer.md). Every $`M\ne K`$ has a nonempty relatively open boundary patch in the interior of $`K`$, by taking a segment from an interior point of $`M`$ to a point of $`\operatorname{int}K\setminus M`$.

Every such patch has a point of positive definite second-order expansion. We recall the argument of Rigidity §1. With an interior origin, the gauge $`P`$ of $`M`$ is convex and comparable to Euclidean norm. Its positive and negative hemisphere charts are $`X(y)=(y,\pm1)/\phi(y)`$, $`\phi(y)=P(y,\pm1)`$, with affine area density $`\phi^{-m}(\det D^2_{\rm ae}\phi)^{1/(m+2)}`$. For the plus sign $`N=(\nabla\phi,\phi-y\cdot\nabla\phi)`$ satisfies $`N\cdot X=1`$ and annihilates the tangent. The ordinary surface density is $`|N|\phi^{-m-1}`$, and the second form is $`D^2\phi/(\phi|N|)`$ at expansion points, giving the formula. The minus chart follows by reflection. The equator is null by the Lipschitz radial map. Replace $`P`$ by $`P+t|\cdot|`$ for $`t>0`$, an inner competitor. The weight $`\phi^{-m}`$ decreases by a relative $`O(t)`$ uniformly. The determinant power never decreases, and where the original Hessian is singular it gains at least $`t^{m/(m+2)}(\det D^2|(y,1)|)^{1/(m+2)}`$. A positive-measure singular set in a bounded subchart would contradict maximality as $`t\downarrow0`$. Thus the given patch contains such a positive point. A positive expansion implies unique contact with the supporting plane, since a second contact gives a straight interval in that plane.

In coordinates tangent at this point the local lower graph has two-sided quadratic bounds, zero value and zero gradient at the center. One can use the tangent coordinates because the normal is unique and the graph representation is transverse. More explicitly the projection of the gauge chart onto the tangent plane has invertible derivative there and the second-order normal expansion is positive definite in these coordinates. The point projects into the interior of the body's projection, since a projection boundary point would supply another supporting direction. The graph in a small disk is free of the wall and separated from the upper graph. It admits the nonnegative replacement comparison of Note [Lat-R1](Lat-R1-Profiles.md) by choosing a small disk, or first mixing any compactly supported convex variation with the graph at small weight and using concavity of graph area. Note [Lat-R1](Lat-R1-Profiles.md) with $`p=2`$ gives smooth positive Hessian on a punctured patch. In particular there is a smaller smooth elliptic patch entirely in the interior of $`K`$. Its normals contain an open set by the positive second form. Choose one proportional to a primitive integer vector and use its inward sign as $`e`$.

We detail uniformity over nearby maximizing bodies, to avoid assuming stability of positive curvature under Hausdorff convergence alone. Let $`M_j\to M`$ be maximizing bodies. In the chosen coordinates around the smooth point with inward direction $`e`$, the lower graphs $`g_j`$ on a fixed disk converge locally uniformly to $`g`$ for $`M`$, after reducing the disk. In fact around the selected point a small cylinder lies in $`\operatorname{int}K`$, and a horizontal disk above the graph lies in $`\operatorname{int}M`$, hence eventually in $`\operatorname{int}M_j`$. Interior points persist by support-function convergence. Compactness excludes limits below $`g`$, and the bounded convex graphs are equi-Lipschitz on smaller disks, giving the assertion. The graphs are locally affine maximal without a sign condition by the small-weight comparison. Work within a disk on which $`g`$ is smooth with positive Hessian.

For clarity we give the estimates yielding a uniform $`C^2`$ neighborhood. Use the same smooth approximation and section argument as Note [Lat-R1](Lat-R1-Profiles.md) §§2–4, here with zero forcing and no inner excluded ball. On a smaller disk the functions $`g_j`$ are approximable uniformly by smooth strictly convex homogeneous-equation solutions on that disk by TW Theorem 6.1, by using their own data on a slightly larger ball. For any compactly interior disk, take smooth approximants sufficiently close that they converge uniformly to the same $`g`$ as $`j\to\infty`$. Their gradients converge locally uniformly to $`\nabla g`$, by convexity and differentiability of $`g`$. At points of the interior disk, primal sections with small fixed height are inside the approximation domain by the uniform tangent gap of $`g`$. For dual sections take the Legendre maximum over a closed intermediate disk. Slopes in a fixed small neighborhood of the image of the interior disk under $`\nabla g`$ have optimizing points away from the boundary by the same strict gap. The dual sections at the corresponding gradient points stay inside that neighborhood for a sufficiently small fixed height. Indeed at a point $`x`$ of the interior disk test the Legendre maximum at $`x+\delta w`$, where $`w`$ points along the slope difference from $`\nabla g(x)`$. This gives a deficit above the dual support at least $`\delta |p-\nabla g(x)|-C\delta^2-o(1)`$, uniformly for small fixed $`\delta>0`$. Gradients on all these sections are bounded. The two applications of Note [Lat-R1](Lat-R1-Profiles.md) (R4) give (R5) uniformly on the interior disk. These conclusions hold for every sufficiently close approximant for all large $`j`$, so the bounds pass to $`g_j`$ in full Monge–Ampère measure by taking the approximation limit for each $`j`$. On a still smaller disk the same primal sections stay inside the determinant bounds. Caffarelli localization, then TW Theorems 6.2 and 4.2 as in Note [Lat-R1](Lat-R1-Profiles.md) §4, give smoothness, uniform positive Hessian and $`C^{4,\alpha}`$ control on smaller disks, using strict convexity of $`g`$ and $`g_j`$ for the common modulus. In particular $`g_j\to g`$ there in $`C^2`$.

Since the original smooth point is the unique support point for this direction, the support points of $`M_j`$ lie in these disks for large $`j`$. Positive Hessian gives a unique point $`o_{M_j}`$, with gradient zero. Translating to that point gives (B3) with $`p=2`$ and uniform constants, and the scaled limiting profiles are positive quadratic forms by the uniform derivative bounds. This sequential argument gives a neighborhood of $`M`$ in the maximizing family with common data, since a failure of any fixed relaxed bounds on sufficiently small fixed disks would give a contradicting sequence. Cover $`\mathcal F`$ by finitely many such neighborhoods and apply (B4) with $`p=2`$. This proves (B1).

## 7. Dependencies and checks

* Note [Lat-T1](Lat-T1-Transfer.md), §1 (2)–(4), coarse count, §3 finite open supporting-pair covers, and upper semicontinuity. Its equation (3) is used with Borel continuity sets. We require only fixed lattice shapes and arbitrary translations. A fixed-scale global neighborhood lower bound alone does not give (B6).
* Note [Lat-R1](Lat-R1-Profiles.md), including (R4)–(R5) and the interior estimates in §§3–4. As there, TW means [Trudinger and Wang, The affine Plateau problem](https://arxiv.org/pdf/math/0405541v1) and the localization input is [De Philippis and Figalli, Prop. 2.17](https://people.math.ethz.ch/~afigalli/lecture-notes-pdf/The-Monge-Ampere-equation-and-its-link-to-optimal-transportation.pdf#page=17). Note [C1](C1-Contacts.md), (1) and its uniform patches are used for (B2) only.
* The positivity argument in §6 is from Note [Rigidity](Rigidity.md) §1. No varying-lattice theorem is needed here.
* To reproduce the scale test, insert $`p=2`$ and $`p=m^2/2`$ in (B7), then check the signs of both cross-layer comparisons in §5. For $`V(X)=|X|^p`$, $`I(y)=\Omega_m(B_1)y^{h/p}`$, making the discarded term in (B9) of order $`b_0^{1+h/p}`$. Critical shell thickness on the horizontal grid must be small against the **square** of the vertical spacing after normalization. Counting the number of grid sites alone would ignore the convex independence required on each layer. The use of $`m\ge2`$ is essential in the layer argument.

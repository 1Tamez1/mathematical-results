# Note X4. Support tests at zero positive index and an odd Taylor obstruction

## 1. Statements

Let $`K`$ be a cube or regular simplex centered at zero with inradius one, $`d=m+1\ge4`$, $`E`$ its unit facet normals and $`G`$ its orthogonal symmetry group. Use generalized affine area $`\Omega`$, maximum $`A(H)`$ over all compact convex subsets of the wall $`H`$, and stationarity with interior as in Note [J1](J1-Stationary.md) (1). A tie means at least two distinct global maximizers in the same wall. All polytopes below are $`G`$-invariant with interior and contained in $`K`$.

At a stationary $`M`$ put $`p=p_M,\ A_0=\Omega(M)`$. Take the Note [J2](J2-Critical.md) chart with the original planes fixed, $`P(k)=P(k,0),\ M(k)=\{P(k)\le1\},\ V(k)=\Omega(M(k))`$ and $`\ell(P(k)-p)=k`$. Put $`i,j`$ equal to the positive index and nullity on the full energy space, so $`k\in\mathbb R^{i+j}`$.

**X1.** Suppose $`A_0<A(K)`$ and no polytope as above has a tie. Then $`M`$ maximizes uniquely among its own convex subsets, $`i=0,\ j\ge1,\ D^2V(0)=0`$, and $`V(k)>A_0`$ arbitrarily close to zero. Write $`\mathcal B`$ for the nonempty compact set of limits of $`k/|k|`$ along nonzero $`k\to0`$ with $`V(k)\ge A_0`$. For $`z\in D=\mathbb S^m\setminus E`$ define the row $`f(z)`$ and sign sets by
$$
  \psi_b(z)= f(z)b = \left.\frac{d}{dt}\right|_{t=0}h_{M(tb)}(z),
             \qquad D_b=\{z\in D:\psi_b(z)>0\}.
$$
Here $`h`$ denotes support. Every $`G`$-invariant compact convex $`N\subseteq K`$ with $`\Omega(N)>A_0`$ satisfies, for **some** $`b\in\mathcal B`$,
$$
        h_N(z)\ \ge\ \big(\Omega(N)/A_0\big)^{1/\tau} h_M(z)
        \qquad(z\in D_b),\qquad \tau=dm/(m+2).                            \tag{1}
$$
In particular $`\overline{D_b}\cap E=\varnothing`$ for this $`b`$. One may take for $`N`$ any global maximizer in $`K`$.

**X2.** Suppose $`M`$ maximizes uniquely in itself, $`i=0`$ and $`V(k)>A_0`$ arbitrarily close to zero. Assume there is a Hausdorff neighborhood of $`M`$ with no tied polytope of the indicated kind. Define $`\mathcal B,f,D_b`$ as in X1. Put
$$
 a=m^2/2,\quad q=a/(a-1),\quad \rho(z)=\operatorname{dist}(z,E)^q,\quad
 g(z)=f(z)/\rho(z)\quad(z\in D).
$$
Use $`\Phi(t)=t^2`$ for $`m=3`$, $`t^2/(1+\log^+(1/t))`$ for $`m=4`$, $`t^{m/2}`$ for $`m>4`$, with $`\Phi(0)=0`$. Call a finite list $`Z\subset D`$ detecting if it meets $`D_b`$ for every $`b\in\mathcal B`$. For each fixed upper bound on the list length, uniformly for **all** detecting lists of that size or smaller and all sufficiently small $`k`$,
$$
 V(k)-A_0\ \le\ C \sum_{z\in Z}\rho(z)
 \Phi\left(\frac{(h_{M(k)}(z)-h_M(z))_+}{\rho(z)}\right).                  \tag{2}
$$
No lower bound on spacing or distance from $`E`$ is imposed.

**X3.** In the setting of X2 let $`P_r`$ be the first nonzero homogeneous Taylor term of $`V-A_0`$, of degree $`r\ge3`$. If $`\Phi(t^2)=o(t^r)`$, every $`e`$ with $`P_r(e)>0`$ satisfies
$$
         \text{there is a unit } b\in\mathbb R^j
                       \text{ with }\inf_{z\in D_b} g(z)e>0.              \tag{3}
$$
Here $`b`$ need not be in $`\mathcal B`$. Under this small-order condition $`r`$ must be **even**. Equivalently, if $`r`$ is odd then $`r\ge\max(5,m)`$. For $`j=1`$, $`r`$ must be odd, so this lower bound always applies.

In particular a nonzero cubic term at **any** zero-positive-index stationary body of $`K`$ suffices for a polytope with a tie. If that stationary body maximizes uniquely in itself, tied polytopes can then be taken arbitrarily close to it. This is a sufficient condition only. We have no geometric example with such a cubic term.

## 2. Detection and the passage to global competitors

Under X1 the starting properties follow from Note [X3](X3-PolytopeTest.md) X1 and Note [J2](J2-Critical.md) J1–2. In particular a local maximum with lower area would give a tie, and $`i=j=0`$ would give a local maximum. Under X2 the same properties used below are assumed or follow from Note [J2](J2-Critical.md). The derivatives $`u_b=DP(0)b`$ form the full energy kernel, by the splitting of Note [J2](J2-Critical.md) §§2–3 and $`D^2V(0)=0`$. At the support point $`X(z)`$ of $`M`$, the formula for the support derivative is
$$
                 \psi_b(z)=-h_M(z)u_b(X(z)).
$$
By Note [J3](J3-Saddles.md) §3 these functions are real analytic on $`D`$, with both strict signs for each nonzero $`b`$. In particular the evaluations $`f`$ span the row space on each nonempty open subset by analytic continuation. Invariance of all chart members holds by Note [J2](J2-Critical.md). The same holds for global maximizers in $`K`$ by Note [J1](J1-Stationary.md).

We prove the following test. A $`G`$-invariant trial $`N\subseteq K`$ of area strictly above $`A_0`$ must satisfy $`h_N>h_M`$ somewhere on each detecting list. For X2 require in addition that $`N`$ be sufficiently close to $`M`$, with the threshold independent of the list.

Otherwise contract $`N`$ slightly about zero, retaining the strict area gain and making $`h_N<h_M`$ at all listed sites, since $`h_M>0`$. Denote the contracted body by $`N'`$ and set $`H=\operatorname{conv}(M\cup N')`$. It has $`h_H=h_M`$ throughout open neighborhoods of the sites. In $`H`$, $`M`$ is a strict local maximum. In fact, if $`L_l\ne M`$ in $`H`$ approached $`M`$ with area at least $`A_0`$, use $`p_l=p_{L_l}`$ for large $`l`$ and $`k_l=\ell(p_l-p)`$. By Note [J2](J2-Critical.md) (2),
$$
              \|p_l-P(k_l)\|_2^2\le C (V(k_l)-A_0)=o(|k_l|^2)
$$
where $`k_l\ne0`$ by the same strict estimate. After passage to a subsequence,
$`(p_l-p)/|k_l|\to u_b`$ in $`L^2`$ with $`b\in\mathcal B`$. For every normal in the indicated neighborhoods of the sites $`p_l(X(z))\ge p(X(z))=1`$ by feasibility. The radial directions of these points form open patches by Note [J1](J1-Stationary.md) and the positive free curvature. This gives $`u_b\ge0`$ there, contradicting detection and the derivative formula.

On the continuous path $`(1-s)M+sH,\ 0\le s\le1`$, every wall contains $`M`$ and lies in $`H`$. Thus every global optimizer either equals $`M`$ or has distance at least a fixed $`\eta>0`$ from $`M`$. Only the first group occurs at zero and only the second at one. Use the continuous outer approximations by polytopes inside $`K`$ of Note [X3](X3-PolytopeTest.md) §2, by sampling the support on fixed invariant nets. By compactness, upper semicontinuity of $`\Omega`$ and continuity of the maximal value, all optimizers of the approximations for a sufficiently fine net have distance below $`\eta/3`$ or above $`2\eta/3`$, with opposite groups at the endpoints. The closed parameter sets admitting optimizers of distance at most $`\eta/3`$ and at least $`2\eta/3`$ cover the interval, hence intersect. This gives the forbidden global tie. For X2 choose $`N`$ within a quarter of a ball radius on which ties are excluded, then the contraction small and the approximation fine enough to keep the entire family in that ball. This proves the test.

For any such trial, if every $`D_b`$ with $`b\in\mathcal B`$ met $`\{h_N\le h_M\}`$, those sites would give an open cover of $`\mathcal B`$ by the strict evaluation signs, and a finite subcover would violate the test. Thus some $`D_b`$ is contained in $`\{h_N>h_M\}`$. For X1 apply this to $`sN`$ as $`s`$ decreases to $`(A_0/\Omega(N))^{1/\tau}`$ from above, using homogeneity. Pass to a limiting $`b\in\mathcal B`$, observing that each positive evaluation at the limit is eventually positive. This proves (1), and the closure assertion follows from $`h_M=1`$ and $`h_N\le1`$ at $`E`$.

## 3. Uniform support expansion

We record
$$
 g\ \text{extends continuously by zero to }E,\qquad
           h_{M(k)}(z)-h_M(z)=f(z)k+O(\rho(z)|k|^2).                     \tag{4}
$$
For $`n\in E,\ x\perp n,\ R=|x|`$ use the analytic expansion of Note [J2](J2-Critical.md) §3 and Note [X2](X2-Facets.md) (4),
$$
   P(k)(n+x)=1+C(k)R^a+R^{a+1/2}U_{k,n}(-\log R,x/R).
$$
The scalar coefficient is common by the group, and parameter derivatives up to order two of the remainder have uniform bounded derivatives in cylinder coordinates through order two by Sobolev embedding. At the fixed wall the pressure per point is $`c(k)=c_* C(k)^{-2/(m+2)}`$ by Note [J2](J2-Critical.md) (6) and Note [M1](M1-Moving.md) (2), since $`R_n=C(k)^{1/a}I`$ there. Test Note [J2](J2-Critical.md) (6) with $`P(k)`$ itself to get
$$
               |E|c(k)=\tau V(k)+\nabla V(k)\cdot\ell(P(k)).
$$
Since $`\nabla V(0)=0,\ D^2V(0)=0`$, this gives $`DC(0)=0`$.

In the normal chart $`n+y`$, $`y\perp n`$, write $`y=R^{a-1}\theta`$ with $`|\theta|=1`$ and now use $`R`$ as the corresponding radial scale. For $`R`$ small the maximizing ray is in the radial chart uniformly by uniqueness at the pole. There $`h_{M(k)}(n+y)-1`$, divided by $`R^a`$, is the maximum over $`x=R s`$ of
$$
     \frac{\theta\cdot s-R^{-a}(P(k)(n+R s)-1)}{P(k)(n+R s)} .
$$
The maximum occurs in a fixed buffered annulus $`c\le |s|\le C`$, by the two-sided order $`|x|^a`$ and a positive test on a short ray parallel to $`\theta`$. The functions converge there in $`C^2`$ uniformly to the corresponding $`\theta\cdot s-C(k)|s|^a`$ in the sense of a uniformly vanishing difference. Their maximizing Hessians are uniformly negative definite. Parameter derivatives to second order are bounded there, including the first mixed derivatives in $`s,k`$. Thus the maximum has bounded second parameter derivatives by implicit differentiation. Its first derivative at zero tends uniformly to zero as $`R\downarrow0`$ by $`DC(0)=0`$. Homogeneity and $`R^a\asymp\rho(z)`$ for $`z=(n+y)/|n+y|`$ give (4). The estimates on the remaining compact free set follow directly from the positive curvature and the maximum formula.

## 4. Correcting finitely many inequalities at fixed moments

Put $`h_k=h_{M(k)}`$. Enlarge $`Z`$ by the group orbits, increasing its length by at most $`|G|`$ as a factor. We construct a $`G`$-invariant trial with the original $`k`$ moments satisfying all the planes with normals in this enlarged list and offsets $`h_M`$. It lies in $`K`$, approaches $`M`$ uniformly as $`k\to0`$, and loses at most the right side of (2) compared to $`V(k)`$. The test in §2 will then give (2).

For a listed site with $`h_k(z)>h_M(z)`$ put $`s_z=(h_k(z)-h_M(z))/\rho(z)`$, which is $`O(|k|)`$ by (4). The tangent inequality $`P(k)(X)\ge z\cdot X/h_k(z)`$ is to be strengthened by multiplying the linear function by $`h_k(z)/h_M(z)`$. In bounded radial charts the extra height needed is at most $`C\rho(z)s_z`$. Work at scale $`R=1`$ in the buffered free core and at the scale of §3 near a pole. The radial tangency site $`x_*`$ then has size comparable to $`R`$ near the pole. The gap above the actual tangent there, in the unscaled coordinates of the pole chart, is at least
$$
             c (|x|+|x_*|)^{a-2}|x-x_*|^2
$$
by integrating the Hessian as in Note [X2](X2-Facets.md) §5. It follows that only $`|x-x_*|\le L R\sqrt{s_z}`$ can require correction. The same holds on the core with $`R=1`$. Away from the indicated charts there is uniform strict separation by uniqueness and compactness, including the limiting pole. The added height needed is bounded by $`B R^a s_z`$.

Thus add at each such site a nonnegative gauge correction $`R^a b_z(x/R)`$ on a buffered annulus or core chart. For $`m\ge4`$ use Note [X2](X2-Facets.md) (9) for **one** site, $`t=s_z`$, supported in that buffer. Its smallness condition holds for all small positive $`s_z`$ since $`\Phi(s_z)/s_z^2\to0`$. For $`m=3`$ use $`B s_z`$ times a fixed smooth cutoff equal to one on the possible sites and a buffer. In all cases $`b_z`$ covers the required height in scaled variables, has sup norm $`O(s_z)`$, arbitrarily small Hessian bound, and
$$
                    \|b_z\|_{H^2}^2\le C\Phi(s_z).
$$
Choose the Hessian threshold depending on the fixed length bound. Extend homogeneously and sum to get $`w`$ vanishing near $`E`$ for each finite list. Then $`P(k)+w`$ is a positive gauge by the normalized Hessian bounds in Note [X2](X2-Facets.md) §§2,5 and solves all the inequalities. The number of overlaps is bounded by the list length, allowing coincidences.

We can correct its moment error on the free core. Let $`L_0`$ bound the enlarged list length. Prepare $`L_0+1`$ pairwise disjoint compact sets in the free radial core, each supporting a smooth bounded right inverse to $`\ell`$ on $`\mathbb R^j`$, with pairwise disjoint open buffers. To see this, the smooth density vector of $`\ell`$ spans $`\mathbb R^j`$ in its values by independence, so choose $`j`$ sites giving a basis. For each of the $`L_0+1`$ copies choose nearby distinct sites preserving the basis, then tiny smooth normalized bumps and invert their moment matrix. Here each compact set may be a union of small patches. One buffer avoids all radial tangency sites of $`M`$ for the enlarged list. On its compact set the $`h_M`$-plane gaps at $`p`$ are uniformly positive by uniqueness and compactness of the graph of the tangency map, including the poles. The original wall also has uniform slack there. These gaps persist for $`P(k)`$ for small $`k`$. Subtract a smooth function $`w_0`$ on this compact set with $`\ell(w_0)=\ell(w)`$, and with $`C^2`$ norm at most
$$
             C|\ell(w)|\le C\|w\|_2
                         \le C\left(\sum_z R_z^a\Phi(s_z)\right)^{1/2},
$$
using $`R_z=R`$ at that site and the scaled $`L^2`$ bound. Sums over corrections omit unviolated sites. Convexity, positivity and all constraints persist. Average the resulting gauges over $`G`$. This preserves the moments by invariance of $`\ell`$, and all inequalities since their list was invariant. Denote the total change from $`P(k)`$ by $`w_*`$.

The linear area term vanishes by Note [J2](J2-Critical.md) (6), since $`\ell(w_*)=0`$ and $`w_*`$ vanishes near the poles. The quadratic remainder is bounded in absolute value by $`C\sum_z R_z^a\Phi(s_z)`$. Indeed the normalized Hessian change is uniformly small everywhere. The chart Taylor bound of Note [X2](X2-Facets.md) §5 for an individual summand $`v`$ at scale $`R`$ integrates
$$
                C R^{a-m}\big(v^2+R^{4-2a}|D^2v|^2\big)
$$
over its patch, at most $`C R^a\|b_z\|_{H^2}^2`$ for the scaled correction. On the core use the corresponding $`R=1`$ estimate also for $`w_0`$. Bound the square of a sum by a fixed constant times the sum of squares. Group rotations obey the same bounds. This proves the claimed loss, since $`R_z^a\asymp\rho(z)`$. The gauges tend uniformly to $`p`$ and the constants are independent of all site locations. This proves X2.

## 5. Small Taylor orders

Assume $`\Phi(t^2)=o(t^r)`$, and let $`P_r(e)>0`$. If (3) fails then, for each $`t>0`$, the normals with $`g(z)e\le t`$ meet $`D_b`$ for **all** unit $`b`$. Indeed $`\inf_{D_b}g e\le0`$ for each of them. There is a sublist of size at most $`2j^2`$ with the same detection property. First take a finite subcover by strict positive evaluations on the unit sphere. Their positive cone is all of the row space by separation, since zero is interior to the convex hull. Express the positive and negative basis rows each by at most $`j`$ nonnegative multiples of evaluations, by eliminating linear dependences. The resulting list suffices. By (4) at $`k=te`$ the normalized positive excess on it is $`O(t^2)`$, so (2) gives $`V(te)-A_0=O(\Phi(t^2))`$, impossible. This proves (3).

We prove a geometric fact about these evaluations. For any nonzero homogeneous polynomial $`P`$ of positive degree there is a unit $`e`$ with $`P(e)\ne0`$ such that
$$
           \inf_{z\in D_b}|g(z)e|=0\qquad\text{for every nonzero }b.      \tag{5}
$$
Only analyticity and both signs of each nontrivial scalar evaluation on the connected $`D`$, positive rescaling from $`f`$ to $`g`$, and continuity of $`g`$ with zero extension at the nonempty set $`E`$ enter.

Let $`C`$ be the cone of vectors $`b`$ for which $`f b\le0`$ on $`D`$ in some neighborhood of the entire zero set of $`g`$ on the sphere. It is convex and contains no line, since simultaneous membership of $`b,-b`$ would give vanishing on a free open set near $`E`$. Any nonzero $`b`$ violating (5) for a fixed $`e`$ belongs to $`C`$ by continuity. Moreover at any free site with $`f(z)e=0`$, such a $`b`$ has $`f b\le0`$ throughout a neighborhood of the site. If $`f(z)b=0`$, it follows that every first derivative of $`f`$ at $`z`$ annihilates $`b`$.

We use two elementary observations.

* For any convex cone $`C'\subseteq C`$ of span dimension $`l`$, some $`l`$ free evaluations detect every nonzero $`b\in C'`$ by at least one strict positive sign. This choice holds on a nonempty open set of $`l`$-tuples. For $`l=0`$ this is vacuous. Otherwise separate zero from the relative interior of $`C'`$ in its span to get a nonzero row $`L`$ on that span nonnegative on $`C'`$. The projected evaluations positively span the whole dual of that space by both signs and compactness. Take finitely many preserving this, then perturb their sites so that every $`l-1`$ projected rows together with $`L`$ are independent. This is possible by analyticity and spanning, since each such determinant is nonzero somewhere on the connected product and positive spanning is open. Express $`L`$ as a nonnegative combination of at most $`l`$ independent rows by eliminating dependences. There must be exactly $`l`$, with strictly positive coefficients. These evaluations work, since if they were all nonpositive at $`b\in C'`$, all must be zero and hence $`b=0`$. The basis expansion with positive coefficients persists under small perturbations.
* For generic $`j-1`$ free evaluations the rows are independent and their common perpendicular direction $`e`$ satisfies $`P(e)\ne0`$. Here generic means on an open dense set. For $`j=1`$ this is immediate. Otherwise take the analytic vector of signed maximal minors. Its direction map to projective space is a submersion on a nonempty open set. In fact for each row, some site derivative lies outside the span of all the rows on an open dense set of tuples. The associated determinant condition is attainable since at some site $`f`$ and one of its derivatives are independent (otherwise the projective direction is locally constant wherever $`f\ne0`$), and these two rows can be completed using evaluations by spanning. Analyticity gives density, simultaneously for all rows, using local coordinates or the squared norm of the determinant differential in each site. At such a tuple, differentiating the orthogonality equations while varying just one site gives arbitrary variation of that one row pairing with the tangent variation of the unit $`e`$, all other pairings zero. This proves submersion. The polynomial evaluated on the vector of minors is thus nonzero somewhere, proving the generic assertion by analyticity.

If $`\dim\operatorname{span}C<j`$, choose the detecting evaluations by the first observation, filling out to $`j-1`$ with arbitrary other sites, and impose the second observation in this open set of choices. The resulting $`e`$ works by the neighborhood property of any violator.

Suppose now $`C`$ spans the whole space. The normalized evaluations $`f/|f|`$ can be joined in their closure by continuous paths. Indeed join their sites in $`D`$ by finitely many real analytic arcs extending slightly past their endpoints, with intermediate vertices chosen off the common zeros. This is possible by using overlapping coordinate balls and line segments in the charts, since the nonzero sites are dense. On each arc the common zeros are finite. At each such zero the first nonzero vector Taylor coefficient has even order, since the scalar products with $`j`$ independent members of $`C`$ are nonpositive on both sides. Thus the normalized direction extends continuously through it. This already rules out the full-span case for $`j=1`$, by both signs.

For $`j\ge2`$ choose a basis $`w_i=f(z_i)`$, $`1\le i\le j`$, and another evaluation $`v_0`$ in the interior of the cone generated by $`-w_i`$. For existence take any nonzero $`v_0`$, then a finite positively spanning list in general position relative to $`-v_0`$ and expand $`-v_0`$ exactly as in the first observation. These are open conditions on the basis sites. Perturb them so that for **every** subset of $`j-1`$ basis sites the second observation holds and each of its rows admits a site derivative outside that subset's span. In particular for every smaller nonempty subset $`I`$ its rows and derivatives span dimension at least $`|I|+1`$, and $`P`$ is nonzero somewhere on the perpendicular space to those rows.

Take a path as above from $`v_0/|v_0|`$ to $`w_1/|w_1|`$. At the boundary of the negative basis cone it has a value
$$
          v=-\sum_{i\in I}\alpha_i w_i,\qquad
                  \alpha_i>0,\quad 1\le |I|\le j-1.
$$
We allow any such boundary face, including one of lower dimension. For any unit $`e`$ perpendicular to the rows in $`I`$, a violator of (5) would have $`w_i b\le0`$ there and $`v b\le0`$. The last follows by approximating $`v`$ by normalized evaluations, since $`|g|`$ is bounded and $`ve=0`$. Thus every $`w_i b=0`$ for $`i\in I`$, and the derivatives at these sites also annihilate $`b`$. Such violators lie in the cone $`C'`$ obtained by intersecting $`C`$ with those row and derivative kernels, of span dimension at most $`j-|I|-1`$.

Use the first observation on this cone and fill out the sites of $`I`$ to $`j-1`$ sites, detecting every nonzero member of $`C'`$ by the added sites. In the nonempty open set of choices for the added sites we can impose independence of all $`j-1`$ rows and $`P(e)\ne0`$. Indeed the signed-minor polynomial with the $`I`$ sites fixed is nonzero somewhere by completing with the original basis sites, so its nonvanishing is dense. This also covers an empty list of added sites. The resulting perpendicular $`e`$ rules out every violator, proving (5).

Apply (5) to $`P_r`$. If $`r`$ is odd, one of $`e,-e`$ has $`P_r>0`$, contradicting (3). For odd $`r\ge3`$, failure of the small-order hypothesis is precisely $`r\ge\max(5,m)`$ by the three definitions of $`\Phi`$. When $`j=1`$, an even first term would either give a local maximum or two components of the strict upper set accumulating at zero, excluded by the hypotheses and Note [X3](X3-PolytopeTest.md) X3. This proves X3 here. Finally, a cubic first term gives strict gain on one ray. If self-uniqueness fails, use Note [X3](X3-PolytopeTest.md) X1 directly. Otherwise X3 here precludes the absence of tied polytopes near $`M`$.

## 6. Inputs and limits

* Note [X3](X3-PolytopeTest.md), X1, X3 and §2 on continuous outer approximations.
* Note [X2](X2-Facets.md), (4), (9) and the correction estimates of §5. We use a single site per bump and boundedly many sites.
* Note [J1](J1-Stationary.md), J1–2 on the original symmetric wall.
* Note [J2](J2-Critical.md), J1–2 and §§2–3 with all plane parameters fixed to zero.
* Note [J3](J3-Saddles.md), §3 sign and analyticity of the support derivative of any full energy kernel vector.
* Note [M1](M1-Moving.md), coefficient in (2) as transferred in Note [J2](J2-Critical.md) (6).

For a boundary check the analytic germ $`V-A_0=k^3`$ in one variable passes the interval contraction test of Note [X3](X3-PolytopeTest.md). It fails the present test because every one sign domain approaches a zero. At an odd degree $`r=m>4`$, the correction cost at normalized excess $`t^2`$ has order $`t^r`$ and the contradiction in §5 no longer follows. These are checks on the method, with no assertion that either germ occurs geometrically. Neither uniqueness nor a counterexample has been proved by these conditional tests.

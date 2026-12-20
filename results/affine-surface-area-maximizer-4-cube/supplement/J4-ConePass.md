# Note J4. A lower stationary level even for connected maximizer families, and an asymmetric polytope test

## 1. Statements

Put $`m=d-1,\ k=d(d-1)/(d+1),\ d\ge4`$. Take $`K`$ the cube or regular simplex with center zero and inradius one and unit facet normals $`E`$. Consider
$$
           Q=K(z)=\bigcap_{n\in E}\{X:(n+z_n)\cdot X\le1\}
$$
with $`z`$ sufficiently small, including zero. Only the original planes are varied here. For any convex wall $`H`$ with interior, use the Hausdorff space $`\mathcal X(H)`$ of all nonempty compact convex subsets, affine area $`J=\Omega`$ using a.e. generalized curvature and zero on thin sets, $`A(H)=\max_{\mathcal X(H)}J`$, and $`\mathcal M(H)`$ the full family attaining that maximum. Stationarity in $`H`$ means a member with interior and nonpositive limsup of the gain in $`J`$ divided by Hausdorff displacement along distinct converging competitors in $`\mathcal X(H)`$. Write
$$
              \mathcal M=\mathcal M(Q),\qquad A=A(Q).
$$

**J1.** If $`\mathcal M`$ has at least two members, there is a stationary body in $`Q`$ which is **not a local maximum** and has area $`c`$ with
$$
                            2^{1-k}A<c<A .                                  \tag{1}
$$
This holds also for a connected family and $`c`$ can be taken to be the optimal level for contracting the whole maximizing family as in (3) below. In particular if all stationary bodies in $`Q`$ are local maxima, there is a unique stationary body and a unique maximizer. Even a single stationary area value implies both conclusions.

**J2.** Fix an open chamber of the original reflection group and a dense list of unit directions there. There is a fixed finite nonempty set $`U`$ from this list, working for all sufficiently small $`z`$, with the following property. Assume $`\mathcal M`$ has at least two members. For constants $`\delta,C>0`$ and for **every** convex wall $`H`$ sufficiently close to $`Q`$ there exist $`M\in\mathcal M`$ and a parameter $`s\in[0,1]`$ such that
$$
 \begin{split}
   H'&=H\cap\{X:u\cdot X\le(1-s)h_M(u)+s b_u,\ u\in U\},\\
   d_H(H,H')&\ge\delta,\qquad
       |A(H')-A|\le C d_H(H,Q),\qquad
       \operatorname{diam}\mathcal M(H')\ge\delta .                         \tag{2}
 \end{split}
$$
Here $`h_M`$ denotes support, diameter uses Hausdorff distance, and the fixed numbers $`b_u`$ are strictly between $`\max_{M\in\mathcal M} h_M(u)`$ and $`h_Q(u)`$. The constants and allowable neighborhood of $`Q`$ may depend on $`Q`$. A polytopal $`H`$ needs at most $`|U|`$ additional facets. Conversely, if $`\mathcal M`$ is a singleton, no sequence $`H_i\to Q,\ H_i'\subseteq H_i`$ with $`A(H_i')\to A`$ has diameters $`\operatorname{diam}\mathcal M(H_i')`$ bounded away from zero.

**J3.** Under the same multiplicity assumption there are polytopes inside $`Q`$ with **trivial affine automorphism group**, at most $`2(|E|+|U|)+d+2`$ facets, maximum areas strictly below and tending to $`A`$, and pairs of global maximizers separated by a fixed positive distance. These polytopes need not approach $`Q`$. Thus this is a reduction of the search, with no actual tie or inference of uniqueness at $`Q`$.

## 2. A topological property of the parameter set

Use Note [J3](J3-Saddles.md) J1–2. The maximizing family is mapped homeomorphically to a compact subset $`Z`$ of a finite-dimensional Euclidean space by
$$
                              L\longmapsto \ell(p_L) ,
$$
where $`p_L`$ is the gauge at zero, $`\ell`$ the common finite list of moments. The same formula is continuous on a neighborhood of $`\mathcal M`$ in the space of convex bodies, since these maximizers have a common inner ball at zero. In the bounded open parameter region of Note [J3](J3-Saddles.md) (1), $`Z`$ is the zero set of $`V(\cdot,z)-A`$, with $`V`$ real analytic. Indeed its level $`A`$ there consists of maximizers of a feasible family, and every maximizing body is included. This is a real analytic set locally at all of its points. It is also locally an analytic set elsewhere in the ambient space, since it is closed.

By [S. Łojasiewicz, *Triangulation of semi-analytic sets*, Theorem 1, pp. 463–464](https://www.numdam.org/article/ASNSP_1964_3_18_4_449_0.pdf#page=16) take an ambient locally finite triangulation compatible with $`Z`$. This gives a finite subcomplex for $`Z`$ by closedness and compactness. In particular $`Z`$ is a neighborhood retract. After barycentric subdivision the subcomplex is full. On the open set where the sum of barycentric coordinates of its vertices is positive, discard all other coordinates and renormalize. Transport this retraction to the moment space.

If $`Z`$ has more than one point it is **not contractible**. For a finite set this is immediate. Otherwise let $`r\ge1`$ be the highest simplex dimension of the finite subcomplex. By [D. Sullivan, *Combinatorial invariants of analytic spaces*, Corollary 2 and the discussion on pp. 166–168](https://math.stonybrook.edu/~dennis/publications/PDF/DS-pub-0007.pdf#page=2), the link parity for a real analytic set gives a cycle over $`\mathbb F_2`$ by summing the top simplices. More explicitly each $`(r-1)`$-face has an even number of incident $`r`$-simplices. At an interior point of that face a link is the join of the face-direction sphere with the finite set of incident sheets, or just that finite set for $`r=1`$. Its Euler characteristic modulo two is the number of sheets modulo two. Link parity is a local topological invariant here, since the reduced homology of a link gives the shifted local homology at the point. Sullivan gives even Euler characteristic. Hence the sum is a nonzero cycle, and there are no $`(r+1)`$-simplices to bound it. This argument allows lower-dimensional components.

## 3. The level for filling the cone

Assume $`|\mathcal M|>1`$. Use all continuous $`F:\mathcal M\times[0,1]\to\mathcal X(Q)`$ with $`F(M,0)=M`$ and $`F(M,1)`$ independent of $`M`$, and put
$$
                      c=\sup_F\ \inf_{M,s} J(F(M,s)).                      \tag{3}
$$
Such maps have connected image since they factor through the cone. For any neighborhood of $`\mathcal M`$ all sufficiently high superlevels $`\{J\ge A-\epsilon\}`$ lie in it by compactness and upper semicontinuity. In the neighborhood carrying the moment map into the retraction domain of §2 a filling would contract $`Z`$. Thus $`c<A`$.

For the lower bound fix $`M_0\in\mathcal M`$ and use $`(1-s)M+sM_0`$. By Note [MP1](MP1-MountainPass.md) §4 (7) and its proof, with $`D_L=\det(\nabla^2_S h_L+h_L I)_{\rm ac}`$ meaning the determinant of the density matrix and $`\alpha=k/m`$,
$$
 J((1-s)M+sM_0)\ \ge\
   \int\big((1-s)D_M^{1/m}+sD_{M_0}^{1/m}\big)^k\,d\omega
         \ \ge\ ((1-s)^k+s^k)A .
$$
This is uniformly strict in the second comparison on $`1/4\le s\le3/4`$. In fact $`\int D_M^\alpha=A>0,\ \alpha<1`$, and $`\int D_M`$ is bounded by the surface area of $`Q`$ by ordinary surface area monotonicity. Thus for small fixed $`a>0`$ the sets $`\{D_M\ge a\}`$ have a common positive lower measure bound by Hölder. Since $`D_{M_0}>0`$ a.e. by Note [AF3](AF3-FlowStationarity.md) F7, intersection with $`\{D_{M_0}\ge a'\}`$ for small enough $`a'>0`$ retains at least half the lower bound. On this intersection the gain from the scalar $`k`$-power is bounded below by a positive constant, by monotonicity of the gain in both arguments. Outside the central interval the last scalar expression is uniformly above $`2^{1-k}A`$. This proves (1) for the value in (3).

## 4. A deformation on a compact part of a level

Set $`X_c=\{L\in\mathcal X(Q):J(L)\ge c\}`$. Suppose every stationary member at $`c`$ is a local maximum, allowing also that there are none. Let $`D`$ denote all stationary members at $`c`$. It is compact by Note [MP1](MP1-MountainPass.md) M2. It is relatively open in $`X_c`$, since a sufficiently small neighborhood of a local maximum at $`c`$ contains no points above $`c`$, and each point of that neighborhood in $`X_c`$ is itself a local maximum at $`c`$. The entire superlevel has interior bodies since $`c>0`$. Consequently $`C=X_c\setminus D`$ is compact, and contains $`\mathcal M`$.

We record a finite continuous deformation near $`C`$, using the gauge interpolation of Note [MP1](MP1-MountainPass.md) §2 (5) with no volume term. For each $`L\in C`$ take a local chart using a fixed center in an inball of $`L`$. There is a fixed target $`Y`$ close to $`L`$, and a neighborhood $`V`$ of $`L`$, such that for every $`B\in V`$ interpolation of their gauges from $`B`$ towards $`Y`$ gives a feasible continuous motion $`B_t`$ satisfying
$$
                     J(B_t)\ge (1-t)J(B)+t(c+\eta),\quad 0\le t\le1         \tag{4}
$$
with a fixed $`\eta>0`$. Indeed if $`J(L)>c`$ use $`Y=L`$. Otherwise $`L`$ is nonstationary and we can take arbitrarily close $`Y`$ with $`J(Y)>c+4C_0d_H(Y,L)^2`$, for the local interpolation constant $`C_0`$. This uses the positive limsup in the definition. Shrink $`V`$ so $`J(Y)-C_0d_H(Y,B)^2\ge c+\eta`$ throughout. The interpolations are in $`\mathcal X(Q)`$ because the gauges at the common interior point dominate the gauge of $`Q`$.

Choose finitely many of the neighborhoods with smaller open cores still covering $`C`$. Choose continuous cutoffs $`\chi_j`$ equal to one on the cores and supported inside the respective neighborhoods. Take a common positive $`\eta<A-c`$ in (4). In order apply the motion of the $`j`$-th chart for time $`\chi_j(B)`$ at the **current** body $`B`$, keeping bodies outside its support fixed. These maps and the whole partial deformation are continuous, even on $`\mathcal X(Q)`$, and a motion of time zero has no cost. Write $`\Phi`$ for the final map and $`T(B)`$ for the product of $`1-\chi_j`$ at the successive inputs starting at $`B`$. Thus
$$
                   J(\Phi(B))\ge T(B)J(B)+(1-T(B))(c+\eta).               \tag{5}
$$
The continuous function $`T`$ is strictly below one on $`C`$. Otherwise every cutoff along that trajectory is zero, so the body never changed and was missed by every core. Hence $`T\le1-\gamma`$ on a neighborhood of $`C`$ for some $`\gamma>0`$. The whole deformation starting at a maximizer has value at least $`c+\eta`$ by (4).

Take fillings in (3) with infima tending to $`c`$. Their images are eventually in that neighborhood of $`C`$. Indeed take smaller disjoint open neighborhoods of $`C,D`$, the former inside the one just obtained. The union contains all of $`\{J\ge c-\epsilon\}`$ for small enough $`\epsilon>0`$, by compactness and upper semicontinuity. The images are connected and contain $`\mathcal M`$. This also works for empty $`D`$. By (5) the deformed fillings then have infima at least $`c+\gamma\eta/2`$ eventually. Attach at their starting end the deformation of the identity on $`\mathcal M`$ to $`\Phi|_{\mathcal M}`$. The concatenation contradicts (3). This proves the nonlocal-maximum assertion of J1. The unique-stationary consequence uses also Note [MP1](MP1-MountainPass.md) M2, which makes every stationary body global if they are all local maxima. A single stationary value is necessarily $`A`$.

## 5. Ties with a fixed list of additional normals

Choose $`U`$ from Note [J3](J3-Saddles.md) J2. At $`z=0`$ the supports of the maximizing bodies are strictly below $`h_K(u)`$ for every $`u\in U`$, uniformly by compactness, since Note [J1](J1-Stationary.md) gives precisely the facet-center contacts with their unique facet normals. Also for any fixed $`n\in E`$ the point $`n`$ lies strictly below all the supporting planes of these bodies in directions $`u\in U`$, uniformly by uniqueness of the normal at $`n`$. Both gaps persist for small $`z`$, with $`n`$ replaced in the second assertion by $`x_z=n/(1+z_n\cdot n)`$, a relative interior point of the corresponding facet of $`Q`$. Indeed cluster limits of maximizing bodies are maximizing bodies at the limit wall by compactness, upper semicontinuity and the continuity of the maximum. The latter follows from monotonicity and homogeneity using the inner and outer dilation sandwiches at an interior origin. We may therefore choose the offsets $`b_u`$ as stated and retain an open ball about $`x_z`$ strictly below all these new constraints, for all $`M,s`$.

Fix $`Q`$. For all $`H`$ close to $`Q`$ and $`(M,s)\in\mathcal M\times[0,1]`$ let $`H'(M,s)`$ be the wall in (2). It has a common inner ball and varies continuously with the data, by dilation sandwiches on $`H`$ and the uniformly positive offsets. For every choice of parameters it satisfies
$$
             d_H(H,H'(M,s))\ge c_0,\qquad
                   |A(H'(M,s))-A|\le C d_H(H,Q) .                          \tag{6}
$$
Indeed $`h_H(u)>b_u+c_0`$ for small enough $`c_0>0`$. Also $`H'(M,s)`$ contains $`(1-C' d_H(H,Q))M`$ and lies in $`(1+C' d_H(H,Q))Q`$. Thus every optimizer in every such wall approaches $`\mathcal M`$ uniformly as $`H\to Q`$, by compactness. At $`s=0`$ every optimizer approaches the specified $`M`$, uniformly in $`M`$. Otherwise take converging subsequences with limits $`M_*`$ for the targets and $`N_*\in\mathcal M`$ for the optimizers. The inequalities at the sampled directions give $`h_{N_*}\le h_{M_*}`$ on $`U`$, hence $`N_*=M_*`$ by Note [J3](J3-Saddles.md) (2).

If the asserted diameter bound in J2 fails, there are $`H_i\to Q`$ such that the diameters of the maximizing families in $`H_i'(M,s)`$ tend uniformly to zero. For large $`i`$ all these maximizers have a common inner ball at zero. Let $`F_i(M,s)`$ be their nonempty compact sets of moment vectors $`\ell(p_L)`$ in §2. The diameters tend uniformly to zero, all the sets approach $`Z`$ in the sense of uniform distance of every member to $`Z`$, and at $`s=0`$ every member is uniformly close to $`\ell(p_M)`$. At $`s=1`$ the set is independent of $`M`$. Each $`F_i`$ is upper semicontinuous by compactness, wall continuity and upper semicontinuity of area, as above.

For each $`i`$ take a finite open cover of the parameter space by neighborhoods of chosen points on which the set-valued map lies in the $`1/i`$-neighborhood of its value at the chosen point. With a subordinate partition of unity form a continuous convex combination of one vector from the value at each chosen point. At each parameter the result is within $`1/i+\sup\operatorname{diam}F_i`$ of **every** vector in the value there, by the triangle inequality. Hence for large $`i`$ the resulting map has image inside the retraction neighborhood of $`Z`$. Prepend at $`s=0`$ straight interpolation from $`\ell(p_M)`$ to its starting value, and append at $`s=1`$ straight interpolation to one fixed element of the common final set. Both stay in that neighborhood by uniform closeness and compactness of $`Z`$. Retract and use the parametrization by $`Z`$ to obtain a contraction of $`Z`$, impossible by §2. Taking the smaller of the resulting diameter lower bound and $`c_0`$ proves (2). If $`\mathcal M`$ is a singleton, the converse follows immediately by compactness and upper semicontinuity applied to any separated sequence of pairs of optimizers under the stated assumptions.

## 6. Eliminating affine symmetries

We spell out the construction, including why the original finite cuts can leave the added distinguishing facets intact. An elementary projective observation will be useful. For $`l\ge d+2,\ d\ge3`$, one can choose $`l`$ normal lines in $`\mathbb R^d`$, by arbitrarily small perturbations of prescribed directions, with the following property. They are distinct, any $`d`$ are independent, and if an invertible linear map takes $`d+2`$ of the lines to lines of this collection, it is scalar.

To prove this choose representative vectors. For any ordered $`d+2`$ distinct indices consider the ratios
$$
                \frac{[T a b][T c e]}{[T a c][T b e]},                    \tag{7}
$$
where $`T`$ lists $`d-2`$ of the indices and $`a,b,c,e`$ are the four remaining ones in any order. Brackets mean determinants with the indicated columns. These are invariant under a common invertible linear map and independent rescalings. Two different ordered tuples cannot agree identically in all the corresponding rational functions. In fact equality identically for one ratio forces matching unordered pairs of numerator index sets, and likewise denominator index sets. To see the first assertion, specialize the vectors so just one specified numerator $`d`$-subset is dependent and every other $`d`$-subset independent. This can be done by first choosing the specified $`d`$ in a hyperplane with every $`d-1`$ independent, then successively choosing the others generically. The cross-multiplied identity forces the other numerator to include this same subset. Apply the argument to both factors and to reciprocals. Hence corresponding ratios would have the same union of indices and the same intersection $`T`$ of their four index sets. This for all choices forces the tuple bijection to fix every $`(d-2)`$-subset, hence every index. Avoid the finitely many proper polynomial exceptional sets together with the vanishing minors. These exclusions are possible in every open product of direction neighborhoods since the conditions are homogeneous in the columns. A linear map fixing $`d+1`$ such lines is scalar by expressing the last in the basis of the others. This proves the observation.

Put $`l=|E|+|U|+d+2`$. For each small $`\epsilon>0`$ start from $`(1-\epsilon)Q`$. Near the point $`(1-\epsilon)x_z`$ of the chosen facet use orthonormal tangential coordinates $`y`$ centered there and outward normal coordinate $`t`$, with $`t\le0`$ on this body. Choose $`l`$ distinct small fixed tangential vectors $`y_j`$ inside a disk whose small thickening remains in the ball protected in §5 and is strictly below all the other original facet constraints. Impose
$$
                    t\le-\epsilon(1+2 y_j\cdot y-|y_j|^2)
                                      \qquad(1\le j\le l).
$$
At $`y=y_j,\ t=-\epsilon(1+|y_j|^2)`$ the $`j`$-th constraint is an equality, the others strict by the squared differences $`\epsilon|y_j-y_i|^2`$, and $`t<0`$. Thus each new plane carries a relatively open patch of a facet inside the protected ball. Perturb its oriented normal by an arbitrarily small amount, keeping the plane through that point, so all these strict inequalities persist and the $`l`$ new normal lines have the property above. The perturbations can be smaller than $`\epsilon^2`$. The resulting polytope $`H`$ lies in $`(1-\epsilon)Q`$ and tends to $`Q`$. Indeed the added inequalities converge to the same original facet constraint, so each fixed strict contraction of $`Q`$ about zero lies inside for all small $`\epsilon`$.

Apply J2 to $`H`$. In the resulting $`H'`$ all $`l`$ facets still have patches inside the protected ball. There are at most $`|E|+|U|`$ other facets. Any affine automorphism permutes the facets and acts by its inverse transpose linear part on normal lines. Thus at least $`d+2`$ of the distinguished facets map to distinguished ones. The linear part is scalar. A negative scalar would send a distinguished outward normal to its opposite, impossible for a map between distinguished facets since these normal lines are distinct and only one orientation per such facet was taken. A positive scalar must be one by volume preservation, and a translation preserving a bounded body is trivial. The facet count follows by addition. Finally $`A(H')\le (1-\epsilon)^k A<A`$, with convergence to $`A`$ and fixed separation by (2). This proves J3.

## 7. Inputs and limits

* Note [J3](J3-Saddles.md), J1–2 for the common analytic coordinates and the finite signed list at small movements of the original planes. Its J3 addresses the lower stationary level for disconnected maximizer families.
* Note [J1](J1-Stationary.md), contact geometry and unique normals at the original wall.
* Note [MP1](MP1-MountainPass.md), M1–2, §§2–4, local gauge interpolation, compact stationary sets and the Minkowski lower estimate. We use zero volume term and no interior stationarity premise of M3.
* Note [AF3](AF3-FlowStationarity.md), F7 giving a.e. positive density of radii at a stationary body.

External topology inputs are linked in §2. The version of Łojasiewicz used is the 1964 *Annali della Scuola Normale Superiore di Pisa* article, PDF. Sullivan is the 1971 *Lecture Notes in Mathematics* 192 article, author-hosted scan. No originality claim is made. J2–3 are implications conditional on genuine global multiplicity, not tests using an arbitrary pair of stationary points as optimal witnesses.

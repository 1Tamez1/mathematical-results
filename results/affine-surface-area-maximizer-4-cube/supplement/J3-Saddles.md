# Note J3. Common coordinates and index restrictions at a merger of affine-area superlevels

## 1. Statements

Use the centered cube or regular simplex $`K`$ of inradius one in dimension $`d=m+1\ge4`$, with unit facet normals $`E`$ and symmetry group $`G`$. For all sufficiently small $`z=(z_n)_{n\in E}`$ put
$$
 K(z)=\bigcap_{n\in E}\{X:(n+z_n)\cdot X\le1\}.
$$
Only the original planes vary. Let $`\mathcal X`$ be the Hausdorff space of nonempty compact convex subsets of $`K(z)`$, $`J=\Omega`$ generalized affine area (zero on thin sets), $`A=\max_{\mathcal X}J`$. Use $`\mathcal S(z)`$ for all stationary bodies, namely those $`M\in\mathcal X`$ with interior satisfying
$$
   \limsup_{L\to M,\ L\ne M}\frac{J(L)-J(M)}{d_H(L,M)}\le0 .
$$
We use the same symbol for $`J`$ in gauge coordinates and write $`p_M`$ for the degree-one gauge about zero when defined. All stationary bodies for these walls have a uniform inner ball about zero. All gauge regularity statements refer to the unit sphere or the punctured ambient space.

**J1.** There is one fixed finite independent list $`\ell`$ of moments given by smooth $`G`$-invariant densities supported away from $`E`$, and a bounded open neighborhood $`B\subset\mathbb R^D`$ of $`\ell(p_{\mathcal S(0)})=\{\ell(p_M):M\in\mathcal S(0)\}`$, with the following property. There is a feasible comparison family $`P(k,z)`$, $`\ell(P(k,z))=k`$, on an open enlargement of $`\overline B`$ and all small $`z`$, with the moving regularity of Note [J2](J2-Critical.md). The function $`V(k,z)=J(P(k,z))`$ is real analytic. We have
$$
  \mathcal S(z)\ \longleftrightarrow\
         \{k\in\overline B:\nabla_k V(k,z)=0\}\subset B,\qquad
                   A=\max_{k\in\overline B} V(k,z).                       \tag{1}
$$
The two maps are $`M\mapsto\ell(p_M)`$ and $`k\mapsto\{P(k,z)\le1\}`$. They are uniformly bi-Lipschitz. On a fixed neighborhood of $`\mathcal S(0)`$ the monotone paths and strict comparison of Note [J2](J2-Critical.md) (1)–(2) hold with these common moments, and local or strict local maxima correspond. Give a stationary member the positive index $`i`$ and nullity $`j`$ of $`D^2_k V`$. These numbers are independent of the comparison chart satisfying those estimates. At $`z=0`$ they agree with the full energy index and nullity of Note [J2](J2-Critical.md), with every nonnegative spectral direction invariant.

**J2.** Fix any open chamber of the original reflection group and any dense list in it. There are finitely many normals $`U`$ from this list and a constant $`\delta>0`$ such that, for every small $`z`$, in both orders of each pair,
$$
       \max_{u\in U}(h_{M'}(u)-h_M(u))\ \ge\ \delta\,d_H(M,M')
              \qquad(M,M'\in\mathcal S(z)).                              \tag{2}
$$
In particular distinct stationary bodies in the same perturbed wall cannot contain one another. The perturbed bodies need not have the original symmetries.

There is also a projection test. Fix any nonempty open patch of $`\mathbb S^{m-1}`$ and a dense list in it. A finite initial piece $`F`$ and constants can be chosen so that for all linear isometric embeddings $`\iota:\mathbb R^m\to\mathbb R^{m+1}`$,
$$
       d_H(M,M')\le C\left(|z-z'|+\max_{u\in F}|h_{M'}(\iota u)-h_M(\iota u)|\right)
                     \quad(M\in\mathcal S(z),\ M'\in\mathcal S(z')).     \tag{2a}
$$
In the same two-wall setting (2) holds with $`C|z-z'|`$ added on the left.

**J3.** Suppose the maximizing family is disconnected. There is a nonmaximal stationary body at a level $`c`$ with
$$
       2^{1-\kappa} A<c<A,\qquad \kappa=d(d-1)/(d+1),                    \tag{3}
$$
which is not a local maximum. At that body either

* $`i=0,\ j\ge1`$, or
* $`i=1`$ and in local analytic coordinates centered there,
$$
         V=c+x^2-|y|^2+\psi(w),\qquad \dim w=j,\qquad
                  \psi(w)\le0,\quad \psi(w)=O(|w|^3).                  \tag{4}
$$

If the maximizing family is connected and has several members, every one has $`i=0,\ j\ge1`$.

More generally assume every stationary body which is not a local maximum has $`i\ge1`$. If the local maxima of positive area have $`N`$ connected components, $`N`$ is finite and at least $`N-1`$ **other connected components of stationary bodies** consist entirely of points of type (4). In particular, if all stationary bodies have $`j=0`$, they are finite in number, at least $`2N-1`$, with at least $`N-1`$ of positive index one. None of these alternatives supplies a second maximizer or asserts uniqueness.

## 2. One choice of moments

For $`M\in\mathcal S(0)`$ use the Hilbert space $`\mathcal E`$ and the form $`Q_M`$ of Note [J2](J2-Critical.md) §2. Use fixed cutoffs and charts for the equivalent energy norms. We can choose a **common** list of independent invariant smooth free densities such that
$$
                -Q_M(v,v)\ge c_0\|v\|_{\mathcal E}^2
                     \quad\text{for every }v\in\ker\ell,\ M\in\mathcal S(0).
                                                                            \tag{5}
$$
Indeed $`M\mapsto Q_M`$ is continuous in the norm of bounded bilinear forms. On the core use $`C^2`$ convergence from Note [J2](J2-Critical.md). On the ends use Note [J1](J1-Stationary.md) (4). With $`A_p=\nabla^2_S p+pI`$, the changes of $`A_p`$ are uniformly small relative to $`r^{m^2/2-2} I`$, where $`r`$ is distance to the nearest contact. The rescaled matrices are uniformly positive definite. In Note [J2](J2-Critical.md) (4) this makes all coefficients converge uniformly after factoring the same powers of $`r`$ as in its §2 energy estimates, which proves the assertion. Thus one may take the union of the local lists from a finite cover, and retain a basis. Enlarging the span preserves (5).

Also arrange that $`\ell`$ separates $`\mathcal S(0)`$. The local lists in Note [J2](J2-Critical.md) already separate pairs in their neighborhoods, so by compactness they suffice for all close pairs. On the remaining compact set of separated pairs every pair is distinguished by some smooth density supported away from $`E`$, which can be averaged over $`G`$ by Note [J1](J1-Stationary.md) invariance. Add finitely many of them by compactness and again retain a basis. All these functionals on $`\mathcal E`$ can be taken independent since test functions on the free core detect the density. A nonempty list may be used also in the single-body case.

At each $`M\in\mathcal S(0)`$ apply the construction of Note [J2](J2-Critical.md) §§2–5 with these moments, using $`k=\ell(P)`$ without subtracting the base moment. We spell out the change of dimension. With $`W=\ker\ell`$, (5) solves the weak equation on $`W`$ after prescribing arbitrary moments. Independence gives surjectivity onto $`\mathbb R^D`$, so the remaining functionals are unique linear combinations of $`\ell`$. This is the isomorphism Note [J2](J2-Critical.md) (5) with dimension $`D`$. Strong inversion and the moving construction require only this isomorphism and sources supported on the core. Choose the moving-coordinate cutoffs disjoint from all these supports. The path proof uses just (5) and the contact estimates. On $`W^{\perp_{Q_M}}`$ the dimension is $`D`$, the positive index and nullity are unchanged from the full space by the orthogonal decomposition with (5), and any additional dimensions are negative. This is precisely the Hessian in the common moments at the base by the argument after Note [J2](J2-Critical.md) (6).

To glue the resulting families, the inverse on the compact image $`C=\ell(p_{\mathcal S(0)})`$ is continuous by separation. Use finitely many small open moment balls covering $`C`$ whose closures are inside larger chart domains, so every point of $`C`$ in each closed ball represents a body in that chart's comparison neighborhood. At $`z=0`$ the chart therefore gives this body there by Note [J2](J2-Critical.md). At a point of $`C`$ in two such closed balls the two chart values agree, and near this point for small $`z`$ they lie in each other's comparison neighborhoods. They have the same moments. Apply the strict comparison of Note [J2](J2-Critical.md) (2) in both directions to get equality. Finiteness and compactness now give agreement on all overlaps within some uniform neighborhood of $`C`$ and for all small $`z`$. Otherwise a sequence of disagreements with parameters tending to $`C\times\{0\}`$ would contradict one of the closed-ball conclusions. Take $`B`$ a sufficiently small neighborhood of $`C`$ with closure inside the resulting open region, shrinking again to leave a buffer.

The chart values on this region stay within their respective comparison neighborhoods, hence are stationary exactly at the critical parameters by Note [J2](J2-Critical.md). Conversely all stationary bodies for small $`z`$ approach $`\mathcal S(0)`$ by Note [J2](J2-Critical.md) §6. A uniform body neighborhood of $`\mathcal S(0)`$ has the claimed comparison, since any limit in $`\mathcal S(0)`$ lies in a valid comparison neighborhood with moment in its open ball. This also ensures that all stationary moments lie in $`B`$ after shrinking the range of $`z`$. The maximum in (1) follows since global maximizers are stationary and all chart members feasible. The uniform bi-Lipschitz estimates follow from the moment and gauge bounds and the $`C^1`$ chart maps in fixed coordinates on the buffered compact domains. For points separated by a fixed positive parameter distance one may simply use the uniform outer bound.

For independence of index and nullity at any fixed small $`z`$, take two such local charts with moment coordinates $`k_1,k_2`$, writing the origin of each coordinate at a common stationary member. Put $`L=D(\ell_2 P_1)(0)`$ and $`H_\alpha=D^2V_\alpha(0)`$, suppressing translations. By Note [J2](J2-Critical.md) (2) along $`P_1(tb)`$, and Taylor expansion using criticality,
$$
       b^T H_1 b+c_1\|DP_1(0)b-DP_2(0)Lb\|_{H^1}^2
                     \le (Lb)^T H_2(Lb).
$$
Since $`DP_1(0)`$ is injective by the moment identity, $`L`$ is injective on any nonnegative subspace for $`H_1`$. It takes positive subspaces to positive ones and nonnegative subspaces to nonnegative ones. Exchanging charts proves equality of $`i`$ and $`i+j`$ and hence of $`j`$.

## 3. Signs and projections

We give details about the limiting infinitesimal test. At an original stationary member let $`p=P(k,0)`$, and let $`v=D_kP(k,0)b`$ for a nonzero $`b\in\ker D^2_k V(k,0)`$. This member may itself be used as the base of the common-moment construction. Indeed the family based there agrees locally with the glued one by the same two strict comparisons. Thus $`v\ne0`$ lies in the full energy kernel by the splitting at that base. It is invariant and analytic off the contacts by the homogeneous linearized free equation at the analytic base, with elliptic principal symbol a nonzero multiple of $`(\xi^T A_p^{-1}\xi)^2`$ as in Note [V1](V1-SelectionAll.md) §2. The support derivative is
$$
           g(u)=-h_M(u)v(X(u)),
$$
where $`X(u)`$ is the unique support point. On $`D_0=\mathbb S^m\setminus E`$ it is analytic. It is nonzero as a function there by the radial parametrization. The formula follows by differentiating the maximum of $`u\cdot\theta/P(k,0)(\theta)`$ over the unit sphere.

Both strict signs occur in each open chamber. Here is why the sign proof of Note [V1](V1-SelectionAll.md) §2 still applies. Write $`H=\nabla^2_S+I`$ in the sense $`Hf=\nabla^2_S f+fI`$, $`B_h=Hh_M,\ a_0=(\det B_h)^{-1/(m+2)}`$. At the original stationary member, $`B_h\asymp r^{q-2} I`$, $`q=m^2/(m^2-2)`$, and $`a_0`$ satisfies $`\operatorname{tr}(B_h^{-1}Ha_0)=0`$ off $`E`$ by Note [J1](J1-Stationary.md). Its derivatives of orders $`j\le2`$ are $`O(r^{\sigma-j})`$ with $`\sigma=m(m-2)/(m^2-2)`$. The gauge variation is $`O(|x|^{m^2/2})`$ with scaled derivatives through order two by the invariant fixed-wall expansion of Note [J2](J2-Critical.md). The contact locations stay at the original $`n`$'s by invariance. Hence $`g`$ has derivatives $`O(r^{q-j})`$ for $`j\le2`$, using the support point at tangential distance of order $`r^{q-1}`$ and its annular bounds from Note [J1](J1-Stationary.md). For compact free variations the mixed support second variation vanishes against $`g`$, since the mixed gauge acceleration is free and $`v`$ belongs to the kernel. These are precisely the inputs of Note [V1](V1-SelectionAll.md) (4)–(5). Testing by a cutoff of $`a_0`$ and transferring $`H`$ there gives
$$
             \int_{D_0} g\,\det B_h\,
                       |B_h^{-1/2}(Ha_0)B_h^{-1/2}|^2=0 .
$$
The integrability and cutoff power there is $`\sigma>0`$. The weight is positive almost everywhere. Indeed $`Ha_0=0`$ identically would imply that $`a_0`$ is linear on the connected free domain by differentiating $`a_0 u+\nabla_S a_0`$, impossible for this positive function on the punctured sphere. Analyticity gives the claim. Invariance now gives the strict signs in each chamber.

Also $`g`$ cannot vanish on an open patch of any great sphere, by the proof of Note [M2](M2-Measurements.md) §2. In more detail, analytic continuation would give vanishing on the free edge normals of that projection since $`m-1\ge2`$. Cut $`v`$ off near the contact rays to obtain $`v_l\to v`$ in energy. For projection direction $`e`$, the fiber displacement $`-v_l/\partial_e p`$ on the original boundary extends smoothly across the free edge by division by the transverse coordinate $`\partial_e p`$. It vanishes near the contacts. The small vertical deformation used in M2 is admissible by the positive free curvature and slack, with second acceleration supported on the free part. Hence its area second derivative equals $`Q_M(v_l,v_l)`$ by free stationarity. Concavity on the two endpoint graphs bounds the sum of the squared Hessians of the two displacements on each fixed compact free subdomain of the open projection by $`C(-Q_M(v_l,v_l))\to0`$. This estimate uses no sign of $`Q_M`$ on other variations. The two limiting displacements are affine and agree at the edge, hence are a single affine function. A contact $`n`$ with $`n\cdot e\ne0`$ has invertible local projection. There a nonzero affine displacement contradicts the zero constant and linear traces of $`v`$. This proves the claimed nonvanishing.

For either measurement assertion, suppose it fails for finite initial pieces of the prescribed list. Take the first $`l`$ sites and walls of size at most $`1/l`$. In (2) with the added term, take $`C=l,\ \delta=1/l`$. A violating pair of positive distance $`d_l`$ has every measured signed difference at most $`d_l/l`$. Since each such difference is bounded below by $`-d_l`$ by the support characterization of Hausdorff distance, violation also implies $`|z-z'|/d_l<(1+1/l)/l`$. In (2a) take $`C=l`$. A violating pair has both $`|z-z'|/d_l`$ and every measured absolute difference divided by $`d_l`$ smaller than $`1/l`$. Thus in either case the normalized wall difference tends to zero. Extract convergent subsequences of the bodies and of the frames when applicable. If the limiting bodies differ, Note [J1](J1-Stationary.md) gives strict signs in the chamber by invariance and nonvanishing on every open hyperplane patch by its coincidence-set bound. This contradicts the tests on the dense lists.

Otherwise both moment parameters approach the same $`k`$. The normalized parameter differences $`(k'-k)/d_l`$ converge along a subsequence to some $`b\ne0`$ by the moment bounds and the $`C^1`$ chart. Subtract the critical equations in (1), divide by $`d_l`$, and use $`|z-z'|/d_l\to0`$ to see $`D^2_k V(k,0)b=0`$. On compact free patches the normalized support differences converge to $`g`$ as above by the positive radii and the implicit function theorem, or by squeezing between evaluations at the two maximizing radial directions. This again contradicts the tests, since the free part of the limiting frame patch is open and dense in the patch. This proves J2.

## 4. Which high paths approach a given stationary component

Fix $`z`$, set $`X_c=\{J\ge c\}`$, $`S_c=\mathcal S(z)\cap\{J=c\}`$ for $`c>0`$. Use Note [MP1](MP1-MountainPass.md) M1–2 and §§2–4 with no volume term. In particular positive superlevels are compact with a uniform inradius on each. For sufficiently close $`L,L'\in X_c`$ we have a feasible path from interpolation of gauges at a common interior center with
$$
  J(L_t)\ge (1-t)J(L)+tJ(L')-C t(1-t)d_H(L,L')^2.                        \tag{6}
$$
Group the bodies in $`\{J>c\}`$ into classes $`U`$ by paths with infimum strictly greater than $`c`$. Each class is connected. Each contains a local maximum. Indeed maximize $`J`$ on the compact closure. The resulting body $`L`$ has value above $`c`$, and every nearby body of value above $`c`$ can be joined to it by (6) with infimum above $`c`$, since the excess at $`L`$ absorbs the quadratic cost. Thus $`L`$ is in this class and is a local maximum. There are finitely many classes. Every such maximum is stationary, and a connected stationary component at a higher level lies in a single class by finite chains and (6), since the area is constant on the component. Use Note [J2](J2-Critical.md) J3 here.

We have the finite closed cover
$$
             X_c=\bigcup_U\overline U\ \cup\ \bigcup_D D,                 \tag{7}
$$
where $`D`$ ranges over the connected components of $`S_c`$. Indeed any point at $`c`$ outside the closures is a local maximum. Each of the sets in the cover is compact connected. If two distinct closures meet, the intersection lies in $`S_c`$. For if $`L`$ in the intersection has $`J(L)>c`$, use (6) as before. If $`J(L)=c`$ and $`L`$ is not stationary, there are arbitrarily close $`Y`$ with $`J(Y)>c+4C d_H(Y,L)^2`$. Fix one such $`Y`$. It joins by (6) to every sufficiently close point of either class with infimum above $`c`$, impossible. A local maximum at $`c`$ belongs to no such closure.

For $`M\in S_c`$ let $`\mathcal U(M)`$ be the set of classes with $`M\in\overline U`$. At a local maximum this set is empty and stays empty on a relative neighborhood in $`S_c`$. At any point of index $`i\ge1`$ it is locally constant on $`S_c`$, has size one or two, and can have size two only in case (4).

To verify this last assertion, split the analytic function of (1) at the point, writing
$$
                    V=c+|x|^2-|y|^2+\psi(w)
$$
with $`\dim x=i,\ \dim w=j,\ \psi=O(|w|^3)`$. Indeed solve its gradient equation in the nondegenerate variables as functions of $`w`$, translate these variables accordingly, and write the remaining quadratic factor by the integral Taylor formula as a symmetric analytic matrix. After a constant linear change its value at the base is a diagonal sign matrix $`S`$. For a nearby matrix $`A_1`$ the analytic square root $`T=(S A_1)^{1/2}`$ near the identity satisfies $`T^T S T=A_1`$ since $`S A_1`$ is self-adjoint for $`S`$. The resulting change of variables is locally invertible. This proves the splitting with a vanishing two-jet in $`w`$.

All nearby stationary bodies at $`c`$ have $`x=y=0,\ \psi(w)=0`$. Every sufficiently close body above $`c`$ joins its chart member at matched moments by a path with infimum above $`c`$ by Note [J2](J2-Critical.md) (1). From there contract $`y`$ to zero. Increase the radius of $`x`$ to a fixed small $`r>0`$, using any direction if $`x=0`$. Choose the initial neighborhood and the $`w`$-ball small enough that $`|\psi|<r^2/2`$ there. Then join $`w`$ to zero at this radius. All these latter paths are in the feasible chart and have minimum above $`c`$. For $`i\ge2`$ the sphere at radius $`r`$ is connected by paths, so there is just one possible class. For $`i=1`$ there are at most two, and the signs join if $`\psi(w)>0`$ arbitrarily close to zero. In that case choose such a $`w`$ in the small ball and traverse the interval $`[-r,r]`$ at that $`w`$ with $`y=0`$. Conversely every nearby stationary point at $`c`$ can be approached by the paths in each of the indicated classes, by giving $`x`$ arbitrarily small nonzero values with the chosen signs, since $`\psi=0`$ at that point. This proves the assertion, including local constancy in the larger space of all competitors.

## 5. Counting mergers

If the maximizing family is disconnected, choose two maximizers on opposite sides of a separation. By Note [MP1](MP1-MountainPass.md) §§3–4 their path value $`c`$, defined as the supremum of infima, satisfies (3). These two bodies are in distinct strict classes $`U`$ but belong to one connected component of $`X_c`$. If any member of $`S_c`$ which is not a local maximum has $`i=0`$, necessarily $`j\ge1`$ since a negative definite reduced Hessian would make it a strict local maximum by (1) and the strict comparison. Otherwise $`\mathcal U(M)`$ is locally constant on all of $`S_c`$, hence constant on each of its components. In the finite cover (7), two distinct class closures can meet only through some $`D`$. The components of the union correspond to the connected components of the finite intersection graph, since the sets are connected and closed. To join the two distinct classes some $`D`$ must meet at least two class closures. Then every point of that $`D`$ has (4). This proves the disconnected case. In the connected nonsingleton case no maximizing member is isolated. The index at a maximum is zero, and an invertible Hessian would isolate the critical point by (1), proving the claim about its nullity.

Now assume positive index at every stationary point which is not a local maximum. Then at each stationary level $`c`$, each $`D`$ in (7) meets zero, one or two class closures. The degree zero components are exactly entire components of local maxima, since a point of positive index has an incident class. Different stationary levels are separated and the stationary family has finitely many components with constant values. In particular the count $`N`$ in the statement is the sum of the numbers $`m_c`$ of degree zero components. A degree two component consists entirely of members of type (4). Let $`s_c`$ count these degree two components. Write $`n(t)`$ for the number of strict path classes above $`t`$. If $`t<c`$ is positive and $`(t,c)`$ contains no stationary level, then
$$
                n(t)=\#\pi_0(X_c)\ \ge\ n(c)+m_c-s_c ,                   \tag{8}
$$
where $`\pi_0`$ denotes connected components here. In fact each strict class above $`t`$ contains a local maximum and so meets $`X_c`$. Each connected component of $`X_c`$ lies in one such class by finite chains and (6). If different components are joined above $`t`$, the two chosen endpoints in $`X_c`$ have path value strictly between $`t`$ and $`c`$ by the connected-set characterization of Note [MP1](MP1-MountainPass.md) M1. Its stationary conclusion gives a contradiction. This proves the equality in (8). For the inequality, in the intersection graph of (7) omit edges between two class closures, since each such edge is already connected through a $`D`$. Start with $`n(c)`$ class vertices. Each degree zero component adds one, each degree one leaves the number unchanged and each degree two can decrease it by at most one.

Above the largest stationary value there are no classes, so $`n(A)=0`$. For sufficiently small positive $`t`$, $`n(t)=1`$ by Note [MP1](MP1-MountainPass.md) (7) joining the local maxima, which have a common positive lower bound for their values by finiteness of stationary levels. Apply (8) successively at the stationary values in decreasing order, taking $`t`$ the next stationary value and finally a small positive one. This gives
$$
                             1\ge N-\sum_c s_c .
$$
When all stationary points have $`j=0`$, they are isolated, hence finite by compactness, and any one that is not a local maximum has $`i\ge1`$. This finishes J3.

## 6. Inputs and limits

* Note [J1](J1-Stationary.md), J1–3, original stationary wall. Note [J2](J2-Critical.md), J1–3 and §§2–6, using the augmented weak inverse on the strictly negative complement with the larger moment list as explained in §2.
* Note [V1](V1-SelectionAll.md), §2, and Note [M2](M2-Measurements.md), §2. Their original statements concern maximizers. Section 3 specifies the inputs in the two proofs for the extension to stationary members.
* Note [MP1](MP1-MountainPass.md), M1–2 and §§2–4 for $`f=0`$. Its interior-stationarity assumption for M3 is unavailable here.

The list lengths and parameter domains in (1)–(2a) are existential. The index test (4) is necessary at the specified mergers, and index one alone need not ensure a merger. In particular neither an analytic critical point nor a high path computation within a restricted family certifies two distinct global maximizers.

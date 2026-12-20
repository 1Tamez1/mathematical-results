# Note J5. Morse relations for affine area on the whole space of convex competitors

## 1. Statements

Put $`m=d-1,\ \kappa=d(d-1)/(d+1),\ d\ge4`$. Take the cube or regular simplex $`K`$ of center zero and inradius one with unit facet normals $`E`$. Consider the compact convex wall with interior
$$
            Q=\bigcap_{n\in E}\{X:(n+z_n)\cdot X\le1\}
$$
with $`z`$ sufficiently small, including zero. Only the original planes vary. Let $`\mathcal X`$ be the Hausdorff space of all nonempty compact convex subsets of $`Q`$, with generalized affine area $`J=\Omega`$ defined by a.e. curvature, zero on thin sets. Use
$$
     A=\max_{\mathcal X}J,\quad X_c=\{J\ge c\},\quad \mathcal M=X_A.
$$
Write $`S_c`$ for the stationary bodies at level $`c>0`$. Stationarity requires interior and nonpositive limsup of the gain of $`J`$ divided by Hausdorff displacement along distinct converging competitors. Use ordinary singular homology over $`\mathbb F_2`$, with Betti numbers $`b_r`$, and a tilde for reduced homology. Call $`c`$ a critical value if $`S_c\ne\varnothing`$.

Use the bounded open moment domain $`B\subset\mathbb R^D`$, analytic function $`V=V(\cdot,z)`$ and correspondence of Note [J3](J3-Saddles.md) (1). For a connected component $`F`$ of $`S_c`$ denote its moment image by $`Z_F`$. Write
$$
 \begin{split}
 Y_c&=\{k\in B: V(k)\ge c\},\\
 C_n(F)&=H_n(Y_c,Y_c\setminus Z_F),\qquad
 C(F;t)=\sum_{n\ge0}\dim C_n(F)t^n.                                      \tag{1}
 \end{split}
$$
Only a neighborhood of $`Z_F`$ matters. Call $`F`$ a component of maxima if **every** member is a local maximum in $`\mathcal X`$, whether or not global. All other components are counted separately, including any with a mixture of types.

**J1.** There are finitely many critical values and stationary components. Every $`X_c,\ c>0`$, has finite-dimensional total homology, and each $`C(F;t)`$ is a polynomial. A sufficiently low positive superlevel is contractible. The inclusion $`X_b\hookrightarrow X_a`$ is a homotopy equivalence if $`0<a<b`$ and $`[a,b)`$ contains no critical value. For a critical $`c`$ and all small $`\epsilon>0`$,
$$
 H_n(X_{c-\epsilon},X_{c+\epsilon})
     \simeq H_n(X_c,X_c\setminus S_c)
     \simeq \bigoplus_{F\subset S_c} C_n(F).                               \tag{2}
$$
The sums here and below are over entire connected components. For a component of maxima $`C_n(F)\simeq H_n(F)`$.

**J2.** There is a polynomial $`R`$ with nonnegative integer coefficients such that
$$
             \sum_F C(F;t)=1+(1+t)R(t).                                   \tag{3}
$$
When all stationary bodies have nullity zero, they are finite, and the left side becomes $`\sum_M t^{i(M)}`$, where $`i`$ counts the positive eigenvalues of $`D^2 V`$ with multiplicity. For the unperturbed wall this is the full energy index. In particular the signed count with weight $`(-1)^{i(M)}`$ is then one.

**J3.** For every $`0<a\le A,\ r\ge0`$,
$$
 \sum_{\substack{c\ge a,\ F\subset S_c\\ F\ {\rm component\ of\ maxima}}}
                 b_r(F)-\mathbf 1_{\{r=0\}}
   \ \le\
 \sum_{\substack{2^{1-\kappa}a<c<A,\ F\subset S_c\\
                         F\ {\rm not\ a\ component\ of\ maxima}}}
                 \dim C_{r+1}(F).                                         \tag{4}
$$
In particular the right side at $`a=A`$ bounds $`\widetilde b_r(\mathcal M)`$. If $`\mathcal M`$ has more than one point and has triangulation dimension $`r`$, there must be a nonzero contribution in degree $`r+1`$ on the right, even for connected $`\mathcal M`$. If all the stationary bodies counted on that side have nullity zero, there must then be one of positive index exactly $`r+1`$. These are necessary tests. No stationary count, nullity computation or instance of multiplicity is assumed available.

## 2. Regular levels and the punctured level

Compactness, upper semicontinuity of $`J`$, positivity at stationary bodies and local interpolation are used as in Note [MP1](MP1-MountainPass.md) with zero volume term. Note [J2](J2-Critical.md) J3 and Note [J3](J3-Saddles.md) J1 give finiteness of the values and components, and compactness of the stationary family. Every $`X_c`$ for $`c>0`$ is compact and contains only bodies with interior when nonempty.

Fix $`0<c<A`$. For any compact $`L\subset X_c\setminus S_c`$, the construction in Note [J4](J4-ConePass.md) §4 gives a continuous deformation of $`\mathcal X`$ from the identity to $`\Phi`$, a continuous $`T:\mathcal X\to[0,1]`$ strictly below one on $`L`$, and $`\eta>0`$ with
$$
         J(\Phi(M))\ \ge\ T(M)J(M)+(1-T(M))(c+\eta).                       \tag{5}
$$
Here the construction is applied only on the indicated compact set for the choice of the finite cover. To recall the details, near each member of $`L`$ interpolate gauges to one fixed feasible target with area exceeding $`c`$ by more than the quadratic error of Note [MP1](MP1-MountainPass.md) (5). Use the member itself when above $`c`$, or a sufficiently close better competitor by nonstationarity at $`c`$. On a small neighborhood a move of time $`s`$ gives area at least $`(1-s)J(M)+s(c+\eta)`$ for a common positive $`\eta`$ after finite selection. Choose continuous cutoffs supported there and one on cores covering $`L`$. Apply in order with each time equal to the cutoff at the current input. The product of the complementary times gives $`T`$. If $`T(M)=1`$ the entire trajectory is constant and thus $`M\notin L`$. All intermediate maps preserve $`X_u`$ for $`0<u\le c+\eta`$ and preserve $`X_c\setminus S_c`$, since a positive move starting at level at least $`c`$ gives a strict excess.

For a regular $`c`$ take $`L=X_c`$. By compactness, upper semicontinuity and (5), some $`\epsilon>0,\ \epsilon<\eta`$, has $`\Phi(X_{c-\epsilon})\subset X_{c+\epsilon}`$. Indeed $`T`$ stays bounded away from one on $`X_{c-\epsilon}`$ for small $`\epsilon`$. Restricting this homotopy gives equivalences by inclusion between all superlevels in the interval. This also holds locally above $`A`$ where the superlevels are empty. Subdivision proves the regular closed band assertion.

For critical $`c<A`$ take $`\epsilon>0`$ small so $`(c,c+\epsilon]`$ is regular. Then
$$
                X_{c+\epsilon}\hookrightarrow X_c\setminus S_c            \tag{6}
$$
induces an isomorphism on homology. A cycle on the right has compact support there. Use that support for $`L`$ in (5) to deform the cycle within the punctured level into $`X_{c+\delta}`$ for some $`0<\delta<\epsilon`$, then use regular comparison. If a cycle on the left bounds on the right, apply the construction to a filling together with the cycle. The deformed filling has a common positive excess, and the cycle homotopy stays above $`c+\delta`$ on decreasing $`\delta`$ if necessary. Thus the original cycle already bounds in $`X_{c+\delta}`$, and regular comparison gives injectivity. This avoids assuming that compact subsets of $`\{J>c\}`$ have a positive minimum excess. At $`c=A`$ both sides of (6) are empty.

## 3. Moving exactly to a critical level

The chart gives a body with gauge $`P(k)=P(k,z)`$, $`\ell(P(k))=k`$, for each moment in $`B`$. On an open neighborhood of $`S_c`$ in $`\mathcal X`$ gauges $`q`$ about zero exist and vary continuously, and the interpolation from $`q`$ to $`P(\ell(q))`$ raises area strictly unless constant by Note [J3](J3-Saddles.md) J1 and Note [J2](J2-Critical.md) (1)–(2). In particular
$$
                  V(\ell(q))\ge J(q).                                     \tag{7}
$$
All stationary bodies there are the indicated chart members. Put $`Z_c=\bigcup_{F\subset S_c}Z_F`$, compact in $`B`$. Take a compact neighborhood $`W`$ of $`Z_c`$ inside $`B`$ given by a finite union of closed balls with interiors covering $`Z_c`$. The compact set $`Y_c\cap W`$ is semianalytic in the ambient space because $`V`$ is analytic near $`W`$. There is a continuous neighborhood retraction $`R_c`$ to it. Indeed apply [Łojasiewicz, *Triangulation of semi-analytic sets*, Theorem 1, pp. 463–464](https://www.numdam.org/article/ASNSP_1964_3_18_4_449_0.pdf#page=16) and use the normalized barycentric coordinates on the full subcomplex after one subdivision as in Note [J4](J4-ConePass.md) §2.

Choose open $`U,U'`$ around $`S_c`$ with $`\overline U\subset U'`$ and $`\overline{U'}`$ in the chart neighborhood above, with moments in $`{\rm int}\,W`$ and in the domain of $`R_c`$. For $`c<A`$ use (5) on $`L=X_c\setminus U`$, omitting the motion when $`L`$ is empty. Then for all small $`\epsilon>0`$
$$
                     \Phi(X_{c-\epsilon})\subset U\cup X_c.                \tag{8}
$$
Otherwise along a violating sequence as $`\epsilon\downarrow0`$ extract a limit $`M\in X_c`$ of the inputs. The bound (5) forces $`T(M)=1`$, hence $`\Phi(M)=M\in U`$, impossible for the outputs. For the identity motion, including $`c=A`$, (8) follows directly from $`X_c\subset U`$.

Choose $`\delta>0`$ small so $`[c-\delta,c)`$ is positive and regular. We give an inverse up to homotopy for $`X_c\hookrightarrow X_{c-\delta}`$. Start on $`X_{c-\epsilon}`$ for $`0<\epsilon<\delta`$ very small. Apply $`\Phi`$, then on $`U'`$ interpolate each current gauge $`q`$ toward $`P(k),\ k=\ell(q)`$, for a continuous cutoff time equal to one on $`\overline U`$ and supported inside $`U'`$. Keep the rest fixed. Finally on $`U`$, where this interpolation has reached $`P(k)`$, move along
$$
                P((1-s)k+sR_c(k)),\qquad 0\le s\le1.                      \tag{9}
$$
Use no final motion elsewhere. This defines a continuous homotopy on the prescribed inputs. In fact (8) and (7) imply that $`R_c(k)=k`$ on the transition boundary in the image of $`\Phi`$, and wherever the post-$`\Phi`$ body in $`U'`$ already has area at least $`c`$. On the remaining inputs $`V(k)\ge c-\epsilon`$. Uniformly for these inputs $`|R_c(k)-k|\to0`$ as $`\epsilon\downarrow0`$, by compactness of the moment range over $`\overline{U'}`$ in $`{\rm int}\,W`$ and continuity. Hence the segments stay in $`B`$ and their $`V`$ values stay at least $`c-\delta`$ for small $`\epsilon`$. The entire homotopy therefore stays in $`X_{c-\delta}`$, terminates in $`X_c`$, and restricts on $`X_c`$ to a homotopy in $`X_c`$.

Write $`f:X_c\to X_{c-\epsilon}`$, $`g:X_{c-\epsilon}\to X_{c-\delta}`$ for inclusion, $`p:X_{c-\epsilon}\to X_c`$ for the final map. We have $`pf\simeq{\rm id}`$ and $`gfp\simeq g`$. Since $`g`$ is a homotopy equivalence by the regular closed band assertion, $`fp\simeq{\rm id}`$ as well. This proves the claimed equivalence just below $`c`$, hence also J1's assertion for any $`[a,b)`$ free of critical values by composition.

## 4. Local groups and the lowest levels

The first isomorphism in (2) follows by inclusions from the intermediate pair $`(X_c,X_{c+\epsilon})`$, using §3 and (6) in the exact homology sequences. For the second, excise down to an open neighborhood of $`S_c`$ in $`X_c`$ given by
$$
           k=\ell(q)\in B_0,\qquad \|q-P(k)\|_\infty<\rho
$$
for a sufficiently small open neighborhood $`B_0`$ of $`Z_c`$ inside $`B`$ and sufficiently small $`\rho>0`$. Here the gauges are taken only for bodies containing the origin in their interior. The neighborhood is within the domain of the strict comparison by continuity and compactness. Interpolation to $`P(k)`$ preserves these bounds, fixes the moments, and is a deformation retraction of pairs to the chart members with $`k\in Y_c\cap B_0`$, punctured at $`Z_c`$ in the lower term. Indeed a body of area at least $`c`$ with $`k\in Z_c`$ must already equal $`P(k)`$ by strict comparison. Excising and separating the finitely many disjoint compact sets $`Z_F`$ gives the claimed sum. Each group in it is computed inside a compact neighborhood of $`Z_F`$ consisting of finitely many closed balls as in §3, missing the other components. The compact superlevel there and $`Z_F`$ are semianalytic, since the intersection of this neighborhood with $`V=c,\ \nabla V=0`$ equals $`Z_F`$. Triangulation gives a finite complex and subcomplex. The complement of the subcomplex retracts onto a finite complex by discarding its vertices and renormalizing after subdivision. The exact sequence proves finite total dimension.

If $`F`$ consists of local maxima, each point has a neighborhood in which every member of $`X_c`$ is another local maximum at that level. By finiteness of the components $`F`$ is open and closed in $`X_c`$. Its summand is $`H_n(F)`$, and contributes that entire space to the cokernel of the map from $`H_n(X_{c+\epsilon})`$ to $`H_n(X_c)`$.

For every $`0<a\le A`$ the inclusion
$$
                X_a\hookrightarrow X_b\quad\text{is nullhomotopic for
                 some } 2^{1-\kappa}a<b<a .                              \tag{10}
$$
Indeed interpolate by Minkowski addition with one fixed global maximizer $`M_0`$. Note [J4](J4-ConePass.md) §3 applies with the first body any $`L\in X_a`$. The lower bound is $`((1-s)^\kappa+s^\kappa)a`$ at parameter $`s`$. The strict gain on $`[1/4,3/4]`$ is uniform for fixed $`a`$, since the determinant density $`D_L`$ of the support radii satisfies $`\int D_L^{\kappa/m}\ge a`$ and $`\int D_L`$ is uniformly bounded. Thus some fixed positive lower threshold for $`D_L`$ holds on sets of uniformly positive measure by Hölder. The density for $`M_0`$ is positive almost everywhere, so a sufficiently small fixed positive threshold for that density retains uniformly positive measure in the intersection. This gives a uniform gain by strict superadditivity of the scalar power with exponent $`\kappa>1`$, exactly as there. Compactness of the remaining parameter intervals gives (10). Below the least stationary area the inclusion in (10) is a homotopy equivalence. Hence $`X_a`$ is contractible there.

## 5. Counting classes

Use decreasing critical values. For each such $`c`$ let $`B_n(c)`$ and $`D_n(c)`$ be the dimensions of the cokernel and kernel, respectively, of
$$
               H_n(X_{c+\epsilon})\longrightarrow H_n(X_c)
$$
for small positive $`\epsilon`$. These numbers are independent of sufficiently small $`\epsilon`$. By (2), finite total homology for $`X_c`$ and all intervening superlevels follows successively from the empty space above $`A`$. Exactness gives
$$
 \sum_{F\subset S_c}\dim C_n(F)=B_n(c)+D_{n-1}(c),
 \qquad
 b_n(X_c)-b_n(X_{c+\epsilon})=B_n(c)-D_n(c)                               \tag{11}
$$
with $`D_{-1}=0`$. The second formula telescopes to the Betti numbers of a point. Hence (3) holds with $`R(t)=\sum_{n,c}D_n(c)t^n`$.

If $`F`$ is a single nondegenerate stationary point, in analytic local coordinates $`V=c+|x|^2-|y|^2`$ with $`\dim x=i`$, by the quadratic splitting of Note [J3](J3-Saddles.md) §4. In a product of small balls retract the superlevel to $`y=0`$, preserving its complement of the critical point since $`x=0`$ in the superlevel forces $`y=0`$. The pair of the $`i`$-ball and that ball punctured at zero has homology of dimension one in degree $`i`$ only, including $`i=0`$. All stationary points of nullity zero are isolated, which proves the nondegenerate assertion by compactness when this holds everywhere.

For (4), the left side is at most $`\sum_{c\ge a} B_r(c)-\mathbf 1_{\{r=0\}}`$ by §4. Telescoping as far as $`X_a`$ gives
$$
          \sum_{c\ge a}D_r(c)+\widetilde b_r(X_a)
$$
for this upper bound. In (10) choose $`b`$ regular, decreasing it slightly if necessary. Since the inclusion $`X_a\to X_b`$ kills all reduced homology, the sum of the kernel dimensions at levels $`b<c<a`$ is at least $`\widetilde b_r(X_a)`$. This follows by composing inclusions across these finitely many levels and using subadditivity of kernel dimension for compositions. In degree zero the kernel dimension is unchanged on passing to reduced groups between nonempty spaces. Now $`D_r(A)=0`$, and (11) in degree $`r+1`$ bounds $`D_r(c)`$ by the sum of $`\dim C_{r+1}(F)`$ over components other than components of maxima, since the latter contribute fully to the cokernel. This proves (4). The nonzero top reduced Betti number of any nonsingleton maximizing set is Note [J4](J4-ConePass.md) §2, using link parity when its dimension is positive.

## 6. Inputs and limits

* Note [J2](J2-Critical.md), J1–3, strict moment paths, finiteness and regularity for small changes of the original planes.
* Note [J3](J3-Saddles.md), J1 and §4, common analytic chart, index and quadratic splitting.
* Note [J4](J4-ConePass.md), §§2–4, topology of the global maximizing family, Minkowski deformation and local motions for compact convex walls with interior.
* Note [MP1](MP1-MountainPass.md), M1–2 and §§2–4, no volume term. No M3 interior premise is used.

For the compatible triangulation in §§3–4 use the cited 1964 article of Łojasiewicz, PDF. We use ordinary singular homology facts including excision and the exact sequence of a pair. The argument does not assume continuity of area on the competitor space or extend the analytic chart to new wall normals.

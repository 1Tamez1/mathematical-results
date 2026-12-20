# Note J6. The index at a stationary point which is not a local maximum

## 1. Statements

Use the compact convex wall
$$
 Q=\bigcap_{n\in E}\{X:(n+z_n)\cdot X\le1\}
$$
of Note [J5](J5-Morse.md), in dimension $`d\ge4`$, where $`E`$ consists of the unit facet normals of the centered unit-inradius cube or regular simplex and $`z`$ is sufficiently small. Put $`\kappa=d(d-1)/(d+1)`$. Use the Hausdorff space $`\mathcal X`$ of all nonempty compact convex subsets of $`Q`$, with generalized affine area $`J=\Omega`$ given by a.e. curvature, zero on thin sets. Use the maximum $`A`$, maximizing family $`\mathcal M`$, superlevels $`X_c=\{J\ge c\}`$, and stationary bodies $`S_c`$ at level $`c>0`$. Stationarity requires interior and nonpositive limsup of the ratio of area gain to Hausdorff displacement along distinct converging competitors. For the analytic moment function $`V=V(\cdot,z)`$ in Note [J3](J3-Saddles.md) J1, let $`i(M)`$ and $`j(M)`$ count the positive and zero eigenvalues of its Hessian at the moment of $`M`$, with multiplicity. At $`z=0`$ these numbers agree with the corresponding indices of the full energy form. Use ordinary mod-two singular homology. Write $`b_r`$ for its Betti numbers.

**J1.** If $`T\subset S_c`$ is **any compact subset** and $`n\ge0`$, then
$$
 H_n(X_c,X_c\setminus T)\ne0
 \quad\Longrightarrow\quad
 \exists M\in T:\qquad i(M)\le n\le i(M)+j(M).                             \tag{1}
$$
No isolation hypothesis on $`T`$ in the critical level is needed.

**J2.** For each connected component $`F`$ of $`S_c`$, use $`C_n(F)=H_n(X_c,X_c\setminus F)`$, isomorphic to Note [J5](J5-Morse.md) (1). Let $`\mathcal D_n(c)`$ consist of those components $`F`$ that contain a point $`M`$ which is **not a local maximum** and satisfies $`i(M)\le n\le i(M)+j(M)`$. Then for all $`0<a\le A,\ r\ge0`$,
$$
 \sum_{\substack{c\ge a,\ F\subset S_c\\
                  \text{every member of }F\text{ is a local maximum}}}
 b_r(F)-\mathbf 1_{\{r=0\}}
 \ \le\
 \sum_{\substack{2^{1-\kappa}a<c<A\\F\in\mathcal D_{r+1}(c)}}
              \dim C_{r+1}(F).                                            \tag{2}
$$
Both sums are over entire connected components. Thus if $`\mathcal M`$ has at least two members and triangulation dimension $`r`$, there is a stationary $`M`$ which is not a local maximum with
$$
            2^{1-\kappa}A<J(M)<A,\qquad
                  i(M)\le r+1\le i(M)+j(M).                               \tag{3}
$$
For example, if $`i+j\le1`$ at every stationary point which is not a local maximum in this open interval, the maximizing set is finite. No such bound on $`i+j`$ is asserted.

Two-sided Morse index tests for homological minimax families are classical. See for instance [Ekeland and Ghoussoub, Theorem 5.1(iii), pp. 232–233 and references there](https://www.ceremade.dauphine.fr/~ekeland/Articles/BullAMS2002.pdf#page=26). That result concerns a smooth Fredholm framework. We prove the localization used here, including the possible occurrence of local maxima in the same component as other stationary points. We use no continuity of affine area on the whole space of competitors.

## 2. A finite-dimensional assertion

Let $`f`$ be real analytic on an open set $`U\subset\mathbb R^D`$, put $`Y=\{x\in U:f(x)\ge c\}`$, and let $`T`$ be a compact subset of $`\{f=c,\ \nabla f=0\}`$. We prove that $`H_n(Y,Y\setminus T)\ne0`$ implies
$$
                i(x)\le n\le i(x)+j(x)\quad\text{at some }x\in T,          \tag{4}
$$
with $`i,j`$ the counts for $`D^2 f`$. The assertion is immediate for $`D=0`$ or $`T`$ empty. Suppose the interval test fails everywhere on $`T`$. The same is true on some open neighborhood $`\mathcal O`$ of $`T`$ relatively compact in $`U`$, since both $`i>n`$ and $`i+j<n`$ are open conditions.

Choose a closed ball $`B_0`$ with $`\overline{\mathcal O}`$ in its interior. In that ball take
$$
                       W=\{x:p(x)\le0\}\subset\mathcal O
$$
for a polynomial $`p`$ negative on $`T`$ and positive off $`\mathcal O`$. Such strict signs follow by uniform polynomial approximation to a continuous separator of the two compact sets. Make a sufficiently small constant shift so zero is a regular value of $`p`$, of its restriction to the smooth part $`\{f=c,\ \nabla f\ne0\}`$ in $`\mathcal O`$, and of its restriction to each open simplex image in an analytic triangulation of the critical level near $`\overline{\mathcal O}`$. In this last condition use [Łojasiewicz, *Triangulation of semi-analytic sets*, Theorem 1(b)–(c), pp. 463–464](https://www.numdam.org/article/ASNSP_1964_3_18_4_449_0.pdf#page=16) on the critical level truncated to a compact neighborhood in $`U`$ consisting of finitely many closed balls. This is a compact semianalytic set. The images of its open simplices are analytic submanifolds, including points. They cover the truncated critical level. All the regular value conditions follow from Sard's theorem, and the zero-dimensional pieces are missed.

Use the smooth compact hypersurface without boundary
$$
    D_0=\{(x,t):x\in B_0,\ p(x)+t^2=0\},\qquad
       \pi(x,t)=x,\qquad g=f\circ\pi .
$$
There are no points over the boundary of $`B_0`$. At every critical point of $`g`$ at $`c`$, the interval test fails. This is immediate off $`t=0`$, where $`\pi`$ is a local diffeomorphism. At $`t=0`$, the image of its differential is $`H=\ker dp(x)`$. By regularity on the noncritical part of $`f=c`$, criticality of $`g`$ forces $`\nabla f(x)=0`$. The tangent space to the simplex image through $`x`$ is in $`\ker D^2 f(x)`$, by differentiating $`\nabla f=0`$ there. It contains a vector transverse to $`H`$ by the choice of $`p`$. Consequently restriction of $`D^2 f(x)`$ to $`H`$ removes exactly one null dimension and keeps all positive and negative dimensions. The Hessian of $`g`$ on $`D_0`$ is the pullback of that form by $`d\pi`$, restoring the one null dimension from the $`t`$-direction. Thus its two counts agree with those at $`x`$.

Suppose now that $`H_n(Y,Y\setminus T)\ne0`$. By excision we may restrict both terms to $`W`$. The projection has a continuous section $`x\mapsto(x,\sqrt{-p(x)})`$, so the group injects into
$$
 H_n(G,G\setminus T'),\qquad G=\{g\ge c\}\subset D_0,\quad T'=\pi^{-1}T .      \tag{5}
$$
Choose a relative cycle $`u`$ representing a nonzero class there. The support $`L`$ of its boundary is compact and disjoint from $`T'`$. Choose a smooth $`0\le\psi\le1`$ on $`D_0`$, equal to one on $`L`$ and zero near $`T'`$. For $`\epsilon>0`$ small, let
$$
      g_\epsilon=g+2\epsilon\psi+\lambda_\epsilon\cdot(x,t)+a_\epsilon       \tag{6}
$$
be Morse, with $`c\pm\epsilon`$ regular and the affine perturbation of $`C^2`$ norm less than $`\epsilon/4`$ on $`D_0`$. Indeed for generic arbitrarily small $`\lambda_\epsilon`$ all critical points are nondegenerate. In local coordinates the derivative in those parameters of the critical equations surjects since the embedding is an immersion. Apply Sard to the projection of the smooth zero set onto the parameters, where a regular value gives invertibility of the Hessian by the tangent equations. There are finitely many critical points by compactness, so one may then choose the constant.

Write $`G_\epsilon^\pm=\{g_\epsilon\ge c\pm\epsilon\}`$. We have $`G\subset G_\epsilon^-`$ and $`L\subset G_\epsilon^+`$. Moreover
$$
                           H_n(G_\epsilon^-,G_\epsilon^+)\ne0               \tag{7}
$$
for all sufficiently small $`\epsilon`$. Indeed $`G`$ is a compact semianalytic set and has a continuous neighborhood retraction $`R`$ by the same triangulation theorem, followed by barycentric subdivision and projection onto the full subcomplex. We have $`G_\epsilon^-\subset\{g\ge c-4\epsilon\}`$, so $`R`$ is defined on $`G_\epsilon^-`$ and approaches the identity uniformly there as $`\epsilon\downarrow0`$, by compactness. Points of $`G_\epsilon^+`$ either already have $`g>c`$, or belong to the support of $`\psi`$, which is a positive distance from $`T'`$ when nonempty. The former are fixed by $`R`$, and the latter stay away from $`T'`$ after retraction for small $`\epsilon`$. Thus $`R`$ is a map of pairs to (5) taking the relative cycle $`u`$ back to itself. This proves (7). The bump in (6) is useful because $`L`$ may pass through other critical points at $`c`$, even local maxima.

By §3, (7) requires a critical point of $`g_\epsilon`$ in the band of positive index exactly $`n`$. Passing to a convergent subsequence as $`\epsilon\downarrow0`$ gives a critical point of $`g`$ at $`c`$ with the interval test, since convergence is $`C^2`$. This contradicts the calculation on the hypersurface and proves (4).

The index interval in the analytic assertion cannot in general be shortened. For $`i,j\ge0`$, on an open product of a ball at zero in $`\mathbb R^i`$ with $`j`$ annuli $`1/2<|w_\ell|<3/2`$ in $`\mathbb R^2`$, use
$$
                   f(x,w)=|x|^2-\sum_{\ell=1}^j(|w_\ell|^2-1)^2 .
$$
At $`c=0`$ the critical torus $`T=\{x=0,\ |w_\ell|=1\ \forall\ell\}`$ has the counts $`i,j`$. The superlevel pair retracts to the product of the torus with the $`i`$-ball pair punctured at zero, by moving each radius linearly to one. Indeed outside $`T`$ in $`Y`$ we have $`x\ne0`$. The product formula over the field gives nonzero relative homology in every degree $`i,\ldots,i+j`$. This is an analytic example only.

## 3. The smooth band argument

Here are details of the Morse fact for (7). For a smooth Morse function $`h`$ on a compact smooth manifold without boundary, write $`H_b=\{h\ge b\}`$. For regular endpoints $`b_0<b_1`$, nonzero $`H_n(H_{b_0},H_{b_1})`$ requires a critical point in the band with positive index $`n`$.

On any closed regular band the ascending vector field $`\nabla h/|\nabla h|^2`$ for a smooth metric carries each level to the next at unit speed in value, so the higher superlevel is a deformation retract of the lower one. Around a critical value $`v`$, use $`v-\delta,v+\delta`$ so there are no other critical values in the closed interval. Put $`P=\{\nabla h=0,h=v\}`$. The same field retracts $`H_v\setminus P`$ to $`H_{v+\delta}`$, keeping the latter fixed, by moving each point below $`v+\delta`$ for time $`v+\delta-h`$. It also retracts $`H_{v-\delta}`$ to $`H_v`$. For the latter, run for time $`v-h`$ at points below $`v`$, taking the endpoint by continuity. Indeed on the lower half band off $`H_v`$,
$$
                 1/|\nabla h|\le C/\sqrt{v-h}.
$$
In coordinates at each Morse point the gradient is bounded below by a positive constant times distance, and $`|v-h|`$ is at most quadratic there. Elsewhere use compactness. Integration gives remaining length at most $`2C\sqrt{v-h}`$, so using a fraction of the required time gives a continuous deformation even at the terminal fraction and at the initial level $`h=v`$.

The exact sequences of pairs now identify the band homology with $`H_n(H_v,H_v\setminus P)`$. By excision the latter splits into the point contributions, each supported in degree equal to its positive index. In the Morse coordinates $`h=v+|x|^2-|y|^2`$ contract $`y`$ to zero within the superlevel in a product of small balls. This preserves the punctured superlevel since $`x=0`$ there is impossible. The resulting ball pair gives the claim, including index zero. The smooth splitting follows also by writing the Taylor integral remainder as the variable quadratic matrix near its invertible value and using the smooth square root near the identity as in Note [J3](J3-Saddles.md) §4. Subdivide the entire band at regular values. Exactness for triples shows that vanishing in degree $`n`$ on all pieces implies vanishing in that degree on the whole band. This proves the fact.

## 4. Localizing the connecting image

Use the analytic moment domain $`B`$, moment list $`\ell`$, gauge family $`P(k,z)`$, and $`Y_c=\{k\in B:V(k,z)\ge c\}`$ of Note [J3](J3-Saddles.md) and Note [J5](J5-Morse.md). For compact $`T\subset S_c`$, $`Z_T`$ denotes its image under the moment map on gauges. Excision and the gauge homotopy in Note [J5](J5-Morse.md) §4 give
$$
               H_n(X_c,X_c\setminus T)\simeq H_n(Y_c,Y_c\setminus Z_T).     \tag{8}
$$
Indeed restrict to gauges $`q`$ with $`k=\ell(q)`$ in a small open neighborhood of $`Z_T`$ and $`\|q-P(k,z)\|_\infty`$ small. Interpolation to $`P(k,z)`$ preserves the level and the moments. For $`k\in Z_T`$ the only body at or above $`c`$ in this neighborhood with that moment is already the member of $`T`$, by strict comparison. This justifies the retraction of pairs with any compact $`T`$. Apply (4) to the right of (8), proving (1).

Let $`T_c`$ consist of all points of $`S_c`$ which are not local maxima. This is compact, since a local maximum at $`c`$ has an open neighborhood whose intersection with $`X_c`$ consists of local maxima at $`c`$. In fact
$$
             X_c\setminus S_c\ \hookrightarrow\ X_c\setminus T_c
$$
is the inclusion of an open and closed subset. Its map on homology is injective. Consider the connecting map
$$
    \partial:H_n(X_c,X_c\setminus S_c)\longrightarrow H_{n-1}(X_c\setminus S_c)
                                    \qquad(n\ge1).
$$
By naturality, on replacing $`S_c`$ by $`T_c`$ the new connecting map has to recover the original image after this injection. Excision in disjoint neighborhoods of the components identifies the corresponding map of relative groups as the direct sum of maps
$$
            C_n(F)\longrightarrow H_n(X_c,X_c\setminus (F\cap T_c)).
$$
By (1) the target is zero unless $`F\in\mathcal D_n(c)`$. Thus
$$
                \operatorname{rank}\partial\le
                        \sum_{F\in\mathcal D_n(c)}\dim C_n(F).              \tag{9}
$$
In the notation of Note [J5](J5-Morse.md) (11), $`\operatorname{rank}\partial=D_{n-1}(c)`$ by exactness and its isomorphism (6). Inserting (9) in the telescoping argument of Note [J5](J5-Morse.md) §5 proves (2). In detail the left side of (2) is at most $`\sum_{c\ge a} D_r(c)+\widetilde b_r(X_a)`$. The strict contraction Note [J5](J5-Morse.md) (10) kills the reduced homology of $`X_a`$ at some regular $`b>2^{1-\kappa}a`$ below $`a`$, so $`\widetilde b_r(X_a)\le\sum_{b<c<a}D_r(c)`$. Finally $`D_r(A)=0`$. At $`a=A`$, the left side is $`\widetilde b_r(\mathcal M)`$, positive for the top dimension of a nonsingleton by Note [J4](J4-ConePass.md) §2. This gives (3). A compact zero-dimensional triangulated family here is finite.

## 5. Inputs and limits

* Note [J5](J5-Morse.md), J1–3, §§2–5, positive superlevels, ordinary mod-two homology, zero volume term.
* Note [J3](J3-Saddles.md), J1 and §4 for analytic moments, strict comparison and index conventions.
* Note [J4](J4-ConePass.md), §2, homology of the compact maximizing family.

Łojasiewicz, 1964 article cited in §2, PDF. The comparison to Ekeland and Ghoussoub, *Bull. Amer. Math. Soc.* 39 (2002), PDF, is context only.  The auxiliary Morse perturbation is not a deformation of the enclosing wall. All wall applications here use only small changes of the original planes. There is no calculation of the unknown indices, no instance of separated optima and no uniqueness conclusion.

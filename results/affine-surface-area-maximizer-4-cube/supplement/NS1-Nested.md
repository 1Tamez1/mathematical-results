# Note NS1. Pressure injectivity and exclusion of nested maximizers in arbitrary walls under density hypotheses

## 1. Statements

Put $`m=d-1\ge2,\ \beta=1/(m+2),\ \alpha=1-\beta,\ k=m\alpha`$. For any convex body $`K\subset\mathbb R^{m+1}`$ let $`{\cal M}(K)`$ be the maximizing family for generalized affine surface area
$`\Omega(L)=\int_{\partial L}\kappa_L^\beta\,dS`$ over compact convex subsets of $`K`$, zero for thin sets. Write $`A(K)`$ for its positive maximum, $`h_L`$ for the support function and $`\lambda_L`$ for the support pressure of any $`L\in{\cal M}(K)`$, as in [RL1, (R2)](RL1-RollingRadius.md). A density on the normal sphere is taken with respect to ordinary area $`d\omega`$. We write $`\lambda\in L^p`$ to mean that the whole measure in the indicated region has such a density.

**N1.** If $`\lambda_L\in L^p`$ on the sphere, $`m\le p<\infty`$, then $`h_L\in W^{4,p}\cap C^{2,\eta}`$ for some $`\eta>0`$, with $`H(h_L)=\nabla^2_S h_L+h_L I`$ positive definite. The corresponding local assertion holds near any normal where $`\lambda_L`$ is locally in $`L^p`$ and every point of the face has that normal alone. Locally Hölder pressure density there gives $`C^{4,\eta'}`$ for some $`\eta'>0`$.

**N2.** Suppose $`M,N\in{\cal M}(K)`$. Off a closed set $`S\subset\mathbb S^m`$ of zero $`\mathcal H^{m-1}`$ measure suppose
$$
             \lambda_M=\lambda_N\in L^{2m}_{\rm loc}(\mathbb S^m\setminus S).
$$
If their common restriction there is nonzero, or if $`\omega\{h_M=h_N\}>0`$, then $`M=N`$. We allow arbitrary pressure on $`S`$. In particular a common $`L^{2m}`$ pressure determines the maximizer in every wall. No interior in its support is required.

**N3.** Suppose $`M,N\in{\cal M}(K)`$ and $`h_N=h_K`$ at $`\lambda_M`$-almost every normal, for example if $`M\subseteq N`$ or $`\operatorname{supp}\lambda_M\subseteq\operatorname{supp}\lambda_N`$. Then $`M=N`$ in each of the following settings.

1. $`\lambda_M\in L^{2m}`$ is carried by the interior of its support. In this setting $`N`$ has **no additional hypothesis**. This applies when $`M`$ has smooth support with positive definite $`H(h_M)`$, or more generally when the pressure of $`M`$ has continuous density.
2. Both pressures are in $`L^m`$ and at least one is in $`L^{2m}`$.

Consequently for any distinct pair as in the second setting, both differences $`h_M-h_N,\ h_N-h_M`$ are strictly positive on sets of positive measure for $`\lambda_M,\lambda_N`$, respectively. In particular neither is nested in the other.

**N4.** For positive continuous Wulff data $`f`$ defining $`K=W(f)`$, suppose just one optimizer has pressure locally $`L^{2m}`$ and of nonzero mass off some closed $`\mathcal H^{m-1}`$-null set as in N2. Then uniqueness in $`K`$ is equivalent to Gâteaux differentiability of $`f\mapsto A(W(f))`$ at these data. In this class a tie entails different one-sided derivatives along some smooth direction. The result uses the full space of continuous Wulff data.

The density hypotheses are substantive. For example, a purely atomic common pressure on a finite set does not satisfy the nonzero-mass alternative of N2 with that exceptional set. These are comparison results for global maximizers, with no assertion of uniqueness for all walls.

**N5.** Suppose $`\lambda_M\in L^{2m}`$ and every member of $`{\cal M}(K)`$ has pressure in $`L^m`$. Choose an interior origin of $`K`$. There is a smooth $`g\le0`$ such that $`K_t=W(h_K+tg)`$ contains $`M`$ and has $`M`$ as its **unique** maximizer for every sufficiently small $`t>0`$. For each $`\delta>0`$ there are constants $`c_\delta,t_\delta>0`$ such that
$$
   L\subseteq K_t,\quad d_H(L,M)\ge\delta,\quad 0<t<t_\delta
                 \quad\Longrightarrow\quad A(K)-\Omega(L)\ge c_\delta t .
$$
This selects the specified $`M`$ even if the original wall has ties. If $`h_K`$ is smooth with positive $`H(h_K)`$, these perturbations are themselves smooth supports with positive radii.

## 2. Interior regularity from pressure

Fix $`L`$ and a normal as in the local assertion of N1. Recall [RD1, D3](RD1-RadialDeterminant.md). Every point $`x`$ of this face has as incident union $`S(x)`$ exactly the face, which is disjoint from all faces of normals lacking local $`L^m`$ density, since at each of its points the normal is unique. Thus the face is a singleton, with local strict convexity, $`C^{1,\theta}`$ and positive a.e. lower curvature. For the global statement RD1 D4 gives this conclusion at all points without a prior assumption on the normals.

Use the radial chart $`u(y)=P_L(y,1)`$, $`X(y)=(y,1)/u(y)`$ for an interior origin as in RD1, with translation in the independent variable and affine subtraction undone when needed. We use the smooth approximants of RD1 §§3,6 on a small ball about the point. In the notation
$$
 d_j=\det D^2u_j,\quad U_j=\operatorname{cof}D^2u_j,\quad
 w_j=a_j d_j^{-\alpha},\qquad U_j^{ab}(w_j)_{ab}=G_j                         \tag{1}
$$
the repeated matrix indices denote contraction (the sequence index is independent). Here $`u_j\to u`$ locally uniformly, $`a_j\to a=u^{-m}`$ uniformly with uniform positive and Lipschitz bounds, and $`d_j`$ is bounded above and below by positive constants there on the same approximants. Indeed the end of RD1 §6 gives the lower bound on a fixed neighborhood from (8) and the upper bound follows from (6) on a small compact primal section. The proof of RD1 §6 gives $`G_j`$ bounded in $`L^p`$ locally. To spell this out, the positive term $`m u^{-m-1}(\det D^2u)^\beta`$ is bounded by RD1 (9). For the negative measure $`\sigma`$, restrict to normals in a neighborhood with the $`L^p`$ bound, possible by shrinking the physical patch using the unique normal. Its density in $`L^p`$ follows exactly by Hölder against tests of exponent $`p/(p-1)`$ since spherical area pushed to the supporting point is bounded by a constant times ordinary surface area by RD1 (D2). Thus mollification on a slightly larger patch preserves the bound. The remaining term in $`G_j`$ is a fixed multiple of $`u_j-g_j`$ from RD1 (3), uniformly bounded there.

We detail the regularity estimates since an a.e. determinant lower bound on the limit alone would not justify them. On a smaller ball all sufficiently small fixed-height sections of $`u_j`$ centered in that ball lie compactly inside the estimate patch, uniformly for large $`j`$. This follows by the strict convexity of $`u`$ and compactness of points and supporting slopes, using convex convergence. On a ball with compact closure within the strictly convex region one also has a common positive modulus of convexity at each fixed separation, by the same argument. Apply [Le, Corollary 5.9](https://arxiv.org/pdf/1702.08366v2#page=44) to (1). Oscillation of $`w_j`$ on a concentric section with height $`\rho\le h`$ is at most
$$
 C(\rho/h)^\delta [\operatorname{osc}_{S_h} w_j+h^{1/2}\|G_j\|_{L^m(S_h)}]
$$
for a fixed small $`h`$ and constants from the uniform determinant bounds and dimension. A ball of radius $`c\rho`$ is in the section of height $`\rho`$ by the uniform interior slope bounds. Consequently $`w_j`$, then $`d_j=(a_j/w_j)^{1/\alpha}`$, are uniformly Hölder on a smaller ball. By the interior Monge–Ampère estimate [Trudinger and Wang, Theorem 3.2(ii)](https://maths-people.anu.edu.au/~wang/publications/MA.pdf#page=22) for smooth strictly convex solutions, using the common modulus and density bounds just established, $`u_j`$ have a uniform interior $`C^{2,\eta}`$ bound for some $`\eta>0`$. Thus $`u`$ has this regularity with positive definite Hessian. We have local $`C^2`$ convergence and $`w_j\to w=a(\det D^2u)^{-\alpha}`$.

Now $`U_j`$ are uniformly elliptic with uniform interior Hölder bounds. The interior linear $`W^{2,p}`$ estimate gives $`w\in W^{2,p}_{\rm loc}`$, by the uniform estimate on $`w_j`$. Hence $`\log\det D^2u=(\log a-\log w)/\alpha`$ belongs to this same space, using $`W^{1,p}\subset L^{2p}`$ locally for finite $`p\ge m`$. This implies $`u\in W^{4,p}_{\rm loc}`$. For details, first apply the linear interior $`W^{2,2p}`$ estimate to first difference quotients of $`u`$ with coefficient the average inverse Hessian along the segment between shifted and original Hessians. These coefficients are uniformly elliptic and Hölder with uniform bounds. The right sides are bounded in $`L^{2p}`$, giving $`u\in W^{3,2p}`$ locally. Differentiate once and then form first difference quotients of the linear equation for each $`u_i`$. Products of first difference quotients of the inverse Hessian and third derivatives are bounded in $`L^p`$ by Hölder. The same interior estimate with exponent $`p`$ gives the assertion.

If the pressure density is locally Hölder, the normal map now has a $`C^{1,\eta}`$ local inverse, by the positive definite second form. The measure $`\sigma`$ in RD1 (2) then has Hölder density by change of variables, since all its chart factors and the normal map Jacobian are Hölder. Hence $`G_j`$ are uniformly Hölder on still smaller patches by the mollification formula and uniform slope bounds for $`u_j,g_j`$. Linear Schauder estimates give $`w\in C^{2,\eta'}`$ locally, for a possibly reduced positive exponent. Differentiating the log determinant equation as above using Schauder estimates gives $`u\in C^{4,\eta'}`$.

For transfer to supports, the normal is the normalization of $`(Du,u-y\cdot Du)`$. Its map in smooth local coordinates and inverse are $`C^{1,\eta}\cap W^{3,p}`$. The inverse assertion follows by differentiating the inverse identity, with products of two second derivatives controlled in $`L^p`$ using $`L^{2p}`$. The ordinary weak chain rules here also follow by smoothing on smaller patches with uniform inverse derivative bounds, using change of variables. The supporting point map in these coordinates is $`W^{3,p}`$ by composing with $`X`$. The identity $`x(n)=h_L(n)n+\nabla_S h_L(n)`$ therefore gives $`h_L\in W^{4,p}\cap C^{2,\eta}`$ locally, and the classical transfer gives $`C^{4,\eta'}`$ for Hölder data. Positivity of $`H(h_L)`$ follows from the positive second form. This proves N1.

In every such normal patch write
$$
 B_L=H(h_L),\quad s_L=(\det B_L)^{-\beta}.
$$
Here $`s_L\in W^{2,p}_{\rm loc}`$ and
$$
                 \lambda_L=\alpha\,[\operatorname{cof}B_L:H(s_L)]\,d\omega . \tag{2}
$$
For smooth data the formula follows by integrating (R2) twice by parts, using the divergence-free cofactor of the Codazzi tensor $`B_L`$. For the present regularity, smooth $`h_L`$ and $`s_L`$ separately on the patch and pass to the limit, using uniform convergence of the Hessians of the former and $`W^{2,p}`$ convergence of the latter. In particular if two such supports agree on a measurable set, their pressure densities agree a.e. there. This uses locality of weak derivatives up to order four, by iterating the $`W^{1,1}_{\rm loc}`$ fact that the derivative is zero a.e. on a level set.

## 3. Continuation for the difference equations

We include a continuation argument with the integrability used here. On a coordinate ball of dimension $`m\ge2`$ consider finitely many real components $`V\in W^{2,2m}_{\rm loc}`$ and a positive Riemannian metric $`g\in W^{2,2m}_{\rm loc}`$. Assume a.e.
$$
                 |\Delta_g V|\le B(|V|+|\nabla V|),\qquad B\in L^{2m}_{\rm loc}. \tag{3}
$$
The Laplacian acts separately on each component, with the sign $`\Delta=\operatorname{div}\nabla`$. If $`V`$ vanishes on a set of positive ordinary volume, it vanishes throughout the connected ball.

### 3.1. Infinite-order zero

In a buffered patch, integration by parts with $`\zeta^2 V`$, a scalar cutoff $`\zeta`$, gives
$$
 \|\zeta\nabla V\|_2^2\le C\big(\|V\nabla\zeta\|_2^2+
                                     \int (1+B^2)|\zeta V|^2\big).
$$
The last $`B^2`$ term is bounded by $`C\|B\|_{2m}^2\|\zeta V\|_2\|\nabla(\zeta V)\|_2`$ by Hölder and the Sobolev interpolation
$`\|z\|_{2m/(m-1)}^2\le C\|z\|_2\|\nabla z\|_2`$ for compactly supported $`z`$ in Euclidean coordinates, with comparable metric norms. This inequality includes $`m=2`$. Absorbing gives $`\|\nabla V\|_{L^2(B_r)}\le Cr^{-1}\|V\|_{L^2(B_{2r})}`$. At a density point of the zero set use Hölder, the same interpolation with cutoff, and this estimate, with intermediate balls if needed, to get
$$
 \int_{B_r}|V|^2\le C|\{V\ne0\}\cap B_r|^{1/m} r^{-1}\int_{B_{2r}}|V|^2 .
$$
The coefficient tends to zero. Iteration gives $`\int_{B_r}|V|^2=O(r^N)`$ for every $`N>0`$, and the gradient integral has the same property.

### 3.2. A local Carleman estimate

Take such a point at zero, make a linear coordinate change so $`g(0)=I`$, and use $`x=e^t\vartheta`$, $`\vartheta\in\mathbb S^{m-1}`$, $`t<T<0`$. In these coordinates put $`G=e^{-2t}g`$ for the rescaled pullback metric and $`c=(m-2)/2`$. The metric $`G`$ differs from the product cylinder metric by $`O(e^t)`$ in $`C^1`$ and $`W^{2,2m}`$ on unit strips. Indeed the original coefficients are $`C^{1,1/2}`$ and their second derivative terms after rescaling have $`L^{2m}`$ norm $`O(e^{(2-1/2)t})`$ there. Use a fixed finite set of angular charts. All constants are uniform on compact subsets of the original ball for choice of center and its normalizing linear change. Write $`P=\Delta_G-c^2`$. For $`Y=e^{ct}V`$, conformal change of the Laplacian gives
$$
            |PY|\le b_0(|Y|+|\nabla Y|),\qquad
             \|b_0\|_{L^{2m}([s,s+1]\times\mathbb S^{m-1})}\le C e^{s/2}. \tag{4}
$$
Indeed $`PY=e^{(c+2)t}\Delta_g V+
[c\Delta_G t+c^2(|\nabla t|_G^2-1)]Y`$. The bracket is $`O(e^t)`$, and $`e^t B`$ has the claimed norm.

Let $`\varphi=-t+e^{t/2}`$, $`b_1=e^{t/2}`$. All norms for the cylinder below use $`G`$, or uniformly equivalent product norms for local Sobolev estimates. For compactly supported functions $`z`$ in $`t<T`$ set
$$
 {\cal S}=\Delta_G+\tau^2|\nabla\varphi|^2-c^2,\qquad
 {\cal T}=-2\tau\nabla\varphi\cdot\nabla-\tau\Delta_G\varphi .
$$
For $`T`$ sufficiently negative and $`\tau`$ large we claim
$$
 \int b_1[\tau^{-1}|D^2 z|^2+\tau|\nabla z|^2+\tau^3|z|^2]
              \le C\|({\cal S}+{\cal T})z\|_2^2 .                           \tag{5}
$$
Here $`D^2`$ may be taken in product coordinates, with a fixed finite patch cover. Integrations are for the cylindrical metric volume.

In fact the conjugated operator $`e^{\tau\varphi}P e^{-\tau\varphi}`$ is $`{\cal S}+{\cal T}`$, and integration by parts gives
$$
 2\langle{\cal S}z,{\cal T}z\rangle=
 4\tau\int\nabla^2\varphi(\nabla z,\nabla z)
 +4\tau^3\int\nabla^2\varphi(\nabla\varphi,\nabla\varphi)z^2
 +2\tau\int z\langle\nabla\Delta_G\varphi,\nabla z\rangle.
$$
Only second weak derivatives of the metric occur. One can first approximate the metric in $`W^{2,2m}`$ on the compact support. The Hessian is bounded below by $`-C e^t G`$, and its contraction against the weight gradient twice is at least $`c_0 b_1`$ for $`c_0>0`$ since the product-metric second derivative is $`b_1/4`$. The gradient of the Laplacian of the weight is $`O(b_1)`$ plus an error of $`L^{2m}`$ norm $`O(e^s)`$ on a unit strip starting at $`s`$. The integral of the error times $`|z||\nabla z|`$ on that strip is bounded by $`Ce^s\int (|\nabla z|^2+|z|^2)`$ there by Hölder and the usual Sobolev inequality on a unit cylinder. Thus for any small fixed $`\eta>0`$, after reducing $`T`$,
$$
 \|({\cal S}+{\cal T})z\|_2^2
 \ge \|{\cal S}z\|_2^2+4c_0\tau^3\int b_1 z^2
        -\eta\tau\int b_1|\nabla z|^2-C_\eta\tau\int b_1 z^2 .
$$
On the other hand integration by parts of the gradient square with weight $`b_1`$ and $`|\nabla b_1|\le C b_1`$ gives
$$
   \tau\int b_1|\nabla z|^2\le C\big(\|{\cal S}z\|_2^2+\tau^3\int b_1 z^2\big)
$$
for $`\tau\ge1`$. Take $`\eta`$ small and then $`\tau`$ large. This proves the last two terms of (5), controlling also $`\|{\cal S}z\|_2^2`$. For the first use interior $`W^{2,2}`$ estimates for $`\Delta_G`$ on unit strips with fixed buffers, summing with weights $`\tau^{-1}b_1`$. The coefficients have uniformly bounded $`C^1`$ norms and uniform ellipticity. The cost of the potential in $`{\cal S}`$ is bounded by $`C\tau^3\int b_1 z^2`$. One may define the metric on a slightly larger cylinder and extend the compactly supported tests by zero. This proves (5), also for compactly supported $`W^{2,2}`$ tests by density.

For a vector test $`z`$, sum (5) over its components. The terms
$$
                      \int b_0^2(|\nabla z|^2+\tau^2|z|^2)
$$
can be absorbed with any desired small constant on the left of (5) by taking $`T`$ sufficiently negative. On a unit strip the expression is at most
$$
 C e^s(\|\nabla z\|_2\|\nabla z\|_{H^1}+\tau^2\|z\|_2\|z\|_{H^1})
$$
by (4) and $`\|z\|_{2m/(m-1)}^2\le C\|z\|_2\|z\|_{H^1}`$ there. This is bounded by $`Ce^s`$ times the unweighted bracket integral in (5) by Young's inequality. Sum using $`e^s/b_1\to0`$ uniformly as the strips go to the left.

### 3.3. Application

Take $`z=e^{\tau\varphi}\chi Y`$ with a smooth cutoff $`\chi`$ supported in $`t<T`$, one between a far-left cutoff strip and the fixed outer strip $`[T-2,T-1]`$, zero beyond the two strips, with uniformly bounded first two derivatives. In (5) absorb (4) on the region where $`\chi=1`$. On the two transition strips the right side is bounded by a constant times the integral of
$$
 e^{2\tau\varphi}\big((1+b_0^2)(|Y|^2+|\nabla Y|^2)\big).
$$
For each fixed $`\tau`$ the far-left strip contribution tends to zero by §3.1. To justify also the product with the coefficient, the $`L^2`$ norms of $`Y,\nabla Y`$ decay faster than every exponential there by the change of variables. Their local $`L^\infty`$ norms are bounded since $`V\in C^1`$ and $`c\ge0`$. Interpolation and (4) suffice. The outer strip thus leaves at most $`C e^{2\tau\varphi(T-2)}`$. On $`t<T-3`$ the weight is strictly larger, uniformly separated in $`\varphi`$. Letting $`\tau\to\infty`$ proves vanishing on a neighborhood. The same proof at any center with a zero neighborhood extends vanishing to the fixed radius given by $`T-3`$ in normalized coordinates. This radius is locally uniform by the estimates above. Consequently the set of points with a zero neighborhood is relatively closed as well as open. This proves the continuation assertion for (3).

## 4. Reduction to a common principal matrix

Where both pressures have equal local $`L^{2m}`$ densities and N1 applies in a patch, let
$$
 u=h_N-h_M,\quad w=s_N-s_M,\qquad
 B_t=(1-t)B_M+tB_N,\qquad s_t=(1-t)s_M+t s_N .
$$
Interpolate $`B_t`$ and $`s_t`$ separately. Write
$$
 a=\int_0^1\operatorname{cof}B_t\,dt,\quad
 b=\int_0^1 (d\operatorname{cof})_{B_t}[H(s_t)]\,dt,\quad
 c_1=\beta^{-1}\int_0^1 s_t^{-1/\beta-1}\,dt .
$$
By the fundamental theorem of calculus for the determinant and (2),
$$
                  a:H(u)=-c_1 w,\qquad a:H(w)+b:H(u)=0 .                   \tag{6}
$$
Here $`d\operatorname{cof}`$ is symmetric as a bilinear form after contracting with the second argument, by the second derivative of the determinant. The positive definite principal matrix $`a`$ is locally uniformly elliptic and belongs to $`W^{2,2m}`$, as does $`c_1`$, whereas $`b\in L^{2m}`$. In local coordinates convert the contravariant second-order coefficient of $`a:H`$ to an inverse metric. Its inverse $`g`$ is again $`W^{2,2m}`$. Apply a coordinate derivative to the first equation and use both equations for
$$
                          V=(u,\partial_1 u,\ldots,\partial_m u,w).
$$
These components are in $`W^{2,2m}_{\rm loc}`$. First derivatives of $`a,c_1`$ and the metric are bounded on compact subpatches. The term $`b:H(u)`$ costs at most $`C|b|(|\nabla V|+|V|)`$ in coordinates. Thus (3) holds. Including the first derivatives of $`u`$ as components avoids treating a top-order coupling as a bounded potential.

## 5. Global comparison

For each optimizer $`L`$ let $`Z_L`$ be the set of normals at points with more than one normal. [Note [Lat-G1](Lat-G1-Collars.md), §2 (21)] gives $`{\cal H}^{m-1}(Z_L)=0`$, including endpoints. Apply this to $`M,N`$ and discard $`S\cup Z_M\cup Z_N`$ temporarily. The remaining set is dense and path connected. Indeed in stereographic coordinates radial projection of a set of zero $`\mathcal H^{m-1}`$ measure from either of two remaining points has zero spherical measure in the space of directions, by exhausting away from the point. Almost every intermediate point gives two avoiding segments.

At any remaining normal N1 gives a neighborhood of regularity for both supports. Both pressures are equal there after choosing the neighborhood disjoint from $`S`$. If their common restriction off $`S`$ has positive mass, $`h_M=h_N=h_K`$ on a set of positive spherical area by the support condition (R2). The alternative of N2 assumes such positive area of equality directly. We can find a patch as above with a positive-area equality set by a countable subcover. On that set $`V=0`$ a.e. by locality of weak derivatives. By §§3–4, equality extends throughout the patch. The set of remaining normals with local equality is relatively open and relatively closed in the connected remainder, again applying §§3–4 in each regular neighborhood. Equality everywhere follows by density. This proves N2.

For N3 put $`E=\operatorname{supp}\lambda_M`$. Then $`h_N=h_M=h_K`$ on $`E`$ by continuity. In setting 1 the two measures agree on $`\operatorname{int}E`$ by (R2) tested there, and $`\lambda_M`$ is carried there. In setting 2 the density locality following (2) gives equality of the measures restricted to $`E`$ itself, since both are absolutely continuous. Either way $`\lambda_N\ge\lambda_M`$. Choose the origin in the interior of $`N`$, so $`h_N>0`$. Formula (R2) and the common value give
$$
             \int h_N\,d\lambda_N=k A(K)=\int h_M\,d\lambda_M
                                   =\int h_N\,d\lambda_M .
$$
Therefore the pressures are identical. In either case the common nonzero pressure belongs to $`L^{2m}`$, so N2 with $`S=\varnothing`$ applies. For a continuous nonnegative density the open set of positivity carries the measure. For a smooth support with positive radii the continuous density follows by the smooth calculation of (2). The sign conclusion for distinct pairs follows by applying N3 in each order and using $`h_L=h_K`$ on its own pressure support.

Finally [WD1, W2 and W4](WD1-WallDerivative.md) identifies Gâteaux differentiability with common pressure. The hypothesis on one optimizer in N4 now gives the converse to uniqueness implying differentiability by N2. Distinct finite measures differ on a smooth test by density, so the left and right derivatives on that test differ by WD1. This proves N4.

For N5 choose $`g`$ with $`0\le-g\le h_K-h_M`$, strictly negative on the entire slack set $`h_M<h_K`$. For example take nonnegative smooth bumps supported on compact subsets of this open set, their positivity sets covering it. Multiply the $`j`$-th by a positive constant so that its $`C^j`$ norm is at most $`2^{-j}`$ and its value is bounded by $`2^{-j}(h_K-h_M)`$, for $`j\ge1`$. Use minus their sum, or zero for an empty open set. Then $`M\subseteq K_t\subseteq K`$ for $`0<t\le1`$. On the initial family the maximal pressure pairing against $`g`$ is zero, attained by $`M`$. If another optimizer $`N`$ attains zero, then $`h_M=h_K`$ on its pressure support, forcing $`M=N`$ by N3 in reverse order. Every optimizer in $`K_t`$ is an initial optimizer and has $`h_N\le h_K+tg`$, hence attains zero against $`g`$ by its initial pressure support. This proves uniqueness. If the linear gap failed, a sequence at distance at least $`\delta`$ and with deficit $`o(t)`$ would have a subsequential limit in $`{\cal M}(K)`$ containing a pressure-slope attaining optimizer by WD1 W3. This optimizer must be $`M`$, and N3 rules out any larger maximizing limit, a contradiction. Positivity of the radii of the perturbed smooth supports follows by compactness.

## 6. Scope and reproduction

* The inputs from these notes are RL1 (R2), RD1 D1–4 with its approximants (3), (6), (8) and (9), Note [Lat-G1](Lat-G1-Collars.md) §2 (21) only for the exceptional-normal assertion, and WD1 W2–4 only for N4–5. Note [Lat-G1](Lat-G1-Collars.md) uses [Mooney, Theorem 1.1 and Lemma 2.2](https://arxiv.org/pdf/1304.2706v3#page=1) and treats the extra endpoint case in §2. Mooney's strict-convexity definition only asks for one singleton tangent. Invoking that theorem alone would miss endpoints.
* For the cylinder proof, in dimension $`m=2`$ the conformal power $`c`$ is zero and the interpolation is the $`L^4`$ inequality. The coefficient norm in (4) has precisely the factor $`e^{s/2}`$ when the original coefficient is in $`L^{2m}`$. Squaring gives $`e^s`$, allowing absorption into $`e^{s/2}`$. Applying this argument unchanged to $`L^m`$ coefficients would not give that gain. The continuation argument is supplied here for the displayed hypotheses, without asserting novelty for the method. Standard linear interior $`L^p`$ and Schauder estimates, Sobolev interpolation, and the classical area formula are used.
* For a smooth positively curved inner global optimizer in N3, any larger global optimizer touches exactly the required directions. For a pressure supported on a finite normal set with vanishing restriction off it, N2 needs the separate positive-area equality test. No conclusion that a purely singular common pressure alone determines the shape, and no assertion about global optimality from stationarity, is made.

Inputs: Note [RL1](RL1-RollingRadius.md), Note [RD1](RD1-RadialDeterminant.md), Note [Lat-G1](Lat-G1-Collars.md), Note [WD1](WD1-WallDerivative.md).

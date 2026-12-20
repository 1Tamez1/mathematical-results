# Note Lat-L1. A rank constraint on competing lattice limit shapes with coordinate symmetries

Let $`p_i\ge1,\ 1\le i\le k,\ d=\sum p_i\ge3,\ k\ge2,\ l=k-1`$. Consider a compact convex wall $`K\subset\bigoplus_i\mathbb R^{p_i}`$ with interior, invariant under $`\prod_i O(p_i)`$. In particular all unconditional walls are allowed by setting $`p_i=1`$. We write
$$
 a=\frac d{d+1},\quad \beta=\frac1{d+1},\quad b=\frac{d-1}{d+1},
 \qquad \tau=db,\qquad
 \Omega(M)=\int_{\partial M}\kappa_M^\beta\,d\mathcal H^{d-1}
$$
for a.e. generalized curvature on bodies, setting $`\Omega=0`$ on thin compact convex sets. Let $`\mathcal M`$ be the entire maximizing family inside $`K`$. All its members are invariant, as recalled below. Our grid law on $`P_n`$ is uniform on distinct nonempty polytopes whose vertices belong to $`K\cap n^{-1}\mathbb Z^d`$, retaining every position and dimension. Use Hausdorff distance.

For an invariant body $`L`$ define the logarithmic support
$$
 h_L(s)=\max_{x\in L}\ \sum_{i=1}^k s_i\log |x_i|,\qquad
 s\in\Sigma=\{s_i>0,\ \sum_i s_i=1\}.                                      \tag{63}
$$
Here $`|x_i|`$ is the Euclidean length in block $`i`$. Use $`s_1,\dots,s_l`$ as coordinates and $`s_k=1-\sum_{i\le l}s_i`$. At a face of the closed simplex, terms of weight zero are omitted. Put
$$
 h_\Delta=\sum_i s_i\log s_i,\qquad H_L=D^2h_L,\qquad G=D^2 h_\Delta,
 \qquad s_*=(p_i/d)_i .
$$
Hessians are a.e. on the open simplex.

## Statements

**L1.** If $`M,N\in\mathcal M`$ and
$$
                  {\rm rank}(H_M-H_N)\le1\quad\text{a.e. on }\Sigma,        \tag{64}
$$
then $`M=N`$. This allows a different direction of variation at each parameter. In particular it recovers the two-block conclusion of Product and excludes pairs differing only by a change $`h_M-h_N=f(v\cdot s)`$ for any single fixed $`v`$, in any number of blocks. For every distinct pair, the map $`\nabla h_M-\nabla h_N`$ has an image whose projection on almost every two-dimensional quotient contains an open disk. Both supports use the same coordinates.

**L2.** There is an interpolation giving the geometric mean inequality (69) for *arbitrary* invariant input bodies satisfying (64). It is feasible in the wall and uses the normalized volume factor of Product. In three blocks it can fail without (64), both by nonconvexity of the reconstructed support and by strict reversal of the area inequality even when the reconstruction is admissible. Neither example uses actual maximizers.

**L3.** For $`k\ge3`$, form $`L(P)`$ by taking the closed convex hull of all block rotations and reflections of $`P`$ together with $`rB_d`$, where $`r>0`$ is small enough that every maximizer contains this ball. For a real $`2\times l`$ matrix $`D`$ and independent hulls $`P_n,P'_j`$, put
$$
 W_D(P_n,P'_j)=\int_0^{1/k}
       \left|\left\{D\nabla(h_{L(P_n)}-h_{L(P'_j)})(s):
                          s_i\ge c\text{ for all }i,\ \sum_i s_i=1\right\}\right|_2\,dc,       \tag{65}
$$
where $`|\cdot|_2`$ is planar area. For Lebesgue-a.e. $`D`$ the following are equivalent.

* The actual grid hulls converge in probability to one deterministic shape.
* $`W_D(P_n,P'_j)\to0`$ in probability as $`\min(n,j)\to\infty`$.

Equivalently one can require convergence of the means to zero. A finite deterministic test uses all coordinate-pair projections in place of one generic $`D`$. The conclusions hold in these coordinates also after pulling the standard grid hulls in any fixed nonsingular affine image of $`K`$ back to $`K`$. The results do not assert that every wall with $`k\ge3`$ passes the test.

## 1. Logarithmic coordinates and cone Jacobians

We supply the details for an arbitrary number of blocks. The radii of points in $`L`$ form a compact convex lower set in the nonnegative orthant with a small box about the corner. Conversely such a set specifies an invariant convex body by taking all the orbits. The maximum in (63) has unique positive radii $`x_i(s)`$ by strict concavity and compactness. We use $`x_i`$ for the radii in the rest of the proof. If $`r_1 B_d\subset L\subset R_1 B_d`$, the covector with entries $`s_i/x_i(s)`$ supports the radii at this point by the first-order condition, and
$$
                   r_1s_i\le x_i(s)\le R_1.
$$
At a boundary parameter the radii with positive weights are still unique and continuous as functions of the parameter wherever the respective weights are positive. Indeed at a converging sequence of parameters one can test every strictly positive radii tuple and use their density, while all terms for vanishing weights have limsup at most zero. This also proves continuity of the support on the closed simplex. The polar $`L^\circ`$ has maximizing radii $`s_i/x_i(s)`$ by the same supporting test with the two tuples exchanged. Thus its logarithmic support is $`h_\Delta-h_L`$. Both supports are convex, so $`h_L\in C^{1,1}_{\rm loc}(\Sigma)`$ and $`0\le H_L\le G`$, since the two positive Hessian measures sum to $`G\,ds`$. Differentiating the maximum, or using the supporting log radii, gives
$$
              \log x_i=h_L+(e_i-s)\cdot\nabla h_L .                          \tag{66}
$$
Here $`e_i`$ is the simplex vertex, using only the first $`l`$ coordinates for differences. In particular these logs are locally Lipschitz on each relative face interior on which the coordinate has positive weight.

Conversely, any bounded $`h`$ on $`\Sigma`$ with both $`h`$ and $`h_\Delta-h`$ convex determines an invariant body. Define the two families of radii by (66) for these two functions. All are positive and bounded above by the supporting inequality applied along segments tending to the vertices. A tuple $`x`$ in the first family and $`y`$ in the second, even at different parameters, satisfy
$$
                     \sum_i s_i\log(x_i y_i)\le h_\Delta(s)
$$
for every $`s\in\Sigma`$. Taking $`s_i`$ proportional to $`x_i y_i`$ proves $`\sum_i x_i y_i\le1`$. The closed convex lower hull of the first family therefore preserves the supporting covectors from the second at each matching pair, and recovers $`h`$. Inclusion is equivalent to order of logarithmic supports, by separation of the closed convex lower sets of log radii by a nonnegative covector, including limiting covectors on the simplex boundary.

Suppress the index $`L`$, and set $`z=s-s_*,\ g=h-z\cdot\nabla h,\ u=e^{\tau g}`$. The area formula is
$$
 \Omega(L)=c_p\int_\Sigma w(s) u(s) F_s(H)\,ds,
 \quad
 w(s)=\prod_i s_i^{p_i\beta},\quad
 F_s(H)=(\det H)^a(\det(G-H))^\beta,\quad
 c_p=\prod_i|\mathbb S^{p_i-1}|.                                            \tag{67}
$$
Use counting measure on $`\mathbb S^0`$. To check this, parametrize $`X=(x_i\xi_i)_i`$ with $`\xi_i`$ unit vectors, and $`X^\circ=((s_i/x_i)\xi_i)_i`$. These maps are locally Lipschitz, $`X^\circ\cdot X=1`$, and $`X^\circ`$ is an outer conormal. The absolute Jacobian with one extra radial column $`X`$ is
$$
                    A=\left(\prod_i x_i^{p_i}\right)\det H .
$$
Indeed factor the radii from the corresponding coordinate rows and subtract the last logarithmic differential from each of the others. The differences $`d\log(x_i/x_k)`$ are the rows of $`H`$, and the angular Jacobians are ordinary sphere area. The analogous polar Jacobian is $`B=\prod_i(s_i/x_i)^{p_i}\det(G-H)`$.

At a regular point with outer unit normal $`n`$, put $`v=X\cdot n>0`$. Then $`A`$ is the surface Jacobian times $`v`$. Wherever $`A>0`$, at a.e. such parameter the polar Jacobian $`B`$ equals the surface Jacobian times $`\kappa_L/v^d`$. In fact $`X^\circ=n/v`$, and the derivatives of the scalar multiplier disappear in the determinant with the radial column, while the normal Jacobian is the Gauss curvature. For a nonsmooth body use a.e. second-order graph points. The gradient of a convex graph at such a point has the corresponding first-order expansion even for nearby subgradients, by testing difference quotients at distance $`\epsilon`$ times the displacement and then sending $`\epsilon`$ to zero. Thus the same derivative computation holds at differentiability parameters of the charts over these points. The omitted surface-null set has null preimage where $`A>0`$, by the Lipschitz area formula.

The points with some zero radius have zero surface measure by radial parametrization. At a positive-curvature regular point with all radii positive the conormal has strictly positive block coefficients in the aligned directions. They are nonnegative by the lower-set property and a zero coefficient would give a tangent contact segment by shortening that radius. The unique normal then supplies the unique parameter $`s_i=X_i\cdot n_i/v`$ and the optimizing test for (63). Thus all the contributing surface is covered with multiplicity one, up to null sets. The image of $`A=0`$ is null and its parameter integrand is zero. Consequently the area is the integral of $`A^a B^\beta`$, giving (67) since $`\prod_i x_i^{p_i}=e^{dg}`$. The bound $`F_s(H)\le\det G=(\prod_i s_i)^{-1}`$ and boundedness of $`u`$ give integrability.

## 2. Interpolation along rays in the simplex

Let $`h_0,h_1`$ denote two input supports, and write bars for a weighted sum with fixed positive coefficients $`\lambda_i`$ adding to one, now $`i=0,1`$. Put $`m_i=u_i(s_*)`$, $`m=\prod_i m_i^{\lambda_i}`$,
$$
 U_i=u_i/m_i,\quad U=\sum_i\lambda_i U_i,\quad
 \alpha_i=\lambda_i U_i/U,\quad
 g=\tau^{-1}\log(mU),\qquad
 h(s)=\bar h(s_*)+z\cdot\nabla\bar h(s_*)-\int_0^1\frac{g(s_*+tz)-g(s_*)}{t^2}\,dt .
$$
The same radial formula with $`g_i`$ and the individual data recovers $`h_i`$, by differentiating $`(h_i(s_*+tz)-h_i(s_*))/t`$. The integrands are bounded near zero since the support gradients are locally Lipschitz. Near $`t=1`$, (66) and $`r_1s_i\le x_i\le R_1`$ give a uniform bound $`C(1+|\log(1-t)|)`$ on the numerators. Thus $`h`$ is bounded. Since $`g\ge\bar g`$ by the arithmetic-geometric mean inequality on the normalized $`U_i`$, $`h\le\bar h`$. By the same radial differentiation $`h-z\cdot\nabla h=g`$.

Here is the effect in the tangential directions. Put $`D_H=H_1-H_0`$. We have $`h\in C^{1,1}_{\rm loc}(\Sigma)`$ and
$$
 \begin{split}
 D^2h(s)&=\sum_i\alpha_i(s)H_i(s)+R(s),\\
 R(s)&=\tau\int_0^1 t^2\alpha_0\alpha_1
             \left[(z^\top D_H z)D_H-(D_H z)(D_H z)^\top\right]_{s_*+tz}\,dt .              \tag{68}
 \end{split}
$$
All fields in the integral are evaluated along the ray, with $`z`$ fixed. For smooth inputs $`\nabla g_i=-H_i z`$ and on the ray $`D^2g_i=-(t H_i(s_*+tz))'`$. The Hessian of the log sum is the weighted mean of these Hessians plus $`\tau`$ times the weighted covariance of the gradients. Integrate $`-D^2 g`$ in $`t`$, integrating the first part by parts and using
$$
       \alpha_i'=-\tau t\alpha_i\ z^\top(H_i-\textstyle\sum_j\alpha_j H_j)z.
$$
This gives (68). For general inputs, on any compact buffered convex neighborhood of the rays in question mollify the two supports. The values and gradients converge uniformly there on smaller compact subsets, the Hessians stay locally bounded and converge a.e. The radial formulas converge by the uniform quadratic remainder bound at $`s_*`$. Formula (68) passes to distributions and a.e. on its right by bounded convergence and Fubini, since $`s\mapsto s_*+t(s-s_*)`$ is nonsingular for $`t>0`$. The locally bounded distributional Hessian gives the asserted regularity.

Under (64) the matrix in brackets vanishes a.e., so $`0\le D^2 h\le G`$, and §1 gives a body $`Q`$ with this support. It is contained in the common wall by $`h\le\bar h`$. On a rank-at-most-one matrix segment both determinants in (67) interpolate linearly by multilinearity. The weighted geometric mean on nonnegative pairs is concave, whence
$$
 \Omega(Q)\ \ge\ m\sum_i\lambda_i\frac{\Omega(L_i)}{m_i}
                  \ \ge\ \prod_i \Omega(L_i)^{\lambda_i}.                   \tag{69}
$$
If both inputs maximize in $`K`$, equality holds throughout. In particular, at a.e. $`s`$ where $`H_0`$ and $`G-H_0`$ are positive definite,
$$
                                H_1(s)=H_0(s).                             \tag{70}
$$
A nonzero symmetric rank-one change increases one determinant strictly and decreases the other strictly in one order of the endpoints, including the case of one zero endpoint determinant. The determinant pairs would not be proportional, giving a strict geometric mean inequality.

## 3. Recovering a body across degenerate parameters

We use the following inputs for every global maximizer. It inherits each reflecting symmetry of the wall, has positive Gauss curvature at surface-a.e. point, and its gauge is locally $`W^{2,1}`$ away from zero. These are Projection §§1–3, Rigidity (H1)–(H4) and Hessian §§1–4, listed below. In particular every maximizer inherits the indicated orthogonal groups, which are generated by reflections. Its interior contains zero by central symmetry. A common $`rB_d`$ follows by compactness of the maximizing family, positivity of the maximum and upper semicontinuity from Note [Lat-T1](Lat-T1-Transfer.md).

Let the first maximizer be $`M`$, the second $`N`$. Write $`x_{L,i}(s)`$ for their maximizing radii and set
$$
        l_i(s)=\log x_{N,i}(s)-\log x_{M,i}(s),\qquad s_i>0 ,
$$
using also the face convention of §1. We show that these differences are constant at the parameters seen from almost all physical rays of $`M`$. This avoids assuming that the two Hessians at the first endpoint in (70) are positive definite at simplex-a.e. parameter.

For fixed unit vectors $`\xi_i`$ in the blocks define, with $`y\in\mathbb R^k`$,
$$
         V(y)=\log P_M((e^{y_i}\xi_i)_i)
             =\max_{s\in\overline\Sigma}\left\{\sum_i s_i y_i-h_M(s)\right\},
                   \qquad s(y)=\nabla V(y)\quad\text{a.e.}                  \tag{71}
$$
The gauge $`P_M`$ is homogeneous of degree one and equals one on the boundary. The representation follows by testing the log radii for membership in all dilates, as in §1. Thus $`V`$ is convex and $`s(y)`$ lies in the closed simplex. The gauge regularity gives $`V\in W^{2,1}_{\rm loc}`$. Indeed use smooth local polar coordinates away from zero in each block, take the logarithm on compact positive ranges with locally bounded gradients, and apply Fubini to the function independent of the angular variables. For one-dimensional blocks use a fixed sign.

For a.e. $`y`$, $`s(y)`$ is interior and $`\nabla l_i(s(y))=0`$ for all $`i`$. To check this, allow the angular variables temporarily and normalize the physical ray of (71) to $`X\in\partial M`$. By positive curvature a.e. and radial coordinates this is a regular positive-curvature point for a.e. $`(y,\xi)`$. More explicitly one may factor the ambient absolutely continuous measure on bounded coordinate patches into rays and usual spherical directions, then use the bi-Lipschitz radial map to $`\partial M`$. Its support conormal gives the parameter in (71), uniquely at differentiable $`y`$, and every component is positive by §1. The exceptional parameter null set in (70), including the points of nondifferentiability of the two log-support gradients, has surface-null image by the locally Lipschitz map $`X(s,\xi)`$. Parameters with $`A=0`$ also have null image by the area formula, and at the remaining regular points of positive curvature $`B>0`$ by the polar Jacobian calculation, up to a further null set. Hence (70) applies, giving $`\nabla l_i=0`$ by differentiating (66). The resulting assertion depends only on $`y`$.

Fix $`i`$, hold the other $`y`$ coordinates fixed, and let $`y_i=t`$. On almost every such line $`s(t)`$ has a locally absolutely continuous representative by (71) and Sobolev slicing. It stays in the closed simplex. Its coordinate $`s_i(t)`$ is nondecreasing by convexity of $`V`$ on this line and is strictly positive everywhere, since it is strictly positive a.e. there. It tends to one as $`t\to+\infty`$, because $`V=t+O(1)`$ there by the ball bounds for $`M`$. On each open interval of parameters where $`s(t)`$ is interior, $`l_i(s(t))`$ is locally absolutely continuous and has derivative zero a.e. by the preceding paragraph. Its image there is a point. The union of these intervals thus gives a countable image.

The remaining times have measure zero. Their image under the locally absolutely continuous curve $`s(t)`$ has $`\mathcal H^1`$ measure zero, as one sees by covering by intervals of arbitrarily small integral of the speed on each compact interval. The image under $`l_i`$ is still null by local Lipschitz continuity on the relative interiors of the finitely many faces with $`s_i>0`$, exhausting each by compact sets. The composite is continuous on the whole line by §1. Its connected null image is a singleton, necessarily $`l_i(e_i)`$. Thus the ratio $`x_{N,i}/x_{M,i}`$ is constant for a.e. physical ray, simultaneously for all $`i`$.

Let $`T`$ multiply the $`i`$-th block by $`e^{l_i(e_i)}`$. Then $`T X\in\partial N`$ for surface-a.e. $`X\in\partial M`$ by the radial correspondence and both symmetries. By continuity and radial uniqueness $`N=T M`$. The affine area scaling $`\Omega(T M)=|\det T|^b\Omega(M)`$ follows from the surface Jacobian $`|\det T|\,|T^{-t}n|`$ and curvature multiplier $`|\det T|^{-2}|T^{-t}n|^{-(d+1)}`$ at regular points. Consequently $`\det T=1`$. If $`T\ne I`$, the body $`((I+T)/2)M\subseteq K`$ has strictly larger area by the arithmetic-geometric mean inequality on the positive diagonal factors. This proves L1's equality assertion.

## 4. A detector for the unmodified grid

For a fixed pair of distinct maximizers, (64) fails on a set of positive measure. Choose an interior parameter $`s_0`$ where $`v=\nabla h_M-\nabla h_N`$ is differentiable and its derivative has rank at least two. For almost every matrix $`D`$ the derivative of $`Dv`$ has rank two there. Indeed the exceptional set is in the zero set of a nonzero polynomial minor. At least one coordinate-pair projection works as well.

Restrict to a small two-dimensional disk about $`s_0`$ in a plane on which the derivative is invertible. The image under $`Dv`$ contains a disk of positive radius, and this persists for all sufficiently small uniform perturbations of the map on the domain disk. To see it, subtract the value at the center and compose with the inverse derivative in these coordinates. On a closed disk of small radius $`r_0`$ the resulting map differs from the identity by at most $`r_0/4`$, and after small perturbation by at most $`r_0/2`$. For any target of norm at most $`r_0/2`$, subtracting this difference from the target gives a continuous self-map of the disk, with a fixed point by Brouwer's theorem. The domain disk lies in $`s_i\ge c_0`$ for some $`c_0>0`$. Thus (65) has a fixed positive lower bound for all sufficiently close pairs of bodies after the orbit construction. Indeed the construction is continuous for Hausdorff distance, leaves maximizers unchanged, and the supports and their gradients converge uniformly on compact interior simplex patches. The latter follows either by uniqueness of the maximizing radii and their uniform positive bounds there, or by comparing dilates about the common inball and using the local Hessian bound $`G`$.

The area in (65) is measurable, being the area of a compact set varying continuously in Hausdorff distance for each $`c>0`$ as the bodies vary, and monotone in $`c`$. On bounded families with the given inball it is at most $`C_D(1+|\log c|)^2`$ by (66) and the radius bounds. In particular (65) tends to zero for any pair tending to the same maximizing body by dominated convergence. This gives one implication of L3, and equivalence of the two forms of convergence to zero by uniform boundedness.

For the converse apply Note [Lat-T1](Lat-T1-Transfer.md). Every subsequential hull law is supported on $`\mathcal M`$. If deterministic convergence fails, two different bodies occur in the union of the supports of these laws. Choose one such pair once. For almost every $`D`$, or for some coordinate-pair projection, the disk argument gives a positive lower bound on fixed neighborhoods of this pair. Along two subsequences tending in law to the chosen laws, independence and the weak lower bound for open sets give positive liminf probability of those neighborhoods occurring together. The subsequences may coincide. This proves L3. An affine image of the wall uses Note [Lat-T1](Lat-T1-Transfer.md) in the image and the scaling rule of §3 for the pulled-back maximizing family. No invariance of the finite grid under the block groups is needed.

## 5. Two obstructions in three blocks

Use $`p_1=p_2=1,\ p_3=2`$, so $`s_*=(1/4,1/4)`$ in our independent coordinates. The examples concern the specific reconstruction in §2. By §1 a bounded function with $`0\le D^2h\le G`$ for the smooth examples below gives a genuine invariant body. All inputs in either example can be enclosed in a common invariant wall.

First use $`z=(x,y)=s-s_*`$, $`q_\pm=(x^2+y^2)/2\pm xy/2-x+1/100`$. Let $`\chi`$ be smooth convex nondecreasing, zero for arguments $`\le-1/200`$ and equal to the identity for arguments $`\ge1/200`$, obtained by smoothing the positive part with a symmetric probability kernel supported in that interval. Take
$$
                h_\pm=\epsilon\left[\epsilon^2 |z|^2/2+\chi(q_\pm)+x\right].
$$
The Hessians are positive definite and $`<G`$ for small positive $`\epsilon`$, by the uniform upper bound and $`G\ge I`$. At $`z=(1/20,0)`$, $`q_\pm<-1/200`$, so $`H_\pm=\epsilon^3 I`$. Along the ray $`y=0`$ the values and the radial derivatives agree, and the Hessian difference is purely off-diagonal by reflection. Its determinant is nonpositive, and equals $`-\epsilon^2`$ on a fixed initial interval where $`\chi`$ is the identity. Use equal weights in (68), which give $`\alpha_0=\alpha_1=1/2`$ on this ray. For a symmetric $`2\times2`$ matrix $`D_H`$ the bracket in (68) is $`(\det D_H)(Jz)(Jz)^\top`$, with $`J`$ a quarter-turn. Hence at the indicated point $`R_{22}\le-c\epsilon^2`$ for some fixed $`c>0`$. The reconstruction is not convex for small $`\epsilon`$.

Next use $`x=s_1-s_2,\ y=s_1+s_2`$, and
$$
 h_\pm=\epsilon\left[\delta |s-s_*|^2/2+
                         (\pm x)_+^4(1+y^2/5)\right],\qquad \delta>0 .
$$
In the active half the determinant of the last summand's Hessian in $`(x,y)`$ is $`8c x^6(3-5c y^2)>0`$ with $`c=1/5`$, and its first diagonal entry is positive. In the other half that Hessian is zero. The endpoints have equal areas by symmetry. For fixed $`\delta>0`$ and small $`\epsilon>0`$ both inputs and the equal-weight reconstruction are admissible. Indeed each input has Hessian between $`\epsilon\delta I`$ and $`C_\delta\epsilon I`$, and (68) gives the arithmetic mean Hessian plus a uniform $`O_\delta(\epsilon^2)`$, since $`\alpha_i=1/2+O_\delta(\epsilon)`$.

Divide the three areas by $`\epsilon^{2a}`$ and take $`\epsilon\downarrow0`$ first. In (67) the limiting integrand apart from $`c_p`$ is $`w(\det H')^a(\det G)^\beta`$, with $`H'`$ the input Hessian divided by $`\epsilon`$, or their arithmetic mean for the reconstruction. Dominated convergence applies also as $`\delta\downarrow0`$, by $`C w(\det G)^\beta`$ for $`0<\delta\le1`$ and sufficiently small $`\epsilon`$ at that $`\delta`$, using the bounded rescaled Hessians. In the second limit the two input Hessians are positive definite on disjoint halves and zero on the opposite halves. Each limiting area after normalization is positive. The ratio of the reconstructed area to the common input area therefore tends to $`2^{1-2a}<1`$ in this order of limits. Choosing first small $`\delta`$ and then small $`\epsilon`$ yields the strict failure of (69).

## 6. Inputs and checks

The area expression and ray interpolation extend the two-block construction of Note [Product](Product.md) §§1–2. Equations (63)–(69) are derived here. At a block ellipsoid one has $`H=G/2`$, giving the beta-simplex integral with exponents $`p_i/2-1`$. In (68) check a rank-one difference before averaging on the ray. In (71) continuity across a face alone would not exclude a singular change on a null set. Absolute continuity of the input curve and facewise local Lipschitz continuity are both used.

The symmetry and regularity inputs are the geometric lemmas also checked with the Note [C1](C1-Contacts.md) symmetry argument. We use Note [Projection](Projection.md) §§1–3, Note [Rigidity](Rigidity.md) (H1)–(H4), and Note [Hessian](Hessian.md) §§1–4 including (N7). The lattice input is Note [Lat-T1](Lat-T1-Transfer.md) (T1)–(T2). This is a fixed-wall comparison and a test. Neither a tie nor convergence on all unconditional walls has been proved here.

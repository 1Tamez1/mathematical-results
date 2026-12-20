# Note Lat-R1. Compactness on annuli at a flat wall contact

## 1. Statement

Let $`d=m+1,\ m\ge2,\ \beta=1/(m+2)`$. The affine area of the lower graph of a convex function $`u`$ is
$$
             A(u,G)=\int_G(\det D^2_{\rm ae}u)^\beta\,dx.
$$
Use the a.e. Hessian of a convex function and denote its full Monge–Ampère measure by $`{\rm MA}[u]`$. Let $`u`$ be convex near the closed ball $`\overline B_b\subset\mathbb R^m`$ centered at 0, with
$$
             c|x|^p\le u(x)\le C|x|^p,\quad |x|\le b,\qquad
             0<c\le C<\infty,\quad p>1.                                   \tag{R1}
$$
Assume that on $`B_b`$ no nonnegative convex replacement, unchanged off a compact subset of $`B_b`$, increases $`A`$. Allow an arbitrary family with the same data $`m,b,c,C,p`$.

For each $`0<\alpha<1`$, on sufficiently small punctured balls these graphs are smooth with positive Hessian, and, uniformly over the family,
$$
 c'|x|^{p-2}I\le D^2u(x)\le C'|x|^{p-2}I,\qquad
 \|u(r\,\cdot)/r^p\|_{C^{4,\alpha}(\{1/2\le |x|\le 2\})}\le C'.             \tag{R2}
$$
The constants and radius can depend on the displayed data and $`\alpha`$. For any $`r_j\downarrow0`$ and any members $`u_j`$, $`v_j(x)=u_j(r_jx)/r_j^p`$ has a subsequence converging locally uniformly on $`\mathbb R^m`$, and in $`C^4`$ on compact sets off 0. Its limit satisfies (R1) globally, is smooth and locally uniformly convex off 0, and solves there
$$
 (\operatorname{cof}D^2v):D^2[(\det D^2v)^{\beta-1}]=0 .
$$
No homogeneity, equality of all limit profiles or uniqueness of global optimizers is assumed or deduced.

In particular this applies at the facets of every global affine-area maximizer in a fixed affine image of a cube or simplex in $`d\ge4`$, with $`p=m^2/2`$, using Note [C1](C1-Contacts.md) as specified below. The purpose is to control the geometry of the horizontal sections occurring in a lattice count even when the optimizer varies with the mesh.

## 2. Simultaneous approximation away from the contact

We use [Trudinger and Wang, The affine Plateau problem](https://arxiv.org/pdf/math/0405541v1), denoted by TW. The ingredients are their graph convention, Lemma 2.3 (no singular Monge–Ampère part for a maximizer), Theorem 6.1 (interior approximation on **convex** subdomains), and the interior estimates of Theorem 4.2. The source normalization of the inhomogeneous equation will not matter. All equations used for estimates have zero right hand side. We give details of the approximation to keep a single smooth function on a whole annulus for taking the Legendre transform.

Fix a large $`R`$, and suppose $`v`$ satisfies (R1) on $`\overline B_{3R}`$ with the same replacement property there. This includes every rescaling above once $`3Rr<b`$, since an affine rescaling multiplies all graph areas by the same positive factor. Fix $`0<a<R`$. Where $`a<|x|<3R`$, $`v`$ is locally affine maximal without a sign restriction. Indeed any compact convex perturbation there can first be mixed with $`v`$ at sufficiently small weight so it stays positive on its support. Concavity of $`A`$ then gives the full comparison. Here concavity follows from concavity of $`\det^{1/m}`$ and $`m\beta<1`$.

Consider the class of convex $`w`$ on $`B_{3R}`$ agreeing with $`v`$ off $`B_{2R}`$, without a sign constraint. For integers $`k\to\infty`$ choose a maximizer $`w_k`$ of
$$
          A(w,B_{2R})-k\int_{B_a}(w-v)^2\,dx .                            \tag{R3}
$$
The class is compact in uniform convergence on $`\overline B_{2R}`$. Outside data bound the functions above by convexity and below by a common supporting plane from outside. This bounds slopes on a neighborhood of $`\overline B_{2R}`$. The area is upper semicontinuous there. For example, with a continuous nonnegative compactly supported weight $`\chi`$ use the infimum over continuous $`g>0`$ of
$$
 \beta\int\chi g\,d{\rm MA}[w]+(1-\beta)\int\chi g^{-\beta/(1-\beta)}\,dx .
$$
It equals the weighted area by scalar minimization against $`dx+{\rm MA}[w]`$, first restricting $`1/N\le g\le N`$ and approximating by continuous functions, then increasing $`N`$. Use local weak continuity of Monge–Ampère measures and let cutoffs decrease to the indicator of the closed ball, whose boundary is Lebesgue null. This also gives a uniform area bound.

Each limit $`w`$ equals $`v`$ on $`\overline B_a`$ by comparison in (R3) with $`v`$. In particular $`w\ge0`$, since a local minimum of a convex function is global. Its area on $`B_{2R}`$ is at least that of $`v`$, hence equal by the assumed replacement property. The functions therefore have equal a.e. determinants on the annulus $`B_{2R}\setminus\overline B_a`$. Otherwise the midpoint would strictly improve the area, by strict concavity of the power $`m\beta`$ applied to $`\det^{1/m}`$. On this annulus both functions are locally affine maximal. For $`w`$, use area equality and the same small-weight argument as for $`v`$.

We spell out the local use of TW here and below. A maximizer with compact interior perturbations on an open region is a maximizer on every ball compactly inside with its own boundary and exterior gradient data, as in TW (2.17). A competitor in their class extends convexly by the old function. Indeed a supporting slope from the ball occurs for the old function in the ball or its closure, so the new supporting plane lies below the old graph on the exterior by checking the boundary along rays from such a minimizing point of the old function minus the slope. A limit of interior supports at each boundary point then gives a supporting plane across the join. The same argument applies with a bounded linear forcing term. Thus TW Lemma 2.3 gives no singular part on the open annulus for either function. Their full Monge–Ampère measures agree there. Boundary equality implies $`w=v`$, also on this annulus. For clarity, if $`w<v`$ somewhere, replace $`v`$ by $`v_\epsilon=v+\epsilon(|x|^2-5R^2)`$. For small $`\epsilon>0`$ the set $`E=\{w<v_\epsilon\}`$ in the annulus is nonempty and relatively compact. Every subgradient of $`v_\epsilon`$ there belongs to the subgradient image of $`w`$ there, by minimizing $`w`$ minus the supporting plane over $`\overline E`$. But the a.e. determinant of $`v_\epsilon`$ exceeds that of $`v`$ by at least $`(2\epsilon)^m`$, contradicting the measure equality. Interchange $`v,w`$ for the other sign. Consequently $`w_k\to v`$ uniformly.

By (R3) the same $`w_k`$ maximizes
$$
              A(w,B_{2R})-\int_{B_{2R}} f_k w,\qquad
              f_k=2k\,1_{B_a}(w_k-v)
$$
in its class. To see it, compare with $`(1-s)w_k+sw`$, use concavity of area, divide by $`s`$ and send $`s\downarrow0`$. Each $`f_k`$ is bounded and measurable. Apply TW Theorem 6.1 with the data of $`w_k`$ on $`B_{3R/2}`$ and convex subdomain $`B_R`$. Choosing a sufficiently close approximant for each $`k`$ gives convex functions $`V_k\to v`$ uniformly on $`B_R`$, smooth with positive Hessian and solving the homogeneous affine maximal graph equation on $`a<|x|<R`$. In this use of Theorem 6.1 one uses its locally uniformly convex approximants from Lemma 6.1, with $`W^{4,q}_{\rm loc}`$ regularity for finite $`q`$ and smoothness wherever the right hand side vanishes. No estimates on $`B_a`$ or uniform estimates in $`\|f_k\|_\infty`$ are used.

## 3. Two determinant bounds

We will obtain bounds on any fixed annulus $`s\le |x|\le S`$, $`0<s<S<\infty`$, by taking $`R`$ sufficiently large and $`a`$ sufficiently small depending only on $`s,S`$ and the data. The estimates apply to all sufficiently close approximants.

For a smooth function $`U`$ with positive Hessian $`H`$, satisfying
$$
       (\operatorname{cof} H):D^2[(\det H)^{\theta-1}]=0,
          \qquad 0<\theta<1,
$$
on a neighborhood of the compact closure of a bounded section $`U<0`$, a gradient bound on the section gives
$$
                     (\det H)^{1-\theta}(-U)^m\le C .                     \tag{R4}
$$
An affine subtraction in $`U`$ is allowed, with the gradient bound after subtraction. Here is the maximum principle calculation following TW Lemma 4.1. Put $`Z=(1-\theta)\log\det H`$, so $`H^{-1}:D^2Z=|\nabla Z|_{H^{-1}}^2`$. At the interior maximum of $`Z+m\log(-U)+\epsilon|\nabla U|^2`$, use $`\nabla Z=-m\nabla U/U-2\epsilon H\nabla U`$. With $`g=\nabla U`$ the traced second derivative gives
$$
 0\ge m(m-1)|g|_{H^{-1}}^2/U^2 +m^2/U
       +\epsilon m(4-2/(1-\theta))|g|^2/U
       +2\epsilon\operatorname{tr}H
       -4\epsilon^2\theta\, g^THg/(1-\theta).
$$
Choose $`\epsilon>0`$ small using the gradient bound. Then $`(-U)\operatorname{tr}H\le C`$ at this maximum, which bounds the maximum after also using a bound on $`\sup(-U)`$, supplied by the section diameter and gradient bound. Exponentiate to obtain (R4). Constants can depend on $`\theta,m`$, the diameter and gradient bound.

Write $`V=V_k`$, $`x`$ in the target annulus, $`p_x=\nabla V(x)`$. The growth sandwich and convexity on larger fixed balls bound $`|p_x|`$ above and away from zero, the latter by $`p_x\cdot x\ge V(x)-V(0)`$. For any compact range $`0<l\le |p|\le L`$, consider
$$
                 V^*(p)=\max_{|y|\le R/2}(p\cdot y-V(y)).
$$
For $`R`$ large, all maximizing points lie in a fixed bounded annulus away from 0. Indeed testing a small positive distance along $`p`$ gives a uniform positive lower bound, since the growth exponent exceeds one. Both sufficiently small and sufficiently large $`|y|`$ fail this test by the two growth bounds with vanishing uniform errors. The same argument confines the points of sufficiently small deficit. Take $`a`$ below this annulus. There is only one maximizer, since a contact segment contradicts positive Hessian there. Thus $`V^*`$ is smooth with positive Hessian on the interior of the slope range and $`\nabla V^*`$ is bounded there. It satisfies the equation of (R4) with $`\theta=1-\beta`$. Indeed compactly supported smooth slope variations on this open range transform by Legendre duality to smooth graph variations inside the free region. Change variables $`p=\nabla V(y)`$ to transform the primal area to $`\int(\det D^2 V^*)^{1-\beta}\,dp`$. Its first variation gives this equation by the divergence-free cofactor identity. Both changes can be done on small patches with a collar left unchanged. This computes the dual exponent directly.

For the primal estimate take $`U(y)=V(y)-V(x)-p_x\cdot(y-x)-\delta`$. Its negative section lies compactly inside the smooth annulus for fixed small $`\delta>0`$ by the deficit argument with $`p=p_x`$. Gradients are bounded there by convexity and the growth bounds on a larger ball. For the dual estimate use
$$
                     U(p)=V^*(p)+V(x)-p\cdot x-\delta .
$$
Before choosing the full slope range, bound the latter section away from zero using $`V^*(p)\ge -V(0)`$ and $`V(x)-V(0)\ge c_0>0`$. Bound it above in radius by testing $`y=x+p/|p|`$ in $`V^*`$, with $`V(y)`$ uniformly bounded there. Thus $`l,L`$ can be fixed with slack to include both the $`p_x`$ and all dual sections, before choosing $`R,a`$. At $`x,p_x`$ the respective section functions equal $`-\delta`$. Apply (R4) in both cases. Since the two Hessians there are inverse matrices, this proves
$$
                          C_1^{-1}\le\det D^2 V(x)\le C_1 .                \tag{R5}
$$
Pass to the limit at fixed $`v`$ using local weak continuity of Monge–Ampère measures. Both bounds hold as measure inequalities on the open annulus, with constants independent of the member and small scale. They also pass to limits of the rescaled functions.

## 4. Compactness and the wall application

For a target annulus, say $`1/4\le |x|\le4`$, choose a larger bounded open annulus about 0 containing the closures of all small sections at these points formed by subtracting any support and a sufficiently small fixed height. This uses exactly the growth and deficit argument above, valid also for subgradients. Obtain (R5) on that larger annulus by first allowing $`R`$ larger still. On each such convex section the full determinant bounds and [Caffarelli localization, as stated by De Philippis and Figalli, Proposition 2.17](https://people.math.ethz.ch/~afigalli/lecture-notes-pdf/The-Monge-Ampere-equation-and-its-link-to-optimal-transportation.pdf#page=17) imply singleton contact. A nontrivial contact would be compactly interior and have an extreme point there. This proves strict convexity locally in the target annulus, for the rescalings and their limits.

The rescalings are locally affine maximal there. By TW Theorem 6.2 on smaller balls, or the strictly convex regularity theorem recalled in [Sheng, Trudinger and Wang, Proposition 2.1](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=3), they are smooth and locally uniformly convex. Positive determinant follows also by continuity from (R5). The rescalings at scales tending to zero are precompact locally uniformly by the growth bounds and convexity. Any converging sequence therefore has a strictly convex limit on each small ball compactly in the target annulus. On still smaller closed balls their moduli of strict convexity are uniformly bounded below at every fixed positive separation. Otherwise pass to limits of points and bounded supporting slopes and get a nontrivial limiting contact, or for a finite initial segment use strict convexity on the containing ball. Thus TW Theorem 4.2 with zero right hand side gives uniform $`C^{4,\alpha}`$ estimates on a finite cover of $`1/2\le|x|\le2`$. Together with (R5) this gives a uniform positive lower Hessian bound as well. If a uniform conclusion for all sufficiently small scales failed one could choose a contradicting sequence with scales tending to zero. Undo the rescaling for (R2). The same proof on each fixed annulus and diagonal extraction give the asserted $`C^4`$ convergence and equation, hence smoothness by interior elliptic regularity.

For the application use Note [C1](C1-Contacts.md), (1) and the uniform graph patches in its proof. At a facet barycenter, every maximizing graph has the stated uniform growth in tangential coordinates. A small fixed disk projects into the facet interior, admits full columns from the facet to a fixed positive height inside the wall, and the opposite fiber endpoint of the optimizer stays uniformly above that height, reducing the height if needed. A nonnegative replacement on a smaller ball agreeing in a collar has its maximum bounded by the maximum on the sphere, hence fits in the columns. The extended lower graph is convex by local convexity, the old upper graph stays unchanged, and maximality gives the required area comparison. Fixed nonsingular affine images preserve this argument using the corresponding affine coordinates.

## Reproduction and limits

The essential order is the large ball, the small excluded ball, the approximation at a fixed penalty, and then the penalty limit. The penalty confines the error to the small ball in the **equation**, which allows one smooth primal approximation for every optimizing point on a compact slope range. Approximating separately on small balls would not give that assertion. In the dual equation the power on the determinant inside the second derivative is $`-\beta`$, obtained from the dual area exponent $`1-\beta`$. For a quadratic with positive definite Hessian both equations hold and both section estimates reduce to inverse determinants. At linear growth the deficit test against 0 can fail. The argument does not resolve that case.

The local smoothness mechanism is closely related to Sheng, Trudinger and Wang, Lemma 2.3. We use simultaneous approximation on convex domains to avoid any issue about applying their criterion to a nonconvex neighborhood of the contact union. TW is arXiv:math/0405541v1, PDF. The Sheng–Trudinger–Wang author PDF is.

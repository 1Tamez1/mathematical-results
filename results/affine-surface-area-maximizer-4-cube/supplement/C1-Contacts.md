# Note C1. Facet contacts of affine area maximizers in boxes and simplices

## Claim and scope

Let $`d=m+1\ge4`$, $`\beta=1/(m+2)`$, $`b=m\beta`$. Let $`K`$ be the unit cube $`[-1,1]^d`$ or a fixed regular simplex. Let $`M`$ maximize
$$
  \Omega(M)=\int_{\partial M}\kappa^\beta\,dS
$$
over all compact convex subsets of $`K`$, using a.e. generalized curvature and zero value on thin sets. Assume $`M`$ has all the reflection symmetries of $`K`$. The passage to **every** maximizer uses Projection, listed separately below. All estimates are uniform over this family for fixed $`K,d`$.

Each facet meets $`M`$ at its barycenter alone. Put this point at 0, write $`z`$ for the inward normal coordinate from the facet, and $`x\in\mathbb R^m`$ for tangential coordinates. Write the lower graph of $`M`$ near 0 as $`z=u(x)`$. There are positive constants $`c,C,r`$ such that
$$
 c|x|^{m^2/2}\ \le\ u(x)\ \le C|x|^{m^2/2} \qquad(|x|<r).                  \tag{1}
$$
Equivalently, with outer normal $`n`$, the translated support obeys
$$
 c|p|^{m^2/(m^2-2)}\le h_M(n+p)\le C|p|^{m^2/(m^2-2)}
                  \qquad(p\perp n,\ |p|<r).                              \tag{2}
$$
Both conclusions transfer to nonsingular affine images, with constants adjusted. In 4D the exponents are $`9/2`$ and $`9/7`$. Every coordinate projection of a cube maximizer has (2) along its tangential directions at each surviving pole. The estimates do not identify a leading coefficient, prove uniqueness, or assert an expansion of the second derivatives.

## Geometry and uniformly bounded graph patches

We use standard affine covariance with factor $`|\det T|^b`$ for a linear map $`T`$, compactness and upper semicontinuity of affine area, and the graph formula
$$
 A(w,E)=\int_E (\det D^2_{\rm ae} w)^\beta\,dx.
$$
We use positivity of curvature a.e. on each maximizing surface, as in Rigidity §1. To recall the argument, center an interior origin and perturb the gauge $`P`$ to $`P+t|\cdot|`$ for $`t>0`$. This gives an inner competitor. On each hemisphere the integrand in $`y`$ coordinates for the parametrization $`(y,\pm1)/\phi`$, $`\phi=P(y,\pm1)`$, is $`\phi^{-m}(\det D^2_{\rm ae}\phi)^\beta`$. The weight decreases by at most a relative $`O(t)`$. On the set of singular a.e. Hessians the determinant power gains at least $`t^b(\det D^2 |(y,1)|)^\beta`$, positive everywhere for $`t>0`$, and elsewhere cannot decrease. Since $`b<1`$, maximality gives a null singular set. In particular no positive-area facet of $`M`$ is possible.

Some facet must be touched by scaling, hence all are touched by symmetry. Its stabilizer acts on the tangent space by signed permutations for the cube or the standard permutation action on the zero-sum subspace of $`\mathbb R^{m+1}`$ for the simplex. Each action has no fixed vectors and is irreducible. Indeed differences with a reflected or transposed vector give a coordinate vector or coordinate difference and the orbit spans. Thus the convex hull of each unit-vector orbit contains a ball of fixed radius $`\eta>0`$ about 0. The orbit has mean zero and spans, and the inradius has a positive minimum by continuity. Any contact other than 0 would therefore give a facet of $`M`$. This also proves that the contact points are the indicated centers.

All such $`M`$ contain the convex hull of those centers. In particular a ball around the center of the wall and a fixed open patch of tangential coordinates around 0 on which the upper fiber endpoint is bounded away from 0 are available. The latter follows since the wall center projects to the facet center. The family of symmetric maximizers is compact, so the caps $`z\le a`$ shrink to 0 uniformly as $`a\downarrow0`$, by the singleton assertion applied to any Hausdorff limit. We may thus take one $`a_0>0`$ such that the cap is entirely in the graph patch, away from other facets, for $`0<a\le a_0`$. All convex replacements of the lower graph that agree in an outer collar, have height $`O(a)`$ there and stay nonnegative are admissible for sufficiently small $`a`$. Indeed the lower graph remains convex by local convexity and the upper graph is unchanged. For bounds depending on a fixed replacement we take $`a`$ sufficiently small.

Set
$$
 D_a=\{x:u(x)\le a\},\quad R_a=\max_{D_a}|x|,\quad I_a=A(u,D_a).
$$
Here and below graph levels are positive unless stated otherwise. Their boundaries are null, since convexity and $`u(0)=0`$ give strict decrease under contraction to 0. By the orbit argument,
$$
 B_{\eta R_a}\subset D_a\subset B_{R_a}.                                  \tag{3}
$$

## Two area bounds and a boundary layer

For every such $`a`$,
$$
 c(a R_a^m)^b\le I_a\le C(a R_a^m)^b,
 \qquad I_a\ge c a.                                                        \tag{4}
$$
The first lower estimate uses a local replacement, as in the section argument of Corners. In $`D_a`$ replace $`u`$ by its maximum with $`a(1/4+|x|^2/(8R_a^2))`$. This agrees with $`u`$ in a collar. On $`D_a/8`$ it is quadratic. Its area there is at least $`c a^{m\beta}R_a^{m-2m\beta}=c(aR_a^m)^b`$, giving the bound by maximality.

For the upper estimate rescale to $`v(y)=u(R_a y)/a`$ on $`D=D_a/R_a`$. The affine area factor from normalized to original is $`(aR_a^m)^b`$. For any convex $`0\le v\le1`$ on a convex domain between $`B_\eta`$ and $`B_1`$ and any measurable $`E\subset D`$, one has
$$
                         A(v,E)\le C |E|^\beta .                            \tag{5}
$$
Indeed the portion within distance $`t`$ of the boundary has volume $`O(t)`$, by contracting $`D`$ by the factor $`1-t/\eta`$ for $`t<\eta`$. At distance at least $`t`$, subgradients are bounded by $`1/t`$, so the integral of the a.e. Hessian determinant there is at most $`C t^{-m}`$ by the Monge–Ampère measure bound. Hölder gives $`C t^{1-\beta-m\beta}=C t^\beta`$ on layers with distance between $`t`$ and $`2t`$. Sum the dyadic layers at distances up to $`|E|`$, and on the rest use $`|E|^{1-\beta}|E|^{-m\beta}`$. Large $`|E|`$ are covered by the same uniform whole-domain bound.

For the other lower bound truncate at $`z=a`$. Exactly $`I_a`$ is lost, since the replacement is a flat face with a null rim. Refit the truncated wall to $`K`$. In the cube stretch the normal coordinate about the opposite facet by $`H/(H-a)`$, with $`H=2`$. In the simplex dilate about the opposite vertex by this factor, using altitude $`H`$. Maximality gives
$$
 I_a\ge \Omega(M)\,[1-(1-a/H)^{\sigma}],\qquad
 \sigma=b\ \text{for the cube},\quad \sigma=db\ \text{for the simplex}.
$$
This proves (4). In particular
$$
                R_a\ge c a^\gamma,\qquad \gamma=2/m^2.                    \tag{6}
$$

There is also a fixed $`0<\delta<1`$ and $`0<\rho<1`$ such that
$$
                         |D_{\delta a}|\le \rho |D_a|.                    \tag{7}
$$
The upper bound in (4) gives $`I_{\delta a}\le C\delta^b(aR_a^m)^b`$. Choose $`\delta`$ so small that this is at most half the lower bound for $`I_a`$. Apply (5) to the normalized difference of the two sections. Its volume is bounded below, proving (7).

## Blow-up when the normalized price is small

Take any sequence, allowing different maximizing bodies, with $`a_j\le a_0`$ and
$$
 R_j=R_{a_j},\qquad R_j/a_j^\gamma\longrightarrow\infty .
$$
Necessarily $`a_j\to0`$, $`R_j\to0`$. Set $`v_j(y)=u_j(R_j y)/a_j`$. The functions lie between 0 and 1 on $`B_\eta`$, hence a subsequence converges uniformly on compact subsets of this ball to a nonnegative convex $`v`$ with $`v(0)=0`$, invariant under the facet group. By (7), the zero set of $`v`$ has measure zero. Indeed on a smaller closed ball it lies for all sufficiently large $`j`$ in the normalized section of level $`\delta^N`$, of volume $`\le |B_1|\rho^N`$, for each fixed $`N`$. By invariance the zero set consists of 0 alone. Fix a positive $`s`$ so small that
$$
                P=\{v<s\}\Subset B_\eta .
$$
This is possible by positivity on an interior sphere and convexity on rays.

We claim that $`v`$ is affine maximal on $`P`$, in the sense of all convex perturbations with compact support there. To see the scale of the constraint, a bounded replacement of $`v_j`$ on a fixed compact subset of $`P`$ that preserves convexity and matches it in a collar costs at most
$$
          O\left(\frac{a_j}{(a_jR_j^m)^b}\right)
            =O\left((a_j^\gamma/R_j)^{mb}\right)=o(1)                      \tag{8}
$$
in normalized **allowed increase** of area. Even a negative new minimum is allowed in this comparison. The modified body stays behind all other facets and behind $`z=-B a_j`$ for fixed $`B`$. The inverse refit from the enlarged wall has area factor $`(1+B a_j/H)^{-\sigma}`$. Global maximality bounds the unnormalized increase by $`\Omega(M_j)[(1+B a_j/H)^\sigma-1]`$. This proves (8).

Here is the gluing argument to pass to the limit. Let $`w`$ be convex with $`w=v`$ off a compact subset of $`P`$, and choose $`\theta<s`$ above the values of $`v`$ on this compact set. Set $`L=\{v\le\theta\}`$. For small $`\epsilon>0`$, $`w=v`$ on $`v\ge\theta-4\epsilon`$ in $`P`$, and $`\theta-4\epsilon>0`$. Define
$$
 K_\epsilon=\{v\le\theta-3\epsilon\},\quad
 Z_\epsilon=\{\theta-\epsilon\le v\le\theta\},\quad
 w_t=(1-t)w+t(\theta-2\epsilon)\quad(0<t<1).
$$
On $`K_\epsilon`$, convexity and the boundary equality give $`w\le\theta-3\epsilon`$, so $`w_t\ge w+t\epsilon`$. On $`Z_\epsilon`$, $`w_t\le v-t\epsilon`$.

Let $`T_j`$ be the supremum of all affine supports to $`v_j`$ based at points of $`Z_\epsilon`$. Then $`T_j\le w+o(1)`$ uniformly on $`L`$ in the one-sided sense. Indeed slopes are uniformly bounded there. Every limit of these supports supports $`v`$ at a point of the belt, and hence supports $`w`$ on $`P`$, since $`v=w`$ in a neighborhood of that point. A contradicting sequence of evaluation points and supports would have a converging subsequence. It follows that
$$
                   \max(T_j,w_t)\quad\text{on }L
$$
equals $`v_j`$ on $`Z_\epsilon`$ and $`w_t`$ on $`K_\epsilon`$, for all large $`j`$. Use this as a replacement, leaving $`v_j`$ alone elsewhere. It is convex by collar agreement and is uniformly bounded on $`L`$. Thus by (8) and nonnegativity of the remaining area,
$$
 (1-t)^b A(w,K_\epsilon)\le\limsup_j A(v_j,L)\le A(v,L).                   \tag{9}
$$
For the last inequality only interior upper semicontinuity on a **fixed compact set** is needed. The Monge–Ampère measures converge weakly on compact subdomains. For a continuous nonnegative compactly supported weight $`\chi`$, the integral of the a.e. density to power $`\beta`$ against $`\chi\,dx`$ equals the infimum over continuous $`g>0`$ of
$$
 \beta\int \chi g\,d{\rm MA}+(1-\beta)\int\chi g^{-\beta/(1-\beta)}\,dx .
$$
The scalar tangent formula gives this by clipping the pointwise minimizer against $`dx+{\rm MA}`$, then approximating by continuous functions on its clipped range. Thus use of the full measure introduces no singular cost in the infimum. Take cutoffs decreasing to $`1_L`$. This proves the claimed semicontinuity. Now take $`t\downarrow0`$ and $`\epsilon\downarrow0`$ in (9). The boundary of $`L`$ is null for graph area, and $`w=v`$ off $`L`$. This proves affine maximality.

## The small-scale contradiction

We verify the hypothesis needed for a local regularity theorem. If $`v`$ had any nonzero subgradient at 0, the orbit of this subgradient would give $`v(y)\ge c|y|`$. Lipschitz continuity on a smaller ball would also give $`v(y)\le C|y|`$. Sections $`E_h=\{v\le h\}`$ would have radius comparable to $`h`$ and contain $`B_{c'h}`$. The same compactly supported quadratic replacement as in (4), now by local maximality, yields
$$
 A(v,E_h)\ge c h^{(m+1)b}.
$$
Yet Hölder gives $`A(v,E_h)=o(h^{m(1-\beta)})`$, since $`\det D^2_{\rm ae} v`$ is integrable locally and the sections shrink to a point. This uses only the a.e. density, even if the full measure has an atom. The exponents coincide. Hence $`v`$ is differentiable at 0 with gradient 0.

By [Sheng, Trudinger and Wang, Lemma 2.3 and Proposition 2.1](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=5), $`v`$ is smooth with positive definite Hessian near 0. Indeed take a smaller positive section compactly contained in $`P`$ as their domain. On each ray the homogeneous extension of its constant boundary value is strictly above $`v`$ in the punctured interior. Equality would force linearity to the boundary along that ray by convexity, contradicting the zero derivative at 0 and positive boundary value. No assertion concerning a uniformly convex **wall** enters here.

For the normalized sequence considered above there is consequently some fixed integer $`k\ge1`$ such that, eventually along this subsequence,
$$
              R_{2^{-k}a_j}\le \tfrac12\, 2^{-k\gamma}R_{a_j}.              \tag{10}
$$
In fact the limiting function is at least $`c|y|^2`$ near 0. For sufficiently large fixed $`k`$, on the sphere of radius $`2^{-k\gamma}/2`$ this exceeds $`2^{-k}`$, since $`2\gamma<1`$. Uniform convergence on this sphere and convexity along rays give (10).

There are therefore finite $`Q_0,N`$ such that whenever $`Q(a)=R_a/a^\gamma>Q_0`$, at least one $`1\le k\le N`$ gives $`Q(2^{-k}a)\le Q(a)/2`$. Otherwise choose a sequence with $`Q(a_j)>j`$ and no such $`k\le j`$, contradicting (10). Starting at $`a_0`$, use such a step above the threshold and a halving below it. The selected values of $`Q`$ stay bounded by $`\max(Q(a_0),2^\gamma Q_0)`$, and on intervening scales the bound grows by at most $`2^{N\gamma}`$ by monotonicity of the section radius. This proves $`R_a\le C a^\gamma`$. With (3) and (6) it proves (1).

Finally $`h_M(n+p)=\sup_x(p\cdot x-u(x))`$ in translated coordinates. For small $`p`$ only the fixed patch contributes by uniqueness of the contact and compactness. Optimizing the two scalar power bounds along rays proves (2). After an affine change the inverse transpose on normals changes tangential perturbations by a nonsingular linear map modulo the original normal, with bounded positive normal coefficient near the new pole. Homogeneity therefore preserves (2), and local graph duality gives (1).

## Sources, checks and limits

* The graph convention and local maximality agree with [Trudinger and Wang, The affine Plateau problem, §2](https://arxiv.org/pdf/math/0405541#page=8), arXiv version. We used the compact interior form of semicontinuity with a proof above.
* The cited external local regularity input is [Enclosed convex hypersurfaces with maximal affine area](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf), author PDF, pp. 3, 5–6. We invoke Lemma 2.3 in its stated general graph dimension and Proposition 2.1, not the global regularity theorem restricted to ambient dimension three.
* Compactness §1 and Rigidity §1 give the standard compactness and positivity inputs. The quadratic competitor parallels Corners (C13). No corner regularity or Wulff differentiation is assumed.
* For removal of the symmetry hypothesis use Projection §§1–3, relying on Rigidity above and Hessian (N7). Each reflecting symmetry carries the maximizer to another with identical projection along the reflection line. Signed coordinate reflections and swaps generate the cube group. Transpositions act as reflections on the zero-sum subspace for the regular simplex.
* To check the argument, retain the boundary layer in (5), the volume loss (7) before taking limits, both signs of replacements in (8), and the outside tangents in (9). Uniform convergence without gluing does not prove local maximality. At $`m=2`$, $`2\gamma=1`$ and the contradiction in (10) fails. No planar or ambient 3D conclusion is inferred here.

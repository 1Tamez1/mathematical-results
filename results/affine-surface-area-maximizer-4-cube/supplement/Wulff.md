# Note Wulff. Supporting-plane variations at rough enclosed maximizers

This note obtains a positive measure on the actual contact normals of each maximizing body. The variation allows **any smooth function** of the normal, even though adding it to a support function can destroy convexity. In the cube and simplex the measure is completely prescribed. No uniqueness theorem or smoothness of the wall is assumed.

Let $`d=m+1\ge3,\ \beta=1/(m+2),\ \alpha=1-\beta,\ b=m\beta,\ k=m\alpha=db`$. Use ordinary spherical area $`\omega`$. Write $`H(h)=\nabla^2_S h+h I`$. For any body N write $`S_N`$ for the full surface area measure in normal directions, $`P(N)=S_N(\mathbb S^m)`$. Use $`f_N`$ for its absolutely continuous density. Then
$$
 f_N=\det H(h_N)_{\rm ae},\qquad \Omega(N)=\int f_N^\alpha\,d\omega .
$$
The determinant here is taken on the a.e. Hessian, before integration. See [Böröczky, Figalli and Ramos, Remark 8.2.3](https://www.renyi.hu/~carlos/Book-Brunn-Minkowski.pdf#page=325) and [the affine surface area formula](https://www.renyi.hu/~carlos/Book-Brunn-Minkowski.pdf#page=393). We also use the polynomial expansion of surface area measures, mixed volume symmetry, nonnegativity and continuity of mixed coefficients as in [§8.3](https://www.renyi.hu/~carlos/Book-Brunn-Minkowski.pdf#page=333).

## 1. Statement

Let M be an enclosed maximizer in K. Assume $`\partial M`$ is $`C^1`$. This assumption is supplied by [Corners (C10)](Corners.md) in dimensions $`3,4,5`$. Set
$$
        h=h_M,\quad B=H(h)_{\rm ae},\quad D=\det B,\quad
          s=D^{-\beta}\ {\rm on}\ \{D>0\},\quad s=0\ {\rm elsewhere}.
$$
For a smooth function $`\phi`$ and small signed t let
$$
      W_t=\{x:u\cdot x\le h(u)+t\phi(u)\quad(u\in\mathbb S^m)\}.
$$
Then one has the two-sided derivative
$$
   \left.\frac{d}{dt}\Omega(W_t)\right|_{0}
       =\alpha\int s\,\operatorname{cof} B:H(\phi)\,d\omega
       =\int \phi\,d\lambda ,                                              \tag{W1}
$$
where $`\lambda`$ is a finite **nonnegative** measure satisfying
$$
   \operatorname{supp}\lambda\subseteq\{h=h_K\},\qquad
   \int u\,d\lambda=0,\qquad
                  \int h\,d\lambda=k\Omega(M).                             \tag{W2}
$$
The proof of the differentiability assertion uses just a $`C^1`$ boundary with local $`W^{2,1}`$ graphs, positive a.e. Gauss curvature and bounded a.e. Gauss curvature. The contact and sign conclusions use optimality. No positive lower bound on the Gauss curvature, no $`C^1`$ regularity of h and no assertion about the singular part of its Hessian are required.

## 2. Recovering the first ordinary mixed area

By [Rigidity §1](Rigidity.md) the a.e. Gauss curvature on M is positive, and by [Hessian (N7)](Hessian.md) the homogeneous gauge and the boundary graphs have locally integrable weak second derivatives off zero and on chart interiors respectively. For the upper curvature bound, take any face cut out by an outer normal u. Every point of that face has unique normal u by $`C^1`$. By compactness, throughout a sufficiently shallow cap all normals have scalar product at least $`1/2`$ with u. The face projects inside the projection domain along u, as a point projecting to its edge would have a horizontal normal. The same holds for a sufficiently shallow closed cap. Its upper graph has bounded slope on a convex domain and constant boundary value at the base level of the cap. Reflect the graph and use [Sheng, Trudinger and Wang, Lemma 3.2, (3.6)](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=8) in its interior as in [Corners (C12)](Corners.md). This bounds its a.e. Hessian determinant on the inner half cap. A finite cover gives $`\kappa\le C`$ a.e. We do not infer a reciprocal lower bound for $`\kappa`$ or use a claim on a singular Monge–Ampère measure from this lemma.

Here are two ordinary area identities needed below.
$$
 \begin{split}
   S_M&=D\,d\omega,\qquad D^{-\beta}\le C\ \text{a.e. on }D>0,\\
     \left.\frac{d}{dt}P(M+t\mathbb B)\right|_{0+}
        &=\int_{\{D>0\}}\operatorname{tr}\operatorname{cof}B\,d\omega ,
 \end{split}                                                                \tag{W3}
$$
where $`\mathbb B`$ is the Euclidean unit ball. For the first identity use the area formula for the Gauss map on the countably Lipschitz pieces where it has positive a.e. Jacobian $`\kappa`$. They cover surface-almost all points. In local convex graphs the gradient at second-order points is differentiable relative to differentiability points, by taking difference quotients of the quadratic expansion at small multiples of the distance and using convexity. Bounded difference quotients on common small balls give the countable pieces. Almost every normal has just one supporting point. Thus the pushforward of ordinary surface area is absolutely continuous and $`D=1/\kappa`$ at the inverse pair. The inverse radii B have eigenvalues $`1/\kappa_i`$ for the principal curvatures $`\kappa_i`$ there. This follows as well by taking the Legendre transform of the positive quadratic expansion in a graph chart. The inverse claims are only needed on $`\{D>0\}`$ up to a null set there.

For the second identity first note that the derivative on the left equals the surface integral of $`\sum_i\kappa_i`$, the sum with no division by m. For smooth strictly curved bodies this is the Jacobian of the outer parallel map to first order. For M approximate its homogeneous gauge by rotation convolution plus a vanishing positive ball gauge. The spherical gauges converge in $`C^1`$ and $`W^{2,1}`$ simultaneously, by the already established regularity. Their reciprocal radial parametrizations have the same convergence. In finitely many buffered sphere charts the area element times the trace of the shape operator is linear in second derivatives of the parametrization with coefficients depending continuously on first derivatives with uniformly invertible metric. Thus the integrals converge. The derivatives of the ordinary area polynomials converge as well by Hausdorff continuity of their coefficients. This proves the integral identity for M. Changing variables using the preceding inverse pairs gives the second line of (W3), since $`\operatorname{tr}\operatorname{cof}B=D\sum_i\kappa_i`$.

All elementary symmetric functions of B are integrable, by expanding $`\det(B+I)`$ and bounding its integral by $`P(M+\mathbb B)`$. For any smooth support g of a body G, $`P(M+tG)\ge\int\det(B+tH(g))`$ for $`t\ge0`$, with equality at zero. Thus the right derivative of the left side is at least $`\int\operatorname{cof} B:H(g)`$. By (W3) equality holds for the ball and
$$
               \operatorname{cof}B=0 \quad\text{a.e. on }\{D=0\}.           \tag{W4}
$$
Indeed the ball inequality uses the integral over **all** normals and the cofactor is positive semidefinite. Now write a large constant support as $`g+(R-g)`$ with $`R-g`$ also a smooth support. Both derivative differences are nonnegative and their sum is zero by linearity. Therefore
$$
 \begin{split}
   P(M+tG)&=P(M)+t\int\operatorname{cof}B:H(g)+O_g(t^2),\\
   S_{M+tG}^{\perp}(\mathbb S^m)&=O_g(t^2).                                \tag{W5}
 \end{split}
$$
Here and below integrals in normal coordinates without another measure use $`d\omega`$. For the second assertion subtract the polynomial integral of the a.e. determinant. This argument locates the regularity needed at first order. Omitting possible singular terms at that order without (W3) would give no justification for (W5).

## 3. What is lost in taking the Wulff shape

Take $`t>0`$. Fix $`c>0`$ large so $`g=\phi+c`$ is a smooth support of a body G. Write $`h_t=h_{W_t}`$,
$$
 E_t=\{u:h_t(u)=h(u)+t\phi(u)\},\qquad R_t=\mathbb S^m\setminus E_t,
 \qquad L_\phi=\operatorname{cof}B:H(\phi).
$$
We claim
$$
  \|h_t-h-t\phi\|_\infty=o(t),\quad
  S_{W_t}^\perp(\mathbb S^m)=O(t^2),\quad
                         \int_{R_t}D\,d\omega=o(t).                         \tag{W6}
$$

Translate to an interior origin. Then $`h+t\phi`$ is uniformly positive. At the support point in direction u, the normal u of $`W_t`$ is a nonnegative linear combination of at most d active constraint normals $`u_i`$. Indeed the active normals form a compact set lying strictly in one open hemisphere by positivity, so their cone is closed. If u were outside the cone, strict improvement in direction u with nonpositive scalar products against the active normals would be possible by separation. A small perturbation toward the origin makes those products strictly negative, preserving improvement. Compactness then permits a small feasible step, a contradiction. Use conic Carathéodory. Thus with $`u=\sum a_i u_i`$ one has $`h_t(u)=\sum a_i(h+t\phi)(u_i)`$, and $`\sum a_i`$ is uniformly bounded. Also $`h_t\to h`$ uniformly by comparison with homotheties. Along any converging sequence of directions, coefficients and normals as $`t\to0`$, equality in the limiting support inequality implies all positive limiting summands support M at the same point as the limiting u. By $`C^1`$ their normals equal u and the limiting coefficients sum to one. Hence $`\sum a_i\phi(u_i)-\phi(u)=o(1)`$ uniformly. Since $`\sum a_i h(u_i)\ge h(u)`$, this proves the first assertion.

Set $`U_t=W_t+tc\mathbb B,\ N_t=M+tG`$. Then $`U_t\subseteq N_t`$, with equal supports on $`E_t`$ and distance $`o(t)`$. Their ordinary surface areas therefore differ by $`o(t)`$, using a common inner ball, homotheties and monotonicity of ordinary area. Subtract the contribution of the ball to $`P(U_t)`$ using continuity of the first polynomial coefficient as $`W_t\to M`$. By (W5),
$$
                      P(W_t)=P(M)+t\int L_\phi+o(t).                        \tag{W7}
$$

The full area measure of $`W_t`$ is supported on $`E_t`$, since a regular boundary point has an active constraint with its unique normal. Moreover, on any Borel subset of $`E_t`$,
$$
                          S_{W_t}\le S_{U_t}\le S_{N_t}.                     \tag{W8}
$$
The first domination is the positive parallel-body expansion of the area measure. For the second, the support face of $`U_t`$ is included in that of $`N_t`$ at each such normal, and exceptional points of nonunique normal on either boundary are surface null. This proves domination restricted to the indicated set. It need not hold on the entire sphere. The second assertion of (W6) now follows from (W5).

At almost every density point of $`E_t`$ the a.e. Hessian of $`h_t`$ equals that of $`h+t\phi`$. Indeed subtract the two second-order expansions and take sequences in the equality set approaching from all directions. Hence the ordinary area density there is
$$
 D_t=\det(B+tH(\phi))=D+t L_\phi+O(t^2 G_0),
$$
with $`G_0\in L^1`$ independent of t, a constant times one plus the elementary symmetric functions of B. The last polynomial expansion makes sense everywhere a.e., though its determinant need be nonnegative only on the equality set. Comparing (W7) with the integral over $`E_t`$ plus the singular area gives
$$
                       \int_{R_t}D=-t\int_{R_t}L_\phi+o(t).
$$
Thus $`\int_{R_t}D=O(t)`$. The integrable function $`L_\phi`$ vanishes a.e. on $`D=0`$ by (W4), so $`\int_{R_t}|L_\phi|\to0`$ by absolute continuity with respect to $`D\,d\omega`$. This proves the last assertion of (W6).

## 4. Affine area and the measure identity

Only $`E_t`$ contributes to $`\Omega(W_t)`$. Its omitted initial cost is $`\int_{R_t}D^\alpha=o(t)`$ by bounded s on $`D>0`$. On $`E_t\cap\{D>0\}`$ one has
$$
       |D_t^\alpha-D^\alpha|\le D^{-\beta}|D_t-D|
                                      \le C t(|L_\phi|+tG_0).
$$
This follows from $`|x^\alpha-1|\le |x-1|`$ for $`x\ge0`$. On $`E_t\cap\{D=0\}`$, (W4) gives an integrated contribution at most $`C t^{2\alpha}\int G_0^\alpha=o(t)`$. On $`D>0`$ the difference quotient of the positive part of the polynomial determinant to the power $`\alpha`$ converges pointwise to $`\alpha s L_\phi`$ with the same integrable bound. Dropping $`R_t`$ does not affect that limit by (W6) and absolute continuity on $`D>0`$. Replacing $`\phi`$ by its negative proves the two-sided formula (W1).

If $`\phi\le0`$, the positive-t variation stays in M, hence the derivative is nonpositive. This positive linear functional on smooth functions is bounded in the uniform norm by its value on one and therefore gives a finite positive measure. On every open region $`h<h_K`$ both signs of compactly supported smooth tests are feasible for small t. This gives the contact support. Linear functions have $`H(\phi)=0`$, giving the balance in (W2).

Finally, if smooth $`\phi\ge h`$, the bodies $`(1+t)W_{-t/(1+t)}`$ are feasible for small positive t because their defining support bounds are $`(1+t)h-t\phi\le h`$. By homogeneity and (W1), $`\int\phi\,d\lambda\ge k\Omega(M)`$. For smooth $`\phi\le h`$ instead use $`(1-t)W_{t/(1-t)}`$ to obtain the reverse inequality. Smooth approximation of h from above and below gives (W2). This step avoids inserting a possibly nonsmooth support directly into (W1).

## 5. A necessary equation for the 4D cube and simplex

For a polytope K described by unit facet normals $`n_i`$ and offsets $`a_i`$, (W2) has
$`\lambda=\sum_i\lambda_i\delta_{n_i}`$, since any wall normal at a common point must be the unique normal there of M, ruling out edges. Equivalently a variation vanishing at every facet normal is feasible in both directions. For any matrix B' the coefficients satisfy
$$
 b\Omega(M)\operatorname{tr} B'\ \le\
   \sum_i\lambda_i\max_{x\in F_M(n_i)} n_i\cdot B'x ,
               \qquad F_M(u)=\{x\in M:u\cdot x=h(u)\}.                      \tag{W9}
$$
Choose smooth $`\phi`$ taking values strictly above those maxima on the finite set of normals. Then $`(I+tB')W_{-t}\subset K`$ for small positive t. If not, a violating sequence would give a fixed facet and $`x_t\in W_{-t}`$ converging along a subsequence to an old contact there, with $`n_i\cdot B'x_t>\phi(n_i)`$ by the defining constraint, a contradiction. Differentiate using affine covariance and (W1), then take the values down to the maxima.

For $`K=[-1,1]^d`$, (W2) balances the two weights on each coordinate axis. Testing (W9) with both signs of the projection matrix onto that axis gives their sum $`b\Omega(M)`$, because a positive weight forces $`h(n_i)=1`$ there. Thus for **every** maximizer in the 4D cube, writing $`b=3/5,\ \alpha=4/5`$,
$$
 \boxed{\quad
   \tfrac45\int_{\mathbb S^3}s\,\operatorname{cof}B:H(\phi)\,d\omega
      =\frac{3\Omega(M)}{10}\sum_{j=1}^4[\phi(e_j)+\phi(-e_j)]
                       \qquad(\phi\in C^\infty). \quad}                    \tag{W10}
$$
At a simplex centered at its ordinary centroid, $`\sum_i n_i/a_i=0`$ by evaluating the sum against each vertex. This is the only dependence up to scale, so (W2) gives $`\lambda_i a_i=k\Omega(M)/(d+1)`$. Equations for polytope walls are nonlinear distributional equations in h. Common values of the right side do not imply common solutions without an injectivity or comparison theorem.

## 6. Reproduction and potential failure points

First check the mixed area bound in the ball direction, before splitting into smooth summands. In (W8) check the entire touching face and keep the restriction to $`E_t`$. Tracking the derivative requires $`o(t)`$ in (W6). On $`\{D=0\}`$ the vanishing cofactor gives the power $`2\alpha>1`$. Finally test (W10) against the smooth functions $`1,u_j,u_i u_j`$ or any function supported off the eight coordinate poles. A nonzero unaccounted first mixed singular term would invalidate (W5). Smooth support perturbations used as if they were automatically convex could invalidate both signs of the contact equation.

The Hessian estimate of Note [Hessian](Hessian.md) is for the linear Hessian of primal graphs. It does not assert absolute continuity of all curvature measures. The proof uses only that linear estimate, the $`C^1`$ input of Corners and the cited a.e. determinant bound, with positive curvature a.e. from Rigidity. In $`d\ge6`$ the same proof is conditional on $`C^1`$ of the optimizer. Neither a formal certificate nor uniqueness for any cube in dimension at least four follows.

Inputs: Note [Corners](Corners.md), Note [Hessian](Hessian.md), Note [Rigidity](Rigidity.md).

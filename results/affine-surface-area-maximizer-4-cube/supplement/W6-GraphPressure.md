# Note W6. Prescribing pressure in the flat-contact graph problem

## 1. Statements

Put $`m\ge3,\ \beta=1/(m+2),\ \alpha=1-\beta,\ a=m^2/2,\ q=a/(a-1)`$ and $`P(x)=C|x|^a`$ on $`\mathbb R^m`$ with $`C>0`$. Use
$$
  F(A)=(\det A)^\beta,\quad A_0=D^2P,\quad S=DF(A_0),\qquad
  c=|\mathbb S^{m-1}|\beta(aC)^{-2\beta}(a-1)^{\beta-1}((m-1)(a-1)-1).
$$
For a finite convex graph $`Z`$, write $`D^2Z=A_Z\,dx+\sigma_Z`$ with the singular Hessian measure $`\sigma_Z`$, and set
$$
 \mathcal E(Z)=c Z(0)+\int\{F(A_0)+S:(A_Z-A_0)-F(A_Z)\}\,dx
                           +\int_{x\ne0} S:d\sigma_Z .
$$
Let $`\mathcal D`$ consist of all such graphs of finite cost. Denote the ordinary Legendre transform by a star. Call $`U`$ a minimizing graph if for some finite convex $`G\le\theta P+K,\ 0\le\theta<1,\ K\ge0`$, it minimizes $`\mathcal E`$ among $`Z\in\mathcal D`$ above $`G`$. Vertical translations are allowed, since adding a constant $`b`$ adds $`cb`$ to cost. Note [W2](W2-Obstacle.md) and W5 thus apply after subtracting $`G(0)`$.

All measures below are nonnegative finite Borel measures of compact support on $`\mathbb R^m`$, except for explicitly vector or signed measures. A positional pressure at $`U`$ means a measure $`\mu`$ with
$$
        \mathcal E(Z)-\mathcal E(U)\ge\int (Z-U)\,d\mu
                                  \qquad(Z\in\mathcal D).                   \tag{1}
$$
The word centered means first moment zero.

**W1.** Every minimizing graph has a positional pressure carried by its contact set with the given obstacle. Every positional pressure has mass $`c`$ and is centered. The graph is differentiable $`\mu`$-almost everywhere, and the two measures
$$
          \nu_U=(\nabla U)_\#\mu,\qquad
                    L_U=(\nabla U)_\#(x\mu)                               \tag{2}
$$
are independent of the pressure. Call $`\nu_U`$ the slope pressure. In terms of the linear functional in Note [W5](W5-GraphHessian.md) (3), for compactly supported $`C^2`$ tests,
$$
           \int \phi\,d\nu_U+\int V\cdot dL_U=\mathcal L_U(V,\phi).         \tag{3}
$$
Let $`b_U=dL_U/d\nu_U`$. Among all positional pressures at $`U`$, $`(b_U)_\#\nu_U`$ is the least in convex order. That is, it is itself a pressure and its integral of each finite convex function is no larger than for any other one. Moreover $`\nabla U(b_U(p))=p`$ for $`\nu_U`$-almost every $`p`$.

**W2.** The slope pressure gives a bijection
$$
  \{\text{minimizing graphs modulo constants}\}
     \ \longleftrightarrow\
               \{\text{compactly supported measures of mass }c\}.           \tag{4}
$$
For a prescribed $`\nu`$ the unique representative with $`U(0)=0`$ is obtained by minimizing
$$
               \mathcal E(Z)+\int Z^*\,d\nu,\qquad Z\in\mathcal D.          \tag{5}
$$
For any prescribed **centered** $`\mu`$ of mass $`c`$, the minimum of
$$
               \mathcal E(Z)-\int Z\,d\mu,\qquad Z\in\mathcal D             \tag{6}
$$
is also attained, uniquely modulo addition of affine functions. Its minimizers are exactly the graphs satisfying (1), and are minimizing graphs as defined above. Both constructions permit a Lipschitz obstacle. For weak convergence under a common compact support bound, the normalized solutions of (5) converge locally uniformly, as do their Legendre transforms. For (6) use any fixed continuous normalization removing the affine ambiguity, for instance $`U(0)=U(e_j)=0`$ for all standard basis vectors.

**W3.** For minimizing graphs $`U,Z`$,
$$
 \begin{split}
 \mathcal R(U,Z)&=\mathcal E(U)-\mathcal E(Z)+\int(U^*-Z^*)\,d\nu_Z\ge0,\\
 \|(\nu_U-\nu_Z,L_U-L_Z)\|_{(C^2)^*}^2&\le C_1\,\mathcal R(U,Z).             \tag{7}
 \end{split}
$$
The second bound is uniform for obstacles with a common $`\theta,K`$ **after normalization to zero at zero**. Use the dual norm against pairs $`(\phi,V)`$ of bounded scalar and vector $`C^2`$ functions of norm sum at most one. Equality $`\mathcal R(U,Z)=0`$ holds exactly for constant differences. All of these statements are about the whole-space graph problem. No claim that positional pressure is unique is needed.

## 2. Compactness in the unconstrained class

The extended cost is convex by matrix concavity, linearity in the singular part and positivity of the Hessian measures. It is lower semicontinuous for locally uniform convergence by the compact test argument of Note [W2](W2-Obstacle.md) §2 and exhaustion off zero. The same proof applies with arbitrary finite $`Z(0)`$. For $`Z\in\mathcal D`$ subtract its value at zero and a supporting linear part there to write
$$
        Z=Z(0)+b\cdot x+Z_0,\qquad Z_0\ge Z_0(0)=0,\qquad
                    D=\mathcal E(Z_0)=\mathcal E(Z)-cZ(0)\ge0 .
$$
Note [W2](W2-Obstacle.md) §3 with obstacle zero shows that the $`Z_0`$ for bounded $`D`$ are locally uniformly precompact, and have $`R^{-a}Z_0(Rx)\to P(x)`$ locally uniformly as $`R\to\infty`$, uniformly at bounded $`D`$. Indeed its bound (9) gives uniform $`L^1`$ convergence after rescaling, and convexity gives the local uniform convergence. In particular every $`Z\in\mathcal D`$ is superlinear with finite conjugate, and bounded $`D,Z(0),|b|`$ give uniform control at infinity. Under these bounds local uniform convergence of graphs gives local uniform convergence of conjugates by restricting each supremum for bounded slopes to a common compact ball.

The estimate
$$
                0\le Z_0(x)\le C_2\big(D^{1-1/a}|x|+|x|^a\big)             \tag{8}
$$
holds for all $`D`$. For $`D=0`$ the equality in the determinant gap gives $`Z_0=P`$, since the Hessian difference is zero as a measure and an affine change preserving this normalization of $`P`$ is trivial. For $`D>0`$, $`\widetilde Z(x)=D^{-1}Z_0(D^{1/a}x)`$ has cost one by Note [W2](W2-Obstacle.md) §7, directly by scaling the Hessian integrals. Use the uniform local Lipschitz bound at zero and the growth bound for cost one, then rescale. The same scaling is valid for unrestricted $`\mathcal D`$.

## 3. Existence of positional pressure

Let $`U`$ minimize above $`G`$. Choose a closed ball $`B_0`$ centered at zero with $`U-G`$ strictly positive outside and at least a positive multiple of $`1+|x|^a`$ there. This is possible by §2 and $`\theta<1`$. Minimizing subject just to $`Z\ge G`$ on $`B_0`$ gives the same value. Indeed if a finite-cost feasible graph for this relaxation had smaller cost, mixing a small positive fraction into $`U`$ would satisfy the original constraint, by the exterior gap and the affine lower bound on the other graph. Convexity would contradict the choice of $`U`$.

On $`C(B_0)`$ consider the infimum of $`\mathcal E`$ imposing $`Z\ge G+\psi`$ on $`B_0`$ only. This is a finite convex function of $`\psi`$, monotone and $`c`$-Lipschitz in the sup norm, by shifting graphs by constants. It has a continuous linear support at $`\psi=0`$ by Hahn–Banach, represented by a nonnegative measure $`\mu`$ by monotonicity and the Riesz representation theorem. Testing with $`\psi=Z-G`$ restricted to $`B_0`$ gives
$$
               \mathcal E(Z)-\mathcal E(U)\ge\int(Z-G)\,d\mu .
$$
Taking $`Z=U`$ gives support on $`U=G`$, proving (1). For any positional pressure apply (1) with $`Z-U`$ constant and then linear, in both signs. The mass must be $`c`$ and the first moment zero.

## 4. Identifying the data in slope space

Take any positional pressure $`\mu`$ at $`U`$. For $`p\in\partial U(x)`$, the trial function of Note [W5](W5-GraphHessian.md) W3 satisfies
$$
             U_{\tau V,\tau\phi}(x)-U(x)
                          \ge\tau (\phi(p)+V(p)\cdot x)
$$
for $`\tau>0`$. The graph has finite cost by compact agreement and the compact comparison in Note [W2](W2-Obstacle.md) §2. Applying (1) and Note [W5](W5-GraphHessian.md) (3), and taking $`\tau\downarrow0`$, gives
$$
      \int \max_{p\in\partial U(x)}(\phi(p)+V(p)\cdot x)\,d\mu(x)
                                    \le \mathcal L_U(V,\phi).               \tag{9}
$$
The integrand is measurable by local boundedness and closed graph of the subgradient, and is bounded on the support. Negating the tests gives the reverse inequality with minimum. Use $`V=0`$ and each coordinate function of $`p`$ cut off outside a ball containing all subgradients on the support. Each coordinate has zero oscillation on $`\partial U(x)`$ for $`\mu`$-almost every $`x`$. This proves differentiability there and (3), so in particular independence in (2). The map $`x\mapsto\nabla U(x)`$ may be defined arbitrarily on the exceptional set using a Borel extension.

For the statement about convex order, use a random point $`X`$ with law $`\mu/c`$ and put $`p=\nabla U(X)`$. Then $`b_U(p)`$ is a version of the conditional mean of $`X`$ given $`p`$. We have $`U(X)=p\cdot X-U^*(p)`$ almost surely. By conditioning and Jensen's inequality, using the supporting plane of slope $`p`$ for the other inequality,
$$
 U(b_U(p))=p\cdot b_U(p)-U^*(p)=\mathbb E[U(X)\mid p].
$$
For every finite convex test $`Z`$ we have $`Z(b_U(p))\le\mathbb E[Z(X)\mid p]`$. Thus $`(b_U)_\#\nu_U`$ is compactly supported, satisfies (1) and is least in convex order. By differentiability at almost every point for this new pressure the exhibited support yields $`\nabla U(b_U(p))=p`$ for $`\nu_U`$-almost every $`p`$. This proves W1.

For later use the supporting-plane test gives for every $`Z\in\mathcal D`$
$$
 \mathcal E(Z)-\mathcal E(U)
       \ge\int (Z-U)\,d\mu
       \ge\int(U^*-Z^*)\,d\nu_U .                                         \tag{10}
$$
In fact evaluate the supremum representing $`Z(x)`$ at $`\nabla U(x)`$ for $`\mu`$-almost every $`x`$. Thus every minimizing graph minimizes (5) for its own slope pressure.

## 5. Solving both inverse problems

First prescribe $`\nu`$ as in W2. Subtract the value $`Z(0)`$, leaving (5) unchanged. Then $`Z^*\ge0`$, so a minimizing sequence has bounded $`D`$ in §2 by comparison with $`P`$. With this normalization, $`Z=b\cdot x+Z_0`$ and for $`b\ne0`$
$$
                Z^*(p)\ge |b|-|p|-Z_0(-b/|b|).
$$
Since $`\nu`$ has mass $`c>0`$ and compact support, this controls $`|b|`$. Thus a subsequence converges locally uniformly together with its conjugates and the minimum is attained by lower semicontinuity. For any minimizer $`U`$ put
$$
                    G(x)=\max_{p\in\operatorname{supp}\nu}
                                          (p\cdot x-U^*(p)).
$$
It is finite convex Lipschitz, below $`U`$, and is an allowed obstacle. Every $`Z\ge G`$ has $`Z^*\le U^*`$ on the support of $`\nu`$, so optimality in (5) gives $`\mathcal E(Z)\ge\mathcal E(U)`$. Thus $`U`$ is a minimizing graph. Take now $`U_{0,\tau\phi}`$ of Note [W5](W5-GraphHessian.md) for any compactly supported smooth $`\phi`$. Its conjugate is at most $`U^*-\tau\phi`$. Optimality in (5) and Note [W5](W5-GraphHessian.md) (3) give
$$
       \tau\int\phi\,d\nu\le \mathcal E(U_{0,\tau\phi})-\mathcal E(U)
                         \le\tau\int\phi\,d\nu_U+O(\tau^2).
$$
Both signs force $`\nu=\nu_U`$.

For (6) normalize $`Z(0)=0`$ and $`0\in\partial Z(0)`$ by subtracting an affine function, which leaves this objective unchanged. Estimate (8) bounds $`\int Z\,d\mu`$ by $`C_3(1+D^{1-1/a})`$ for compactly supported $`\mu`$ of mass $`c`$. Thus again $`D`$ is bounded on minimizing sequences and there is a minimizing limit. Every such minimizer $`U`$ is a minimizing graph by using
$$
        G(x)=\max_{\substack{y\in\operatorname{supp}\mu\\p\in\partial U(y)}}
                          \{U(y)+p\cdot(x-y)\}.
$$
It is a finite convex Lipschitz function equal to $`U`$ on the support, hence dropping the linear term in (6) preserves optimality under the constraint $`Z\ge G`$. The equivalence with (1) is immediate.

In both problems the objective is convex in the graph, since the conjugate value at any fixed slope is a supremum of affine functions of the graph. If there are two minimizers the cost $`\mathcal E`$ itself must give equality at their midpoint. Both have positive definite a.e. Hessian and are locally $`W^{2,1}`$ by Note [W2](W2-Obstacle.md) and W5 as applied to the displayed obstacles. By strict concavity of $`F`$ on positive definite matrices, the Hessians agree a.e., hence agree as measures. The difference is affine. This is precisely the ambiguity in (6). In (5), adding a linear form $`b\cdot x`$ preserves the set of positional pressures by (1) and translates the slope measure by $`b`$. Since the prescribed compactly supported measure has positive mass, it is invariant under that translation only for $`b=0`$. This proves the claimed uniqueness in (5) and the bijection using (10).

For weakly convergent prescribed measures in either problem with a common bounded support the compactness bounds above are uniform. Every limit of the corresponding normalized graphs minimizes the limiting objective by lower semicontinuity and comparison with each fixed competitor. This uses locally uniform convergence of the graphs or conjugates on the common support as appropriate. For (6) first take the convergent subsequence in the supporting-plane normalization, then apply the specified affine normalization. By uniqueness all subsequences lead to the same normalized solution. The conjugate convergence follows from the same uniform bounds. This proves W2.

## 6. Quantitative comparison

By (10), $`\mathcal R(U,Z)\ge0`$, and equality is equivalent to $`U`$ minimizing (5) for $`\nu_Z`$, hence to a constant difference. To prove (7) take a positional pressure at $`Z`$ and in (1) at $`Z`$ use the trial graph $`U_{\tau V,\tau\phi}`$. At almost every point $`x`$ of this pressure evaluate its defining supremum at $`p=\nabla Z(x)`$. This yields
$$
 \mathcal E(U_{\tau V,\tau\phi})-\mathcal E(Z)
      \ge\int (Z^*-U^*)\,d\nu_Z +\tau\mathcal L_Z(V,\phi).
$$
Constants in the two graphs do not affect $`\mathcal R`$ or either pressure, so normalize their obstacles. Under the uniformity assumptions the pressures from §3 are supported on one fixed ball by the uniform asymptotics of Note [W5](W5-GraphHessian.md) §2, and slopes on these contacts are uniformly bounded. Thus all $`\nu,L`$ under consideration have a common bounded support and total variation bounds. Multiply each test of norm sum at most one by a fixed cutoff equal to one there. This does not change the linear functionals, and the resulting $`C^2`$ norms are bounded uniformly. Note [W5](W5-GraphHessian.md) (3) now gives for all sufficiently small $`0<\tau\le\tau_0`$
$$
           \tau(\mathcal L_Z(V,\phi)-\mathcal L_U(V,\phi))
                     \le\mathcal R(U,Z)+C_4 \tau^2 .
$$
Choose the sign of the test to make the difference nonnegative. Taking $`\tau`$ to be a sufficiently small fixed multiple of this bounded difference when nonzero, and taking a supremum, proves (7).

As a boundary case $`G(x)=b\cdot x+h`$ gives $`U=P+b\cdot x+h`$ by the nonnegative gap, $`\mu=c\delta_0`$ and $`\nu_U=c\delta_b`$. For the pressure assertion first use $`\mu=c\delta_0`$ in (1) and then (2). Conversely each such slope pressure prescribes exactly this graph modulo its constant. This case requires neither spanning of the slopes nor centering of their measure.

## 7. Inputs and limits

* Note [W2](W2-Obstacle.md). We use its W1–3 and §§2–3,7 for lower semicontinuity, compactness, growth and normalization. The pointwise convex obstacle is imposed only where stated. The minimizations (5) and (6) themselves impose no obstacle.
* Note [W5](W5-GraphHessian.md), W1–3, in particular (3) for smooth compact variations in slope space and the absolute continuity of the primal distributional Hessian.
* Note [AF6](AF6-MovingPlanes.md), F16–18, gives the bounded-body precedent for varying slopes together with offsets, and for extracting a unique conditional barycenter. Here we use the whole-space graph version in Note [W5](W5-GraphHessian.md) (3) and prove the pressure statements directly.
* For comparison Note [BM1](BM1-SupportBudget.md), prescribes a spherical support pressure on bounded bodies by a support budget. The two variational problems here are for entire graphs in the tangent space. No transfer from the bounded support-budget conclusion is used.

The data in (4) determine a single graph modulo constants and the canonical positional pressure in W1.

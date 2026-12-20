# Note Inverse. Inverse moments and lower mass for arbitrary direction sets

Throughout this note $`d=m+1\ge3`$. Let K be a compact convex body with interior, $`A_*=\max_{L\subseteq K}\Omega(L)>0`$, $`\Omega=\int\kappa^{1/(d+1)}\,dS`$ using a.e. generalized curvature. Work with $`rB\subseteq L\subseteq K\subseteq RB`$ at a chosen interior origin and write $`\delta=A_*-\Omega(L)`$. On the unit sphere let $`\sigma_L`$ be affine area of L pushed to radial directions and $`\omega`$ uniform probability. Then for every measurable direction set E
$$
           \sigma_L(E)+\delta\ \ge\ c\,\omega(E)^{d/2}.                    \tag{I1}
$$
For a maximizer one also has
$$
                   \int (d\sigma_L/d\omega)^{-2/(d-2)}\,d\omega\le C.       \tag{I2}
$$
Constants may depend on $`r,R,d`$. In particular (I1) at zero deficit improves to a uniform little-o statement in the opposite direction, $`\omega(E)^{d/2}=o(\sigma_L(E))`$ as $`\omega(E)\to0`$ through positive values for a fixed maximizer. In d=3 the cap estimate (W21) extends to *any* set of the same spherical measure, with the same power. The result is independent of any probability LDP.

## 1. Prescribing a perturbing determinant

For a nonnegative probability density $`\rho`$ supported in a bounded chart box D in $`\mathbb R^m`$ there is a convex 1-Lipschitz V with $`V(0)=0`$ and
$$
                      \det D^2V\ge |B^m|\rho\quad\text{a.e.}                \tag{I3}
$$
Here and below Hessians in a determinant are a.e. Alexandrov Hessians. Here is a construction to fix the direction of the inequality. A related transport to a ball occurs in Note [Strip](Strip.md) (R10). No stochastic claim there is needed.

Approximate the uniform law of the unit ball by finitely many distinct points $`p_j`$ in the ball, of positive masses $`a_j`$ summing to one. Minimize
$$
          \int\max_j(p_j\cdot y+b_j)\rho(y)\,dy-\sum_j a_j b_j
$$
over b. The expression is unchanged by a common additive constant. With $`\max b_j=0`$ it is coercive by boundedness of D and positivity of the masses. A minimum is also an unconstrained minimum. Tie hyperplanes have zero mass, so differentiation gives exactly $`a_j`$ on the jth cell. Subtract the value at zero from the max of the affine functions. Take a locally uniform subsequential limit V, using the common Lipschitz bound and successively finer approximations of the ball. At differentiability points of V the gradients converge wherever all the approximants are differentiable, by testing their supporting inequalities at fixed nearby points and taking limits. Thus $`\nabla V`$ pushes $`\rho\,dy`$ to uniform probability of the ball.

At a Lebesgue point y of $`\rho`$ with quadratic expansion of V and Hessian B, the subgradient image of the closed ball of radius h centered at y has volume at least $`|B^m|\int_{\overline B_h(y)}\rho`$ by this pushforward. The image is compact by the Lipschitz bound and the closed graph property. It is contained in
$$
                \nabla V(y)+h(B\,\overline B^m+o(1)\overline B^m).
$$
Indeed bound each component of a subgradient at each point of the h-ball by forward and backward differences over $`\epsilon h`$, using the expansion on the double ball. The error divided by h is $`O(\epsilon)+o(1)/\epsilon`$. Let h, then $`\epsilon`$, tend to zero. Divide volumes by the volume of the h-ball, including the case of singular B by continuity. This proves (I3).

## 2. A feasible variation

Use [Rigidity (H1)–(H2)](Rigidity.md), with $`\beta=1/(m+2)`$, $`b=m\beta`$, gauge P, positive chart $`\phi(y)=P(y,1)`$, $`A=D^2\phi,\ F(A)=(\det A)^\beta,\ f=F(A)`$. The chart integral is $`\int\phi^{-m} f`$. Fix a finite cover by bounded interior subcharts, rotating as needed. For V as above take
$$
     \Psi(x,z)=\max\left(0,\ \sup_{y\in D,\ p\in\partial V(y)}
             [p\cdot x+(V(y)-p\cdot y+C_D)z]\right).
$$
Choose $`C_D>1+\sup_D|y|`$. This nonnegative convex homogeneous function is bounded by $`C'_D|(x,z)|`$, uniformly over $`\rho`$, and $`\Psi(\cdot,1)=V+C_D`$ throughout D. Thus $`P+t\Psi`$ is the gauge of a competitor contained in L. All weights in both charts lose at most a relative $`Ct`$, and a.e. Hessians increase in semidefinite order.

For $`E\subset D`$ of positive coordinate volume v take $`\rho=1_E/v`$. The new contribution on E is at least $`c t^b v^{1-\beta}`$ by (I3). Keep the old determinant bound elsewhere. Maximality of the best value gives
$$
       \sigma_L(E)+\delta\ge c t^b v^{1-\beta}-C t
$$
where the direction set corresponding to E is understood. Use $`t=c_0v^{(1-\beta)/(1-b)}=c_0 v^{d/2}`$ with $`c_0>0`$ sufficiently small. The finite chart cover and bounded Jacobians give (I1) by using a chart with a fixed fraction of the spherical measure. Finiteness of the total mass bound used here follows also from Hölder on the bounded surface area and total Gauss curvature.

For a maximizer, $`A>0`$ a.e. by (H2). By maximality, Fatou on the nonnegative determinant increments divided by t, and matrix AM–GM,
$$
 C\ \ge\ \int_D f\,\mathrm{tr}(A^{-1} D^2V)
       \ \ge\ c\int_D f^{-2/m}\rho^{1/m}.
$$
Test against all nonnegative unit $`L^m(D)`$ functions in the form $`\rho^{1/m}`$. Duality, or truncating $`f^{-2/(m-1)}`$ and normalizing it to a probability density, gives $`\int_D f^{-2/(m-1)}\le C`$. Passing to finitely many spherical subcharts proves (I2). Hölder on E with the restricted reciprocal integral gives the little-o assertion.

**Checks and scope.** The exponents in (I1) use the difference between $`1-\beta`$ and $`1-b`$. A fixed Euclidean gauge perturbation alone gives only $`f^{-2/m}\in L^1`$. In $`m=3`$, (I2) gives $`1/f\in L^1_{\rm loc}`$, sufficient for the line argument of Rigidity §3 to extend the absence of a singular distributional Hessian to d=4. It does not by itself give positivity on every line in higher dimensions, strict convexity, or general uniqueness. Reproduce (I3) using a finite atomic **target** and check the global bound on the homogeneous extension before testing (I2). No code or smooth approximation of the maximizing body is needed.

Inputs: Note [Rigidity](Rigidity.md), Note [Strip](Strip.md).

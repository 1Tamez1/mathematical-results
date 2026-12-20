# Note Projection. Projection uniqueness and reflection symmetry without a smoothness assumption

Let K be an arbitrary compact convex body with interior in fixed dimension $`d=m+1\ge3`$, and maximize $`\Omega=\int\kappa^{1/(d+1)}\,dS`$ over its convex subsets. The following hold in every such dimension.

1. If two maximizers project to the same set along any one fixed line, they coincide.
2. Every maximizer is invariant under every affine reflection preserving K. In particular every maximizing body for a cube has all the cube symmetries.
3. More generally, if M maximizes, e is a unit vector, and $`\ell`$ is affine and constant along e-lines, then
$$
           X\pm\ell(X)e\in K\quad\text{for all }X\in M
                         \quad\Longrightarrow\quad \ell\equiv0.             \tag{P10}
$$

This extends [Rigidity §5](Rigidity.md) without presuming $`C^1`$ or strict convexity. It uses [Hessian (N7)](Hessian.md) to control the linear Hessian and [Rigidity (H3)–(H4)](Rigidity.md) to control strip mass. Arbitrary maximizers need not be known to share a projection. General uniqueness in $`d\ge4`$ is a separate question.

## 1. Ruling out a free shear or translation

Suppose (P10) fails. Choose an interior origin of M with $`a=\ell(0)\ne0`$, write $`\ell(X)=a+p\cdot X,\ p\cdot e=0`$, and take $`rB\subseteq M\subseteq K\subseteq R B`$. Put $`z=X\cdot e`$, $`\lambda=1/(4d)`$, and let
$$
    T_t X=(1-\lambda t)(X+t z e),\qquad M_t=(T_t M)\cap K .
$$
Then $`\det T_t=1+(1-d\lambda)t+O(t^2)>1`$ for small positive t. Let $`B_t=\{X\in\partial M:T_tX\notin\operatorname{int}K\}`$. Any point in $`B_t`$ has a unit witness n with $`n\cdot T_t X\ge h_K(n)`$. With $`n_e=n\cdot e`$, (P10)'s containment hypothesis gives
$$
  |n_e|\,|\ell(X)|\le h_K(n)-n\cdot X
       \le t z n_e-\frac{\lambda t}{1-\lambda t}\,h_K(n).
$$
Consequently
$$
    |n_e|\ge\lambda r/R,\qquad |\ell(X)|\le R t,\qquad
                   0\le h_K(n)-n\cdot X\le R t.                             \tag{P11}
$$
The shrink in $`T_t`$ removes all nearly horizontal witnesses at a small fixed fraction of the available determinant gain. If $`p=0`$, $`B_t`$ is empty for small t. For $`p\ne0`$ we will show
$$
                   \nu_M(B_t)=o(t),\qquad d\nu_M=\kappa^\beta\,dS.          \tag{P12}
$$
In either case, on the open retained portion the boundary agrees locally with that of $`T_t M`$, so
$$
    \Omega(M_t)\ \ge\ (\det T_t)^{m/(d+1)}
                              [\Omega(M)-\nu_M(B_t)]>\Omega(M)
$$
for all sufficiently small t, a contradiction. This uses the local transformation formula for affine area and nonnegative mass elsewhere.

## 2. A strip bound that works also at the projection edge

The choice of origin **off** the plane $`\ell=0`$ matters. Let $`v=-\operatorname{sgn}(a)p/|p|`$ and $`c=|a|/|p|>0`$. Then $`\ell=0`$ is the plane $`v\cdot X=c`$. Every $`B_t`$ for small t belongs to a fixed bounded part of the positive radial chart with last axis v. Write
$$
       Y=v+w+se,\quad w\perp v,e,\qquad
       \phi(w,s)=P_M(Y),\quad X=Y/\phi(w,s).
$$
Here $`s`$ is a chart coordinate, while $`z=s/\phi`$ is physical height. On $`B_t`$ equation (P11) implies
$$
    |\phi(w,s)-1/c|\le C t,\qquad
       0\le h_K(n)\phi(w,s)-n\cdot Y\le C t.                                \tag{P13}
$$
All such chart points lie in a fixed box since $`v\cdot X\ge c/2`$ and $`|X|\le R`$.

Fix w. The sublevel $`I_t(w)=\{s':\phi(w,s')\le1/c+Ct\}`$ is a bounded interval if nonempty, and includes all candidate s by taking the above C. For any $`s'`$ in the interval the support inequality at $`Y'=v+w+s'e`$ gives
$$
          n_e(s'-s)\le h_K(n)(\phi(w,s')-\phi(w,s))+C t\le C' t.
$$
By (P11) the candidates s lie within $`C''t`$ of one of the two ends of the interval. This remains true if $`\ell=0`$ is a supporting plane of M and the interval shrinks to a single point.

On almost every such line $`\phi(w,\cdot)`$ is $`C^1`$, by the $`W^{2,1}`$ result of Hessian and slicing, with the original convex representative. On any one of these lines, candidates cannot exist along any sequence $`t\downarrow0`$. Otherwise pass to limits $`s_0,n_0`$ in the compact box and sphere. Then $`X_0=Y_0/\phi_0`$ satisfies $`\ell(X_0)=0,\ n_0\cdot X_0=h_K(n_0)`$, and $`|n_0\cdot e|\ge\lambda r/R`$. Both linear forms
$$
           N_\pm=\frac{n_0\pm(n_0\cdot e)p}{h_K(n_0)\mp(n_0\cdot e)a}
$$
support the gauge of M at $`Y_0`$, since $`X\pm\ell(X)e\in K`$ on M and equality holds at $`X_0`$. Each denominator is positive, being the maximum on M of its numerator paired with X, at least $`r|n_0\cdot e|`$. The two components $`N_\pm\cdot e`$ are different because $`a\ne0`$ and $`n_0\cdot e\ne0`$. They give distinct supporting slopes of $`\phi(w,\cdot)`$ at $`s_0`$, impossible on the selected line.

Finally by (H1) the measure in the box is $`\phi^{-m}U^2\,dw\,ds`$, $`U=\sqrt{(\det D^2\phi)^{1/(m+2)}}`$. The supremum in s of the square of its absolutely continuous line representative is integrable in w there. This follows by the one-dimensional $`W^{1,2}`$ estimate on a buffered interval and Fubini using Rigidity §2. By the two endpoint strips the line integral divided by t is bounded by an integrable function of w. It vanishes eventually on almost every line by the preceding paragraph. Dominated convergence proves (P12). Merely knowing that the limiting bad set has zero surface measure would not suffice to compare to a first-order determinant gain.

## 3. From common projection to (P10)

Write points as $`y+ze`$, $`y\in e^\perp`$. Suppose two maximizers have common orthogonal projection D. On its interior denote their fibers by $`[a_j(y),b_j(y)]`$, with $`a_j,-b_j`$ convex. For each body the points over $`\partial D`$ have a horizontal supporting normal. They contribute zero affine area, since the a.e. normal there maps into the equator and its Jacobian is the Gauss curvature. Equivalently apply the area formula on the countably many Lipschitz restrictions of the normal at second-order points, obtained by grouping the points by a local linear bound on its oscillation. The remaining exceptional surface set is null. By Rigidity §1 the curvature is positive surface-a.e., so this edge portion has zero surface area too. In particular almost every edge fiber for $`\mathcal H^{m-1}`$ on $`\partial D`$ is a singleton. Indeed the measure on the vertical cylinder is the product of that boundary measure and height, as is seen on Lipschitz surface charts.

Average the two lower and the two upper endpoints fiberwise and take the closure over the interior. This gives a convex body M in K. The graph formula integrates $`F(D^2a_j)`$ and $`F(-D^2 b_j)`$ over the interior, $`F(A)=(\det A)^{1/(m+2)}`$. These Hessians are positive definite a.e. by Rigidity §1. Strict concavity on positive matrices, by determinant-root concavity with proportionality in equality and then the strictly concave power $`m/(m+2)`$, shows that M also maximizes and the corresponding Hessians agree a.e. The locally Lipschitz graph functions are in $`W^{2,1}_{\rm loc}`$ by Hessian. Their differences are therefore affine on the connected projection interior.

At each edge point with singleton fibers for both bodies, their two thicknesses tend to zero from the interior by compactness. Thus the affine differences of lower and upper endpoints agree at these points. They are dense in $`\partial D`$, which has full relative surface support. The affine differences agree everywhere. Call half their common value $`\ell(y)`$. By closure, $`M\pm\ell e`$ are the original bodies, where the shifts are applied pointwise. Hence (P10) proves equality.

For a reflection preserving K the reflected optimizer is another optimizer with exactly the same projection along the reflection direction. Affine changes of coordinates preserve the maximizing question, giving the affine version as well.

**Reproduction and limits.** Check the witness sign and nonzero cutoff in (P11), the upper sublevel endpoint bound in (P13), and the unequal denominators in $`N_\pm`$. Working at an origin inside the zero plane would erase that last test. A nontrivial singular part of a graph Hessian would also invalidate the inference from a.e. equality in §3. These arguments are analytic. No stochastic or regularity conjecture enters the proof.

Inputs: Note [Rigidity](Rigidity.md), Note [Hessian](Hessian.md).

# Note WD1. Exact wall derivatives, pressure selection and the dimension of pressure ties

## 1. Statements

Put $`m=d-1\ge2,\ \alpha=(m+1)/(m+2),\ k=m\alpha`$. For any positive $`f`$ in $`X=C(\mathbb S^m,\mathbb R)`$, with the uniform norm, write
$$
  W(f)=\bigcap_{n\in\mathbb S^m}\{x:n\cdot x\le f(n)\},\qquad
  A(f)=\max_{L\subseteq W(f)}\Omega(L),\qquad
  \Omega(L)=\int_{\partial L}\kappa_L^{1/(m+2)}\,dS .
$$
Use compact convex competitors, zero area for thin sets and a.e. generalized curvature. Let $`{\cal M}(f)`$ be the maximizing family and $`\Lambda(f)=\{\lambda_L:L\in{\cal M}(f)\}`$ the set of [RL1, (R2)](RL1-RollingRadius.md) support pressures. The input $`f`$ need not itself be a support function. An arbitrary convex body wall with interior is represented by its support after translating an interior point to zero.

**W1.** The pressure is continuous in the weak topology of finite measures along convergent pairs of walls and maximizing bodies. In particular $`\Lambda(f)`$ is compact with upper semicontinuous dependence on $`f`$. Each pressure is carried by $`h_L=f`$, has $`\lambda_L(f)=kA(f)`$, and is independent of redundant constraints. Here $`\lambda(g)=\int g\,d\lambda`$.

**W2.** On any fixed range $`0<r\le f\le R`$, $`A`$ is uniformly Lipschitz in $`X`$. For every continuous $`g`$ it has the one-sided Hadamard derivative
$$
 \lim_{t\downarrow0,\ g'\to g\text{ in }X}
       \frac{A(f+tg')-A(f)}t
           =D_f(g):=\max_{\lambda\in\Lambda(f)}\lambda(g).                  \tag{1}
$$
The left derivative along $`g`$ is the corresponding minimum. For $`g\in C^2`$ of sufficiently small $`C^2`$ norm we have the uniform lower bound
$$
                   A(f+g)\ge A(f)+D_f(g)-C\|g\|_{C^2}^2.                   \tag{2}
$$
Consequently on every finite-dimensional affine slice of smooth directions $`A`$ is locally semiconvex (adding a sufficiently large positive multiple of squared Euclidean norm gives a convex function locally).

**W3.** Along $`f+t g'`$ as in (1), every limit $`M`$ of exact maximizing bodies belongs to $`{\cal M}(f)`$ and has $`\lambda_M(g)=D_f(g)`$. For an $`o(t)`$ area deficit, every limit $`M`$ belongs to $`{\cal M}(f)`$ and **contains** some $`N\in{\cal M}(f)`$ with $`\lambda_N(g)=D_f(g)`$. In particular when no two distinct initial maximizers are nested, this latter statement also selects by the pressure of $`M`$ itself. The containment conclusion uses the original wall, with no smoothness hypothesis on the maximizing bodies.

**W4.** $`A`$ has a two-sided Gâteaux derivative at $`f`$ precisely when $`\Lambda(f)`$ is a singleton. In that case the derivative is the common pressure, Hadamard differentiability holds, and $`A(f+\cdot)`$ is Fréchet differentiable at zero in any normed linear space compactly embedded in $`X`$, in particular $`C^{0,\eta}`$ for $`0<\eta\le1`$. On the full open cone of positive functions in $`X`$, $`A`$ is **nowhere Fréchet differentiable in the uniform norm**.

**W5.** For every positive integer $`q`$, the walls $`f`$ at which $`\Lambda(f)`$ has affine dimension at least $`q`$ lie in a countable union of Lipschitz graphs over closed codimension-$`q`$ subspaces of $`X`$. Each graph can use a complementary $`q`$-space of smooth functions. A common pressure holds on a residual subset of the cone, and also on a residual subset relative to actual positive support functions. This concerns **distinct pressures**. None of these statements equates a common pressure with general uniqueness of maximizing bodies.

## 2. Uniform one-sided Wulff estimate

First, $`W(f)`$ contains the radius-$`r`$ ball and lies in the radius-$`R`$ ball. Comparing $`f,f'`$ by multiplicative bounds $`1\pm\|f-f'\|_\infty/r`$ about $`f`$, and using monotonicity of the maximum under inclusion and homogeneity of degree $`k`$, gives the Hausdorff continuity of $`W`$ and local Lipschitz bound for $`A`$, uniform on the range specified. The areas of bodies in a fixed ball are bounded by Hölder and the ordinary area and total curvature bounds. Existence and upper semicontinuity of the compact maximizing families follow by Blaschke compactness, upper semicontinuity of generalized affine surface area and positivity of the maximum. At a thin limit the latter area tends to zero by enclosing in boxes of vanishing volume, mapping to a unit box and using the factor $`|\det T|^{m/(m+2)}`$ under affine changes $`T`$. The same compactness argument, or comparison with the volume of a maximal inscribed simplex, gives uniform interior ball radii for the optimizers. The centers of these inballs may vary and need not equal zero.

For every such optimizer $`L`$ write $`h=h_L`$. For sufficiently small smooth $`g`$, uniformly in $`L`$, the Wulff body defined by $`h+g`$ has interior (translation is allowed), and
$$
          \Omega(W(h+g))\ge \Omega(L)+\lambda_L(g)-C\|g\|_{C^2}^2 .          \tag{3}
$$
Here and below the same intersection definition of $`W`$ applies also to signed data when the intersection has interior.

To prove (3) write $`B=(\nabla^2_S h+h I)_{\rm ac},\ D=\det B`$. The only input from these notes is RL1 (R1), (R2) and its §4 proof. On $`D>0`$ a.e. let $`\rho(n)>0`$ be the radius of the largest inscribed ball tangent at the supporting point of $`L`$. From that result and the common radius bounds, $`B\ge\rho I`$ and
$$
 \Omega(L)=\int D^\alpha\,d\omega,\quad
 \int_{D>0} D^\alpha\rho^{-2}\,d\omega\le C,\quad
 \lambda_L(g)=\alpha\int_{D>0}D^\alpha\operatorname{tr}(B^{-1}H(g))\,d\omega ,
 \qquad H(g)=\nabla^2_Sg+gI .
$$
Constants here depend only on $`m,r,R`$. If $`\epsilon=\|g\|_{C^2}`$, on $`\{\rho\ge C_1\epsilon\}`$ with $`C_1`$ sufficiently large the constraint $`h+g`$ is attained for a.e. such direction. Indeed take the supporting point plus the ambient gradient of the homogeneous extension of $`g`$ there. The tangent ball gives support margin at least $`\rho(n)(1-v\cdot n)`$ at direction $`v`$, and the quadratic Taylor error of $`g`$ costs at most $`C\epsilon(1-v\cdot n)`$. At a.e. such retained normal the new radii density is $`B+H(g)`$ by equality on the contact set. There $`\|B^{-1/2}H(g)B^{-1/2}\|\le1/2`$ after enlarging $`C_1`$, so the integrand is at least $`D^\alpha[1+\alpha\operatorname{tr}(B^{-1}H(g))-C\epsilon^2/\rho^2]`$. Use nonnegativity on every other normal. The discarded constant and absolute linear terms on $`0<\rho<C_1\epsilon,\ D>0`$ cost at most $`C\epsilon^2\int D^\alpha/\rho^2`$. This proves (3). Only a lower bound is used, including on $`D=0`$. By approximation from below in $`C^2`$ and upper semicontinuity, (3) holds for small $`C^2`$ functions as well. In this last passage use Hausdorff convergence of their Wulff bodies, obtained by translating a common interior point to zero and applying the multiplicative comparison.

If $`h_L<f`$ on an open set, both signs of a sufficiently small smooth test compactly supported there give Wulff bodies inside $`W(f)`$. Formula (R2) shows $`\lambda_L=0`$ there. In particular $`\lambda_L(f)=\lambda_L(h_L)=kA(f)`$, giving a common total mass bound since $`f\ge r`$. The test formula for $`\lambda_L`$ uses only $`L`$. Taking the maximum over optimizers, (3) implies (2) by inclusion $`W(h+g)\subseteq W(f+g)`$, with a supremum until compactness is checked.

## 3. Continuity and exact one-sided derivatives

Suppose $`f_i\to f`$ uniformly and $`L_i\in{\cal M}(f_i)`$ tend to $`L`$. Then $`L\in{\cal M}(f)`$. Along any weakly convergent subsequence of the pressures, with limit $`\lambda`$, fix a smooth $`\phi`$ and $`t`$ small. The common inball for the converging tail can be chosen by taking a smaller ball inside $`L`$. Apply (3) at $`L_i`$ to $`t\phi`$, use $`\Omega(L_i)\to\Omega(L)`$, Wulff convergence and upper semicontinuity to get
$$
    \Omega(W(h_L+t\phi))\ge\Omega(L)+t\lambda(\phi)-C t^2\|\phi\|_{C^2}^2 .
$$
The two-sided derivative (R2) at $`L`$ forces $`\lambda(\phi)=\lambda_L(\phi)`$. Smooth density and the total mass bound conclude the proof of W1. This argument also applies if the converging walls are given as bodies, by using their supports after a common translation.

For smooth $`g`$, (2) gives the lower derivative bound in (1). For each $`L_t\in{\cal M}(f+tg)`$, using (3) with $`-tg`$ at $`L_t`$ gives
$$
          A(f+tg)-A(f)\le t\lambda_{L_t}(g)+C_g t^2 .                      \tag{4}
$$
Thus every subsequential maximizing limit has pressure maximizing this direction by W1, proving (1) for smooth $`g`$. Since the difference quotients are uniformly Lipschitz in the direction in the uniform norm, smooth approximation and the mass bound give (1) for continuous $`g`$ and $`g'\to g`$. To check the selection at $`L_t\in{\cal M}(f+tg')`$ directly, use (4) with a fixed smooth $`\psi`$ as reverse perturbation, replacing $`A(f)`$ on its left by $`A(f+t(g'-\psi))`$, and $`g`$ on the right by $`\psi`$. The extra cost is at most $`Ct\|g'-\psi\|_\infty`$. First pass to a maximizing limit and then let $`\psi\to g`$. This proves exact selection. On a fixed finite-dimensional slice use (2) at every point with any one of its pressures to get supporting affine functions for $`A+C'|\cdot|^2`$ on a sufficiently small coordinate ball. Their supremum there is the function itself, proving local semiconvexity.

For the $`o(t)`$ version, take a converging sequence of feasible bodies $`M_t\subseteq W(f+tg')`$ as stated, and maximize inside $`M_t`$, obtaining $`N_t\subseteq M_t`$. The positive limiting area gives full-dimensional limits, and after passing to a subsequence $`N_t\to N\subseteq M=\lim M_t`$, with both limits maximizing inside $`W(f)`$. Moreover $`\Omega(N_t)=A(f+tg')-o(t)`$. Apply (3) with $`-t\psi`$ at the **exact** optimizer $`N_t`$ inside $`M_t`$. The Wulff body of the perturbed $`h_{N_t}`$ lies in $`W(f+t(g'-\psi))`$. W1 for body walls $`M_t`$ now gives the same proof with an extra $`o(t)`$, since $`\lambda_N`$ depends only on $`N`$. This proves W3.

## 4. Differentiability topology

By (1) the two one-sided derivatives in every direction agree exactly when all pressures coincide. The derivative in that case is bounded linear. Uniform convergence of the quotients on any compact set of directions follows from their uniform Lipschitz bound, giving the compact-embedding assertion by testing the unit ball.

Suppose a uniform-norm Fréchet derivative existed. It would be a common pressure $`\lambda`$. For each small $`t>0`$ choose a finite direction net of mesh so small that the modulus of continuity of $`f`$ on that mesh plus $`R`$ times the mesh is less than $`t/2`$. Choose its points outside the at most countable atom set of $`\lambda`$. There is a continuous $`g_t`$ with $`-1\le g_t\le0`$, equal to $`-1`$ on the net, supported in an open set of $`\lambda`$-mass less than $`t`$, by regularity. Every $`x\in W(f+t g_t)`$ has $`|x|\le R`$. Testing the nearest net direction to each $`n`$ gives $`n\cdot x\le f(n)-t/2\le(1-t/(2R))f(n)`$. Therefore
$$
 A(f+tg_t)\le (1-t/(2R))^k A(f),\qquad |\lambda(g_t)|\le t .
$$
This contradicts Fréchet differentiability because $`kA(f)>0`$. The constructed data need not be support functions. The failure statement is for the full uniform cone of Wulff data.

## 5. Strata

Fix $`q`$ linearly independent smooth functions $`e_1,\ldots,e_q`$ from a countable uniformly dense family, put $`Ev=\sum_i v_i e_i`$, and choose a closed linear complement $`Y`$ to their span in $`X`$. For $`f\in X`$ use the unique decomposition $`f=y+Eu`$. Consider walls in a fixed range $`r\le f\le R`$ for which the convex hull of
$$
       \{(\lambda(e_i))_{1\le i\le q}:\lambda\in\Lambda(f)\}
$$
contains a fixed Euclidean closed ball of center $`z`$ and radius $`\delta>0`$. This is a closed condition there by W1 and compactness (or the support inequalities on a countable dense set of directions). For two such walls $`f=y+Eu,\ f'=y'+Eu'`$ put $`v=u'-u`$. Restrict $`u,u'`$ to the same sufficiently small Euclidean box, with size depending only on the fixed data. Use (2) for the displacement $`Ev`$ at $`f`$, then the Lipschitz bound on a slightly enlarged positive range. This gives
$$
        A(f')-A(f)\ge z\cdot v+\delta|v|-C|v|^2-C'\|y-y'\|_\infty .
$$
The reverse inequality with the walls interchanged implies $`\delta |v|/2\le C'\|y-y'\|_\infty`$ after shrinking the box. This set is contained in the graph of a Lipschitz function $`Y\to\mathbb R^q`$, extending its coordinates from the projected subset by the scalar Lipschitz extension formula.

If the pressures have affine dimension at least $`q`$, some $`q+1`$ of them are affinely independent. Linear independence of their differences on $`X`$, followed by uniform approximation, gives a choice of $`e_i`$ from the countable family such that the projected simplex has interior. Thus rational ranges, rational balls, countably many sufficiently small closed boxes and all such $`q`$-tuples suffice. This proves W5 on $`X`$. Each graph is closed with empty interior. Its intersection with actual positive support functions also has empty relative interior. Indeed in any relative open neighborhood first add an arbitrarily small positive constant to a given support, then vary within the span of the $`e_i`$ by a sufficiently small amount. These remain supports by positive semidefiniteness of $`H`$ on the smooth summand and are positive, but the graph contains at most one member of this fiber. The positive support subspace is an open part of the closed cone of all supports and is Baire. The same proof gives a common pressure on a residual set among smooth positive supports with positive radii, in their smooth topology.

## 6. Reproduction and limitations

For a constant direction at the unit ball the value along dilations is $`A(1)(1+t)^k`$, consistent with $`\lambda_L(1)=kA(1)`$. A finite set of directions with fixed wall data is inadequate for the negative Fréchet test. Its mesh must go to zero at a rate set by the modulus of continuity, while the total measure of the supporting neighborhoods goes to zero. In (3) the omitted directions cost $`O(\epsilon^2)`$ in the constant and linear terms, independently of any positive higher-order contribution. Replacing the varying inball centers by an assumption that all optimizers contain zero would add an unjustified restriction.

A single pressure is automatic when the maximizing body is unique. The converse is not proved here. In particular, differentiability of a polytope value in all support directions need not by this argument settle the shape question. W3 gives a deterministic perturbation statement and does not decide any fixed-wall probabilistic selection.

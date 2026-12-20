# Note FourWall. Unique enclosed affine-area maximizer near ellipsoids in dimension four

Write $`B_d`$ for the closed unit ball. There is a dimensional $`\epsilon>0`$ such that every convex body K in $`\mathbb R^4`$ with
$$
           B_4\subset T K\subset (1+\epsilon)B_4
                  \quad\text{for an invertible affine map }T                \tag{Y1}
$$
has a **unique** compact convex subset maximizing $`\Omega(L)=\int_{\partial L}\kappa^{1/5}\,dS`$. Polytopes and nonsmooth perturbations are allowed. In fact there is an $`\eta>0`$ such that no two distinct maximizers in a single wall both lie within Hausdorff distance $`\eta`$ of the unit ball after the same invertible affine transformation.

Uniqueness for all three-dimensional walls is in [Uniqueness](Uniqueness.md). The obstruction here is different. Even arbitrarily close to a ball, the second-order gain from directly averaging homogeneous gauges has the wrong sign on degrees one and two. The following feasible comparison corrects both directions, including changes in the physical origins. We do not assume any smoothness of the maximizing bodies beyond the interior estimates proved earlier.

## 1. A feasible implicit average with two freedoms

Suppose first there are pairs of distinct maximizers tending to the unit ball in dimension four. Use all notation and estimates of [Origins](Origins.md). In particular $`m=3,\ d=m+1,\ \beta=1/(m+2),\ b=m\beta,\ k=m-b=db`$, $`t^2=\int\bar f D^2>0`$, $`U_iD/t\to u`$ strongly in $`L^2`$, $`\int u^2=1,\ \int u=0,\ u\in H^2(\mathbb S^m)`$. Indices $`i=\pm1`$ indicate the two gauges. Write $`G q=\nabla_S q+qz`$ for the ambient derivative of the degree-one extension at a unit vector z, $`\Pi_z=I-z\otimes z`$, and $`H(q)=\nabla^2_S q+qI`$.

For any fixed symmetric matrix B and vector a define the new gauge P by
$$
 \begin{split}
       P(x)&=\tfrac12\sum_{i=\pm1}P_i(Y_i(x)),\\
       Y_i(x)&=(I+i t B)x+i t a P(x).                                       \tag{Y2}
 \end{split}
$$
For small t this defines a unique value by contraction in the scalar P, since the $`P_i`$ have uniformly bounded Lipschitz constants. It is homogeneous, convex and feasible. Indeed its epigraph is defined by having the scalar on the left at least the convex right side, with the same scalar used in both arguments. The right side at the solution is at least the wall gauge at x by convexity, since the two arguments average to x and the original gauges dominate the wall gauge. One also has $`P(x)=(1+o(1))|x|`$ uniformly by the same equation, so the common Lipschitz bound and $`G p=z+o(1)`$ a.e. uniformly follow by convexity, where $`p=P|_{\mathbb S^m}`$.

Hereafter evaluate $`Y_i`$ at z, write $`\hat Y_i=Y_i/|Y_i|`$, and set
$$
 \begin{gathered}
  C=B+a\otimes Gp,\quad L_i=I+i t C,\qquad
  g_i=P_i(Y_i),\quad \widetilde D=(g_+-g_-)/2,\quad g_i=p+i\widetilde D,\\
  h_i=i t\,a\cdot\nabla P_i(Y_i),\quad \bar h=(h_++h_-)/2,\\
  W_i=(L_i^\top D^2P_i(Y_i)L_i)|_{z^\perp},\qquad
       F_i=F(W_i),\quad \widetilde U_i=\sqrt{F_i},\quad
                    \bar F=(F_++F_-)/2 .
 \end{gathered}
$$
Thus $`L_i`$ is the ambient derivative of $`Y_i`$, and $`L_i z=Y_i`$. All maps $`Y_i`$ are bi-Lipschitz perturbations of the identity, also with t replaced by $`\theta t,\ 0\le\theta\le1`$, holding P fixed. This is immediate from the uniform Lipschitz estimate. Radial normalization gives the corresponding uniform bi-Lipschitz property for the sphere maps, using homogeneity and the inverse maps. Their area Jacobians are $`\det L_i/|Y_i|^d`$, by taking the determinant with the radial vector.

The following differential formulas hold a.e., yielding the indicated integrals.
$$
 \begin{split}
 H(g_i)&=W_i+h_i H(p),\qquad
 H(p)=\frac{(W_++W_-)/2}{1-\bar h},\\
 F_i&=(\det L_i)^{2\beta}|Y_i|^{-1}f_i(\hat Y_i),\\
 \Omega(L_i^{\rm body})&=\int F_i\, g_i^{-m}(\det L_i)^b,\qquad
 \Omega(P\le1)=\int p^{-m}(1-\bar h)^{-b}F((W_++W_-)/2).
                                                                            \tag{Y3}
 \end{split}
$$
Here $`L_i^{\rm body}=\{P_i\le1\}`$, to distinguish it from the derivative matrix. For regularity, differentiating (Y2) once gives
$$
    \nabla P=(1-\bar h)^{-1}
                  \tfrac12\sum_i (I+i t B)^\top\nabla P_i(Y_i).
$$
On each fixed annulus the gradient compositions are bounded and $`W^{1,5/3}`$ by (O5) and the bi-Lipschitz changes of variables. The denominator is bounded away from zero. The same regularity follows for $`\nabla P`$ and thus for the gradients of $`P_i\circ Y_i`$. This justifies ordinary weak second derivatives, giving the first line of (Y3). The map $`\Pi_{\hat Y_i}L_i:z^\perp\to\hat Y_i^\perp`$ has absolute determinant $`\det L_i/|Y_i|`$. By homogeneity of $`D^2P_i`$ this gives the second line since $`(m+2)\beta=1`$. Change variables using the spherical Jacobian and $`g_i=|Y_i|p_i(\hat Y_i)`$. The powers cancel since $`d=m+1`$ and $`1-2\beta=b`$. This proves the last line, with no global affinity assumption on the maps.

## 2. First-order limits of the terms in the comparison

Put
$$
  C_*=B+a\otimes z,\qquad s=a\cdot z,\quad
  \ell=\mathrm{tr}C_*,\qquad Z=z^\top Bz+s,\qquad r=u+Z .
$$
Then $`C=C_*+o(1),\ \bar h=o(t)`$ uniformly a.e., and
$$
 \begin{split}
   &(\widetilde D-D)/t=Z+o(1)\quad\text{uniformly},\\
   &\|\widetilde U_i-U_i\|_2=O(t),\qquad
   \|\widetilde U_+-\widetilde U_-\|_2=O(t),\\
   &\widetilde U_i\,\widetilde D/t\to r\ \text{strongly in }L^2,\qquad
           \widetilde U_i\to1\ \text{strongly in }L^j\quad(j<10).             \tag{Y4}
 \end{split}
$$
For the first line, $`P_i-|\cdot|`$ has local Lipschitz constant tending to zero uniformly on a fixed neighborhood of the sphere. The second follows from (Y3), the $`H^1`$ bound for $`U_i`$, and (O6). To compare $`U_i\circ\hat Y_i`$ with $`U_i`$, integrate its weak gradient along the paths of sphere maps above, whose speeds are $`O(t)`$ with inverse Jacobians bounded. This estimate follows first for smooth functions, then by approximation. For the third line, replacing $`U_i`$ by $`\widetilde U_i`$ in $`U_i D/t`$ costs $`O(\|D\|_\infty)=o(1)`$. The $`L^j`$ claim follows by the bounded tenth moment from (O3) and convergence in measure.

We also need the seemingly second-order term
$$
     \int p^{-m}\bar F\,\bar h/t^2
       \longrightarrow
       \int a\cdot\big(Gu+\Pi_z(Bz+a)\big)
        =\int a\cdot(Gr-C_*^\top z).                                        \tag{Y5}
$$
Indeed by (O3), (O5) the ambient gradients $`\nabla P_i`$ on the sphere converge strongly in $`W^{1,8/5}`$ to z. Their spherical derivatives are the ambient Hessians applied to tangent vectors. Along the paths used in (Y4), homogeneity and the same gradient estimate show
$$
   (\nabla P_i(Y_i)-\nabla P_i(z))/(i t)
                      =\Pi_z(Bz+a)+o_{L^{8/5}}(1).
$$
For the residual subtract the identity map on the sphere before using the gradient estimate. The error pairs with bounded $`p^{-m}\bar F`$ in $`L^{8/3}`$. The unshifted difference of gradients divided by $`2t`$ is $`GD/t`$. By (O2), (O12) its product with $`U_i`$ converges weakly in $`L^{5/4}`$ to Gu. Replacing $`U_i`$ by $`\widetilde U_i`$ costs $`o(1)`$ in $`L^2`$ by $`\|GD\|_\infty=o(1)`$ and (Y4). Pair this with $`p^{-m}\widetilde U_i\to1`$ in $`L^5`$ to prove (Y5). The same estimates bound $`\int\bar F|\bar h|/t^2`$. The identity at the right of (Y5) follows from $`GZ=2Bz-(z^\top Bz)z+a`$.

## 3. Second-order lower bound, including the Hessian term

Let $`J_W=F((W_++W_-)/2)-\bar F\ge0`$, as in (O4). Write $`e=\widetilde D/p,\ \ell_t=\mathrm{tr}C`$. In (Y3), after factoring out $`p^{-m}`$, the two old weights multiplying $`F_i`$ have the expansion
$$
  (1+i e)^{-m}\det(I+i t C)^b
   =1+i(b t\ell_t-m e)
     +\tfrac{m(m+1)}2 e^2-m b t e\ell_t
     +\tfrac{t^2}2\left[b^2\ell_t^2-b\,\mathrm{tr}(C^2)\right]
     +o(1)(t^2+e^2).
$$
Here $`\|e\|_\infty=o(1)`$. The quadratic remainders cost $`o(t^2)`$ after integration by (Y4). The signed linear term after averaging costs $`O(t^2)`$ by the square-root difference estimate in (Y4) and Cauchy–Schwarz. Also $`(1-\bar h)^{-b}=1+b\bar h+o(t^2)`$ uniformly. By (Y5), comparison with the two old maximizers therefore forces
$$
                               \int J_W=O(t^2).                              \tag{Y6}
$$
Indeed the new positive term has its weight bounded away from zero.

We claim
$$
 \begin{split}
        E&=H(r)-sI,\qquad
       (\widetilde U_+-\widetilde U_-)/t\rightharpoonup\beta\,\mathrm{tr}E
                                                     \quad\text{in }L^2,\\
       \liminf\int J_W/t^2
             &\ge\frac{\beta}{2}\int\left[\mathrm{tr}(E^2)
                                     -\beta(\mathrm{tr}E)^2\right].           \tag{Y7}
 \end{split}
$$
Here $`E`$ is a symmetric tangent matrix field. To see the required weak limit of the matrix differences, apply the entire-line argument in Origins §6 again. Use cutoffs of the **original spherical** $`A_i`$ near I in orthonormal frames, composed with $`\hat Y_i`$. Their $`H^1`$ bounds persist by the uniform bi-Lipschitz estimates and they tend in measure to one for any fixed tolerance. On retained lines on buffered subcharts, $`W_i\to I`$ uniformly a.e., by $`L_i=I+O(t)`$ and uniform closeness of $`\hat Y_i`$ to the identity. Thus $`H(p)\to I`$ there. The restrictions of $`(W_+-W_-)/(2t)`$ are bounded in $`L^2`$ by (Y6) and strict quadratic concavity near I. On those lines $`\widetilde D/t\to r`$ in the restricted $`L^2`$ sense by (Y4), and
$$
          H(\widetilde D/t)
             =\frac{W_+-W_-}{2t}
               +\frac{h_+-h_-}{2t} H(p),\qquad (h_+-h_-)/(2t)\to s
$$
with uniform a.e. convergence in the scalar factor. In an affine chart use the homogeneous extension of $`\widetilde D/t`$ as in (O1), so its ordinary second derivatives are the smooth chart transforms of this identity. The $`W^{2,1}`$ regularity established after (Y3) allows two integrations by parts along the retained lines. Polarizing, intersecting finitely many retained sets and returning to the sphere identifies the weak $`L^2`$ limit of the restricted matrix differences as E. On these sets Taylor expansion of $`\sqrt F`$ gives the first line of (Y7), which extends to the full sphere by (Y4). For the second, the negative Hessian of F at I is the positive quadratic form $`\beta[\mathrm{tr}(X^2)-\beta(\mathrm{tr}X)^2]`$. Taylor's formula between the two matrices on the retained sets gives half this form at their half difference, up to $`o(1)`$ times its squared norm. Drop the nonnegative integrand elsewhere and use weak lower semicontinuity. This proves (Y7) without discarding any negative cost.

Subtract the mean old area from the new one and divide by $`t^2`$. The left side is nonpositive by maximality. For the linear terms, pair the first weak limit in (Y7) with
$$
       p^{-m}\frac{\widetilde U_++\widetilde U_-}2
                           (b\ell_t-m e/t)\ \longrightarrow\ b\ell-mr
                                              \quad\text{strongly in }L^2 .
$$
The remaining terms converge by (Y4)–(Y6), apart from the lower bound in (Y7). It follows that for **every** fixed symmetric B and vector a,
$$
\begin{split}
  0\ \ge\ {\cal Q}(u,B,a):=\int\big[&
       \tfrac\beta2\{\mathrm{tr}(E^2)-\beta(\mathrm{tr}E)^2\}
       +b\,a\cdot(Gr-C_*^\top z)-\tfrac{m(m+1)}2 r^2+mb\,r\ell\\
       &+\tfrac b2\mathrm{tr}(C_*^2)-\tfrac{b^2}2\ell^2
                      -\beta\,\mathrm{tr}E\,(b\ell-mr)\big] .               \tag{Y8}
\end{split}
$$
The subsequence defining u was fixed before choosing B and a. The argument for (Y7) allows a further subsequence attaining the lower limit with no change in u.

## 4. A contradiction in every nonzero harmonic mode

Use the orthogonal spherical harmonic decomposition
$$
       u=v\cdot z+z^\top D_2 z+w,\qquad
       D_2=D_2^\top,\quad\mathrm{tr}D_2=0 ,
$$
where w has degrees $`j\ge3`$, using $`\int u=0`$. Choose $`B=-D_2,\ a=-(1+\xi)v`$ with $`\xi=1/4`$. Then $`r=(v+a)\cdot z+w,\ \ell=s,\ E=H(w)-sI`$. Denote spherical **mean** by brackets. Identities useful for evaluating (Y8) are
$$
 \langle a\cdot Gr\rangle=d\langle sr\rangle=a\cdot(v+a),\quad
 a\cdot C_*^\top z=a\cdot Bz+s^2,\quad
          \mathrm{tr}(C_*^2)=\mathrm{tr}(B^2)+2z^\top Ba+s^2 .
$$
The first follows by spherical integration by parts. The terms in $`\langle s^2\rangle`$ apart from the first identity and the $`r^2`$ term cancel because their coefficient is
$`b(1-b)/2-b+b/2-b^2/2+b^2=0`$. The explicit $`mb\,r\ell`$ cancels the low-degree cross term from $`-\beta\,\mathrm{tr}E\,(b\ell-mr)`$. All linear B terms average to zero.

For a degree j mode with $`\lambda=j(j+m-1)`$, the integrated squared norm of $`H`$ is $`\lambda^2-(m+1)\lambda+m`$ times the squared mode norm, by the integrated Bochner formula on the unit sphere. The corresponding terms of different degrees are orthogonal by polarization, and the trace multiplier is $`m-\lambda`$. Thus (Y8) divided by the area of the sphere is
$$
 \begin{split}
 {\cal Q}/|\mathbb S^m|
   &=\tfrac b2\mathrm{tr}(B^2)+
       \left[b\xi+(b-m/2)\xi^2\right]|v|^2
                      +\sum_{j\ge3} q(\lambda)\langle w_j^2\rangle,\\
 q(\lambda)&=\tfrac\beta2\left[\lambda^2-(m+1)\lambda+m
           -\beta(m-\lambda)^2+2m(m-\lambda)\right]-\tfrac{m(m+1)}2 .
                                                                            \tag{Y9}
 \end{split}
$$
The coefficients for $`m=3`$ are $`3/10,\ 3/32`$ and $`q(\lambda)=(2\lambda^2-22\lambda-102)/25`$. At $`\lambda=15`$ the last is $`18/25>0`$, increasing thereafter. These calculations are valid for $`H^2`$ functions by harmonic approximation. Hence every nonzero limit u gives strictly positive (Y8), contradicting $`\int u^2=1`$. This proves the claimed exclusion of distinct maximizers near a common ball.

Finally the affine area is upper semicontinuous for Hausdorff convergence, zero on lower-dimensional limits and affine covariant with factor $`|\det T_{\rm lin}|^b`$. Thus maximizers exist by compactness, as in [Compactness §1](Compactness.md). If (Y1) failed for arbitrarily small $`\epsilon`$, the two normalized maximizers would both converge to the ball. Indeed any subsequential limit lies in the ball and has area at least the ball's by the inner-ball comparison and upper semicontinuity. The affine isoperimetric inequality bounds the area by the ball's times the relative volume to the power b, so equality forces full volume and the ball itself. This contradicts the preceding exclusion and proves (Y1).

## 5. Independent test and boundaries

For **smooth test paths only**, take $`p_i=1+i t u`$ for a fixed smooth u. The gauges are convex for all sufficiently small t. Without changing variables in a single area formula, expand (Y2) at the unit sphere. With $`V=Bz+a`$ the implicit gauge has
$$
  p=1+t^2\left\{\tfrac12|\Pi_z V|^2+Gu\cdot V\right\}+O_{C^2}(t^3).
$$
Its integrated linear variation is $`b-m`$ times the integral of the braces. Direct expansion of each old area therefore gives the gain coefficient
$$
 \int\left[(b-m)\big\{\tfrac12|\Pi_zV|^2+Gu\cdot V\big\}
       -\tfrac{m(m+1)}2 u^2+m\beta\,u\,\mathrm{tr}H(u)
       +\tfrac\beta2\{\mathrm{tr}(H(u)^2)-\beta(\mathrm{tr}H(u))^2\}\right].   \tag{Y10}
$$
This check is independent of the transformed Hessian and change-of-variables calculation. It cannot replace (Y4)–(Y7) for arbitrary walls.

A numerical check compares (Y10) and (Y8) using exact rational monomial integration on the sphere for mixtures of degrees one to five, a separate nonzero constant and nontraceless B test, and pure cubic $`z_1z_2z_3`$. It also checks (Y9) for the mode-canceling choices. The results are expressed in spherical means. The pure cubic ratio in dimensions 3 to 6 is respectively $`21/8,\ 18/25,\ -20/9,\ -303/49`$. In dimensions five and six a cubic is orthogonal to these affine and translation corrections. The cost $`(b-m)\int|\Pi_z V|^2/2`$ cannot increase its uncorrected value. The sign obstruction is to this argument and says nothing against uniqueness in higher dimensions. The present theorem is nonquantitative about the allowed neighborhood. It does not assert global uniqueness outside (Y1), a stability exponent, or any result on counts by itself.

For the analytic proof, check (Y3) with the full derivative including the implicit gauge, (Y5) before expanding the determinant weights, and the factor $`1/2`$ on the negative Hessian in (Y7). The companion proof Origins, especially §6, is essential. The numerical test verifies identities only.

Inputs: Note [Origins](Origins.md), Note [Uniqueness](Uniqueness.md), Note [Compactness](Compactness.md).

# Note Global. Sharp Gaussian weighted affine area and stability

This proof also works in every fixed dimension $`d\ge2`$. It is independent of the existence or value of a stochastic local pressure. Its normalization matches Note [Local](Local.md) (L1)–(L2). Put $`m=d-1,\ \beta=1/(d+1),\ b=m\beta,\ f(x)=(2\pi)^{-d/2}\exp(-|x|^2/2)`$. Use ordinary surface area, $`S=|S^{d-1}|`$, $`\nu=d\sigma/S`$. Use generalized Gauss curvature at boundary points with a second-order expansion. Singular surface area measure in normal coordinates contributes no extra term.

For every closed full-dimensional convex L, including unbounded ones, with B the unit ball,
$$
 J_f(L)=\int_{\partial L} f^b\kappa^\beta\,dS
 \le J_*=S\left(\frac d{2\pi e}\right)^{db/2}=J_f(\sqrt d B).
 \tag{G1}
$$
Equality holds exactly for the displayed ball. Give lower-dimensional convex sets value zero. Let $`K=L/\sqrt d`$, $`\epsilon=\min(1,d_H(K,B))`$, using distance infinity for an unbounded K. There is an explicit $`c_{\rm gap}(d)>0`$, independent of the position, diameter or curvature bounds of L, with
$$
 1-J_f(L)/J_* \ge c_{\rm gap}(d)\,\epsilon^{(d+3)/2}. \tag{G2}
$$
In particular for $`d=3`$ the exponent is 3 and the Gaussian candidate squared is $`11.624922994550\ldots`$. The exponent is a proved bound, with no assertion of optimality. This is a geometric loss for the boundary functional. It cannot alone control the cost of isolated random vertices, or justify replacing such a vertex by a cutoff. In particular a finite polytope has zero J.

## 1. An injective change of direction

Use scaled coordinates $`x\in\partial K`$, any supporting unit outer normal n, and set
$$
 h=x\cdot n,\quad v=x-hn,\quad r=|x|,\quad
 a=(2d+1)/d^2,\quad H(t)=\sqrt{t^2+a},\quad s(t)=H(t)-t .
$$
Abbreviate $`H=H(h),\ R=H(r),\ H_1=H(1)=(d+1)/d,\ s=s(h)`$. Define
$$
 w=x+s n=v+Hn,\qquad y=F(x,n)=w/R .
$$
Indeed $`|w|^2=r^2+a`$. The metric projection onto K sends w to x since $`s>0`$. For any fixed y there is at most one $`t>0`$ satisfying $`t^2-|P_K(ty)|^2=a`$. If it holds at t, then $`t>|P_K(ty)|`$. At $`t+u,\ u>0`$, nonexpansiveness gives left hand side at least $`a+2u(t-|P_K(ty)|)>a`$. Nonexpansiveness follows by adding the two supporting inequalities for the projected points and using Cauchy–Schwarz. Thus y determines t, x and n. This proves injectivity even across singular points and requires no origin condition. Surjectivity is unnecessary.

## 2. Tangential Jacobian and its lower bound

At a regular point write $`A=D_{\tan} n\ge0`$, a symmetric operator with determinant $`\kappa_K`$. For a tangent vector $`\xi`$, $`dh(\xi)=v^T A\xi`$ and $`s'=-s/H`$. In the determinant with columns $`D w`$ and w, the tangential and normal blocks are
$$
 \begin{pmatrix} I+sA & v\\ -(s/H)v^T A&H\end{pmatrix}.
$$
Normalizing w divides this determinant by $`R^d`$, by adding multiples of its last column to the derivative columns. The Schur complement gives
$$
 {\cal J}F=H R^{-d}\det(I+s M A),\qquad M=I+vv^T/H^2,\qquad \det M=R^2/H^2. \tag{G3}
$$
Use the spectrum of $`sM^{1/2}AM^{1/2}`$, including zero eigenvalues. The scalar tangent inequality $`1+z\ge H_1(dz)^\beta`$ for $`z\ge0`$ follows by weighted AM–GM, with equality only at $`1/d`$. Therefore
$$
 {\cal J}F\ge H_1^m d^b (sH)^b R^{2\beta-d}(\det A)^\beta .
$$
The product $`s(t)H(t)=a/(1+t/H(t))`$ is strictly decreasing. At fixed r the smallest scalar factor occurs at $`h=r`$. Define the nonnegative loss more precisely by
$$
 \begin{split}
 \psi(r)&=m\log(H_1/R)+b\log(d\,s(r))+\tfrac{db}2(r^2-1),\\
 \Lambda(r,h)&=\psi(r)+b\log\frac{1+r/R}{1+h/H}.
 \end{split}
$$
The lower bound just obtained becomes
$$
 {\cal J}F\ \ge\ e^{\Lambda(r,h)} e^{db(1-r^2)/2}\,\kappa_K^\beta . \tag{G4}
$$
Here $`\psi(1)=0`$, and
$$
 \frac{\psi'(r)}b=dr-\frac1R-\frac{(d+1)r}{R^2}
 =\frac{r-1}{H_1}+\left(\frac1{H_1}-\frac1R\right)
 +(d+1)r\left(\frac1{H_1^2}-\frac1{R^2}\right).
$$
The last two terms have the sign of $`r-1`$. Integrate from 1 to r in either direction to get $`\psi(r)\ge b(r-1)^2/(2H_1)`$. On $`[-2,2]`$ the derivative of $`\log(1+t/H(t))`$ is at least $`a/(2H(2)^3)`$. For $`r\le2`$ use $`|x-n|^2=(r-1)^2+2(r-h)`$. For $`r\ge2`$ use $`|x-n|\le r+1\le3(r-1)`$. Thus
$$
 \Lambda(r,h)\ge c_0 |x-n|^2,\qquad
 c_0=b\min\left(\frac{a}{4H(2)^3},\frac1{18H_1}\right)>0 . \tag{G5}
$$

## 3. Nonsmooth bodies and the measure inequality

Locally cover the boundary by countably many Lipschitz convex graph charts, with the appropriate orientation. For example choose an interior ball, and use graph directions along rays from its center on sufficiently small neighborhoods. The interior ball bounds the angle of supporting planes there. At almost every base point the graph has a quadratic Taylor expansion by [Alexandrov's theorem, Evans–Gariepy, theorem on second differentiability of convex functions](https://eclass.uoa.gr/modules/document/file.php/MATH855/Evans%20L.C.%2C%20Gariepy%20R.F.%20-%20Measure%20theory%20and%20fine%20properties%20of%20functions-CRC%20%281992%29%20%282%29%20%281%29.pdf#page=248). The local version follows on smaller charts by extension as a supremum of supporting planes of bounded slope.

For clarity this supplies the required derivative of the normal even on a surface with singular curvature. Subtract the quadratic Taylor polynomial at a good base point u. At another point $`u+z`$ sandwich each component of a subgradient of the original graph by its forward and backward differences with step $`\delta |z|`$. The error from the quadratic's gradient is bounded by $`O(\delta |z|)+o(|z|)/\delta`$ for each fixed $`\delta>0`$. First let $`|z|\to0`$, then $`\delta\to0`$. Thus the first-order expansion of the normal relative to the regular set holds, with the usual positive semidefinite shape operator. The second-order points map to full surface measure in each Lipschitz graph.

Take a Borel conull subset of these regular points, keeping a single chart for overlaps. On it F is countably Lipschitz. Indeed on a bounded chart group points where differences from each point to every nearby regular point within $`1/j`$ have a common Lipschitz bound j. This exhausts the set by the derivative just proved. One may test on a countable dense subset by relative continuity. Split into pieces of diameter below $`1/j`$ and make them disjoint. The same construction works for the normals. At a.e. density point of each piece the tangential derivative agrees with (G3) by uniqueness of the relative differential. Extend each coordinate Lipschitzly and use the [injective area formula on rectifiable sets, Theorem 24.4](https://www.math.purdue.edu/~torresm/lecture-notes/geometric-measure-theory/Geometric-lecture24.pdf#page=4). The images of different pieces are disjoint by §1. Images of any omitted points need not have measure zero.

Writing $`F(x)=F(x,n(x))`$, this proves the measure comparison
$$
 d\mu(x)=S^{-1}e^{db(1-r^2)/2}\,\kappa_K^\beta\,dS_K,\qquad
 F_*(e^\Lambda\mu)\le\nu . \tag{G6}
$$
Indeed integrate (G4) over the inverse image of any Borel set. A singular part could only use up directions. Scaling L by $`1/\sqrt d`$ gives $`\mu(\partial K)=J_f(L)/J_*`$, since the combined area and curvature factor scales with exponent $`m(1-\beta)=db`$. This proves (G1), including finiteness for unbounded K. The whole space has empty boundary. For the unit ball F is the identity and every inequality is equality. This argument avoids passing an upper bound through an upper semicontinuous limit in the wrong direction.

## 4. A uniform gap, including protrusions

Put $`D=1+\sqrt{2/a}`$. Since $`y\cdot n=H/R`$,
$$
 |y-n|^2=\frac{2|v|^2}{R(R+H)}\le(2/a)|x-n|^2,
 \qquad \max(|x-y|,|n-y|)\le D|x-n|.
$$
If $`\epsilon>0`$, there is either a direction u with $`\sup_{x\in K}x\cdot u\le1-\epsilon`$, or a point $`t u\in K,\ t\ge1+\epsilon,\ |u|=1`$. For compact K this is the support-function characterization of Hausdorff distance, directly from the two ball inclusions. For unbounded K use the second choice.

Take the cap $`U=\{y:|y-u|\le\sqrt\epsilon/4\}`$. For every regular preimage of this cap,
$$
                     |x-n|\ge\epsilon/(4D).
$$
Otherwise $`|x-y|,|n-y|<\epsilon/4`$. In the first case $`x\cdot u\ge1-\epsilon/32-\epsilon/4>1-\epsilon`$. In the second $`|n-u|\le\sqrt\epsilon/2`$, so support gives $`h\ge(1+\epsilon)(1-\epsilon/8)\ge1+3\epsilon/4`$, contradicting $`|h-1|\le |x-n|`$.

By (G5)–(G6) even directions with no regular preimage cost at least the loss stated below. Writing $`\omega_m`$ for the volume of the Euclidean unit m-ball, orthogonal projection of the cap covers the m-ball of radius $`\sqrt\epsilon/8`$, thus
$$
 1-\mu(\partial K)
 \ge \nu(U)\big(1-e^{-c_0\epsilon^2/(16D^2)}\big)
 \ge \underbrace{\frac{\omega_m}{S\,8^m}
      \big(1-e^{-c_0/(16D^2)}\big)}_{c_{\rm gap}(d)}
        \epsilon^{m/2+2}.
$$
The last step uses concavity on $`[0,1]`$ as a function of $`\epsilon^2`$. This proves (G2) and uniqueness. If the dimension drops, the convention $`J_f=0`$ satisfies the same estimate, as does a polytope. Degenerating full-dimensional sequences are already covered without convention.

## 5. Boundary measure and scope of use

For $`\tau=\mu(\partial K)>0`$, let $`\widehat\mu=\mu/\tau`$. Equation (G6) implies
$$
 \int|x-n|^2\,d\mu\le (1-\tau)/c_0,\qquad
 W_2^2(\widehat\mu,\nu)\le
 \frac{2D^2(1-\tau)}{c_0\tau}+8(1-\tau)
$$
in the scaled ambient Euclidean space. For the first bound use $`e^\Lambda\ge1+\Lambda`$. Couple x to y, then couple $`F_*\widehat\mu`$ to $`\nu`$ at squared cost at most $`4(1-\tau)`$, since $`F_*\mu`$ is a common submeasure and the sphere has diameter two. Apply the triangle inequality and square. This concerns the *weighted curvature measure*, without asserting that the sample follows it.

**Application to Gaussian samples.** If the labeled upper and lower bounds give $`c_d\sup_L J_f(L)^{1/b}`$, the candidate Gaussian limit is $`c_d S^{1/b}(d/(2\pi e))^{d/2}`$. For a closed shape class with $`d_H(L/\sqrt d,B)\ge\delta>0`$, the same variational upper bound incurs a factor at most $`(1-c_{\rm gap}\min(1,\delta)^{(d+3)/2})^{1/b}`$. This requires an upper bound valid for the actual class, including escape or visibility constraints retained by any truncation. Applying (G2) only to the hull of retained points cannot penalize a discarded apex. The deterministic bound is valid for arbitrary closed convex competitors, so one may also bound the integral over any measurable part of their regular boundary by positivity. A probability theorem and a conditional empirical conclusion both require additional inputs.

**Reproduction and falsifiers.** This analytic proof uses the two cited geometric theorems. Recompute the Schur complement (G3), use the scalar weighted AM–GM, then check the single derivative in §2 and the cap comparison in §4. A second preimage of a direction, an extra positive curvature term on singular points, or a reversed pushforward inequality would break this proof. None is needed as an assumption. No probability result or formal verification of the measure theory is claimed.

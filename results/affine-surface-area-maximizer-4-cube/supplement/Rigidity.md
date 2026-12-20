# Note Rigidity. Positive curvature, shear averaging and reflection rigidity

Let K be an arbitrary compact convex body with interior in fixed dimension $`d\ge2`$. Let $`L\subseteq K`$ maximize
$$
           \Omega(L)=\int_{\partial L}\kappa^\beta\,dS,\qquad
                  m=d-1,\quad \beta=1/(d+1),\quad b=m\beta .
$$
The integrand uses a.e. generalized curvature. The maximum exists and is positive by [Compactness §1](Compactness.md). The following facts address the maximizing family, without assuming uniqueness.

* Every maximizer has $`\kappa>0`$ at surface-almost every boundary point. Thus $`\nu_L=\kappa^\beta dS`$ has support $`\partial L`$, and $`\overline{\operatorname{ext}L}=\partial L`$. In [LatticeGlobal (LP2)–(LP3)](LatticeGlobal.md), every unweighted optimizing pair has $`Z=\partial L`$ in **all dimensions**, even if strict convexity is unavailable.
* In gauge coordinates the square root of the local determinant power belongs to $`W^{1,2}_{\rm loc}`$, with an inverse-moment bound. In dimension three the distributional Hessian of the gauge in these coordinates has no singular part.
* In dimension three **every** maximizer inherits every reflection symmetry of the wall, including affine conjugates of orthogonal reflections. Two maximizers with the same orthogonal projection onto a plane must coincide. In particular every maximizing body for the cube has the full symmetry of the cube. Its support attains all six wall planes. This narrows the possible shapes. It does not prove they are all identical.

Known results used below include [Sheng–Trudinger–Wang, Theorem 1.1 and Corollary 4.3](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf) on $`C^{1,\alpha}`$ regularity and strict convexity of enclosed maximizing surfaces in dimension three. In particular the density of extreme points in that dimension already follows from their work. Their uniqueness statement at (3.9) is for an auxiliary penalized graph problem. The shear estimates below use only convexity and maximality. We use 3D regularity explicitly in §5.

## 1. Gauge coordinates and positivity

Choose an interior origin of L and let $`P(x)=\inf\{s>0:x\in sL\}`$. This positive homogeneous convex function is globally Lipschitz and comparable to $`|x|`$. Parameterize the positive last-coordinate part of $`\partial L`$ by
$$
        X(y)=(y,1)/\phi(y),\qquad \phi(y)=P(y,1),\quad y\in\mathbb R^m .
$$
Use the corresponding negative chart for the other half. The equator has zero area by radial Lipschitz parametrization. The charts are locally bi-Lipschitz. Write $`A=D^2\phi`$ at a.e. point of second differentiability, i.e. the density of the distributional Hessian, and $`F(A)=(\det A)^\beta,\ f=F(A)`$. The affine area of the chart is
$$
                            \int \phi^{-m} f\,dy .                           \tag{H1}
$$
Indeed $`N=(\nabla\phi,\phi-y\cdot\nabla\phi)`$ has $`N\cdot X=1`$ and annihilates the tangent. The area factor is $`|N|\phi^{-d}`$ by taking the determinant with X. The second form has matrix $`A/(\phi |N|)`$ using $`-N\cdot X_{ij}=\phi_{ij}/\phi`$. Taking the curvature quotient gives (H1). These identities hold at Alexandrov points by the same quadratic expansion. In the negative chart reflect the last coordinate.

The competing gauge $`P+t|\cdot|`$ for $`t>0`$ is at least P, so its body is inside L. Write $`\psi(y)=|(y,1)|`$ and $`B=D^2\psi`$, strictly positive definite. The gain $`F(A+tB)-F(A)`$ is nonnegative, whereas
$`(\phi+t\psi)^{-m}\ge(1-Ct)\phi^{-m}`$ uniformly in both charts for small t. Maximality gives
$$
          \sum_{\pm}\int \phi^{-m}\,[F(A+tB)-F(A)]\,dy
                       \le C' t\,\Omega(L).
$$
On singular A the gain divided by t is at least $`t^{m\beta-1}F(B)\to\infty`$. Fatou therefore forces $`A>0`$ a.e. On compact subcharts differentiating the determinant and applying Fatou gives
$$
                   f\,\mathrm{tr}(A^{-1})\in L^1_{\rm loc},
             \qquad f^{-2/m}\in L^1_{\rm loc}.                              \tag{H2}
$$
The last conclusion follows from $`\mathrm{tr} A^{-1}\ge m(\det A)^{-1/m}`$. Thus the graph has positive Gauss curvature a.e. At a positive definite second-order point the support plane has only one contact since a second contact gives a straight interval in the plane through the point. Such points are exposed. Every nonempty relatively open surface patch has positive area. This proves both full-support assertions.

## 2. Shear averages and the determinant gap

Consider a scalar parameter s of mean zero supported in $`[-h,h]`$, and a coordinate direction i in the base. Replace P by the mean of $`P\circ T_s`$, where
$$
                         T_s(x,z)=(x+s z e_i,z).
$$
Convexity and the mean give a gauge at least P, with the same uniform bounds up to constants. Thus the new body is feasible. In each chart the new gauge is $`\bar\phi=\mathbb E\phi_s`$ with $`\phi_s(y)=\phi(y\pm s e_i)`$. Each shear alone has determinant one and preserves the chart integral by translation. Denote the shifted densities by $`A_s,f_s`$, put $`\bar f=\mathbb E f_s,\ U=\sqrt f`$, and let M be the a.e. Hessian of $`\bar\phi`$. In the order of positive matrices $`M\ge\mathbb E A_s`$ a.e., since averaging the positive singular parts may add to the density. All uses of expectation in this section are elementary integrals over the chosen shifts.

By concavity of $`(\det A)^{1/m}`$ on positive semidefinite matrices, $`F(M)\ge(\mathbb E f_s^{1/b})^b`$. That concavity also follows from the trace infimum over positive matrices of determinant one, by AM–GM. Hölder interpolation between the powers $`1/2`$ and $`1/b`$, then weighted AM–GM, gives
$$
 \bar f\le(\mathbb E\sqrt{f_s})^{2(1-b)/(2-b)}
                    F(M)^{1/(2-b)}
         \le \frac{1-b}{2-b}(\mathbb E\sqrt{f_s})^2+\frac1{2-b}F(M).
$$
In particular
$$
              J_h=F(M)-\bar f\ \ge\ (1-b)\operatorname{Var}(\sqrt{f_s}).
                                                                            \tag{H3}
$$
The stated integrals are finite locally since $`(\det A)^{1/m}\le\mathrm{tr}(A)/m`$.

The weight $`\phi^{-m}`$ cannot simply be held fixed in this comparison. Put $`v_s=(\phi_s-\bar\phi)/\bar\phi`$, so $`\mathbb E v_s=0,\ |v_s|\le C h`$ by global Lipschitz continuity and a positive lower bound. Taylor expansion gives
$$
 \mathbb E[\phi_s^{-m} f_s]\le
  \bar\phi^{-m}\left(\bar f+C h^2\bar f+
           C h\sqrt{\bar f\,\operatorname{Var}(\sqrt{f_s})}\right).
$$
Indeed, in the linear term subtract $`(\mathbb E\sqrt{f_s})^2`$ from $`f_s`$, factor the difference of squares and apply Cauchy–Schwarz. By (H3) absorb the last term into $`\tfrac12 J_h+C'h^2\bar f`$. Integrate in both charts, using (H1), the invariance for each shear and maximality for the averaged gauge. Since $`\bar\phi^{-m}`$ and $`\phi_s^{-m}`$ are uniformly comparable,
$$
                      \sum_{\pm}\int \bar\phi^{-m} J_h\,dy
                                \le C h^2\,\Omega(L).                       \tag{H4}
$$
For s taking the two values $`\pm h`$ equally, (H3)–(H4) bound the squared $`L^2`$ difference quotients of U on compact subcharts. Thus $`U\in W^{1,2}_{\rm loc}`$. For example take a weakly convergent subsequence of the quotients in each direction and integrate against smooth compactly supported tests to identify the weak derivative.

## 3. No singular Hessian in ambient dimension three

Now $`m=2`$. On almost every line parallel to a fixed base coordinate i the function U has a locally absolutely continuous representative with square-integrable derivative, by Sobolev slicing. Also $`U^{-2}=f^{-1}`$ is locally integrable there by (H2) and Fubini. Such a representative is strictly positive on every compact subinterval. Indeed a zero at $`x_0`$ would give $`U(x)^2\le |x-x_0|\int|U'|^2`$ by Cauchy–Schwarz, impossible for the reciprocal integral. This is the dimension-sensitive step.

Use the uniform shift on $`[-h,h]`$ in §2. Write $`y=(x,t)`$ with x the coordinate i and t transverse, and work on a bounded open rectangle with an enlarged buffer. Let $`D^2_{\rm dist}\phi=A\,dy+S`$ be the matrix-valued Hessian measure with singular positive semidefinite part S. The $`ii`$ component on lines disintegrates as
$$
           (D^2_{\rm dist}\phi)_{ii}= (\phi(\cdot,t))''(dx)\,dt .
$$
This follows from integration by parts on smooth tests and Fubini, since the functions on lines are convex with locally bounded slopes. Their second derivative measures have densities $`A_{ii}`$ a.e. on almost every line, by the a.e. Hessian and the one-dimensional second derivative formula. Denote their singular remainders by $`S_t`$. In particular $`(M-\mathbb E A_s)_{ii}`$ equals the convolution of $`S_t`$ along x with the uniform interval kernel, a.e. We also have, on a smaller rectangle,
$$
                     \mathrm{tr}\,M(x,t)\le B(t)/(2h)\quad\text{a.e.}
$$
where $`B(t)<\infty`$ a.e. is independent of h. Indeed averaging a positive measure over the interval in x is dominated there by $`dx/(2h)`$ times its projection to t from the enlarged rectangle. Use the density of the absolutely continuous part of the projected trace measure to bound the density on the left. This argument allows singular transverse projections.

Concavity of F, with its tangent inequality at the positive definite M, now yields
$$
 \begin{split}
 J_h&\ge F(M)-F(\mathbb E A_s)
          \ge\beta F(M)\,\mathrm{tr}\big[M^{-1}(M-\mathbb E A_s)\big]\\
    &\ge\beta F(M)\,(M-\mathbb E A_s)_{ii}/\mathrm{tr}\,M .                  \tag{H5}
 \end{split}
$$
Here $`M>0`$ a.e. by $`A>0`$ a.e. On almost every such line $`F(M)\ge\bar f`$ is bounded below on the smaller interval by a positive constant depending on the line, by positivity and continuity of U on the buffered interval. If I is a compact subinterval in the interior of a slightly larger interval $`I'`$ there, (H5) gives for small h
$$
                 \int_{I'} J_h(x,t)\,dx\ \ge\ c(t)h\,S_t(I),
                  \qquad c(t)>0\quad\text{a.e.}
$$
One may take $`1+B(t)`$ in place of $`B(t)`$ in the denominator. The convolution mass from I is all captured by $`I'`$. Use a sequence $`h\downarrow0`$ to take all a.e. statements simultaneously. Integrating or using Fatou after division by h contradicts (H4) unless $`S_t(I)=0`$ for almost every t. Exhaust by countably many rectangles. This proves $`S_{ii}=0`$ for each coordinate i, hence $`S=0`$ by positivity. Thus $`\phi\in W^{2,1}_{\rm loc}`$. This is a statement on the **distributional Hessian**. It does not assert absolute continuity of every nonlinear Monge–Ampère measure from this fact alone.

## 4. An independent strict convexity check in d=3

The line positivity also excludes boundary segments directly, consistently with the known result. A boundary segment would give an affine interval for $`\phi`$ in some chart after a rotation. In fact central projection of the segment onto the chart gives an interval where the gauge agrees with the affine function supplied by its supporting plane. With base coordinates $`(x,t)`$, subtract this function and take $`t=0`$ on the interval. The result is nonnegative and at most $`C|t|`$ above a fixed smaller x-interval by Lipschitz continuity. For a still smaller nontrivial interval I, convexity in x then gives
$$
                     \int_I A_{xx}(x,t)\,dx\le C' |t|\quad\text{a.e.}
$$
by bounding the endpoint slopes. On almost every vertical t-line over $`x\in I`$, U has a positive continuous representative at zero. Thus $`\int_I U(x,t)\,dx`$ has strictly positive essential lower limit as $`t\to0`$, by Fatou, using these representatives for a.e. t. Cauchy–Schwarz gives
$$
            \int_I f/A_{xx}\,dx\ge(\int_I U\,dx)^2/\int_I A_{xx}\,dx .
$$
The right side would fail to be locally integrable in t. This contradicts (H2) since $`1/A_{xx}\le(A^{-1})_{xx}`$. Thus a segment is impossible.

## 5. Projection uniqueness and reflections in d=3

By the cited $`C^{1,\alpha}`$ regularity, the radial parametrization and every regular local graph change are $`C^1`$ and locally bi-Lipschitz. Here radial transversality follows from the interior ball at the origin. On a graph with the vertical component of the normal bounded away from zero, its gradient is a smooth quotient of components of N. The formula in §1 and §3 show $`N\in W^{1,1}_{\rm loc}`$ in the radial chart. Composition with a locally bi-Lipschitz $`C^1`$ coordinate change and a smooth quotient on the bounded regular range preserves $`W^{1,1}_{\rm loc}`$, by the chain rule or smooth approximation and change of variables. Therefore the physical graph functions are in $`W^{2,1}_{\rm loc}`$ as well.

Suppose two maximizing bodies have common projection D along the last axis. On its interior let their fibers be $`[a_i(y),b_i(y)]`$, with $`a_i,-b_i`$ convex. Both graphs have positive definite Hessian in their convex orientation a.e. by §1. The graphs over the interior cover the affine area, since a point over the edge has a horizontal supporting normal and strict convexity gives a singleton fiber. More explicitly, on the $`C^1`$ boundary the edge points have normals in the equator. Their integrated Gauss curvature is zero by the area formula, so they contribute no affine area. The fiberwise mean of the two bodies, with endpoints the respective means and with closure taken, is convex and is contained in K because the two original points at each base are in K. The graph formula for $`\Omega`$ and strict concavity of $`F=(\det)^\beta`$ on positive definite matrices show that the mean also maximizes and
$$
                 D^2 a_1=D^2 a_2,\qquad D^2 b_1=D^2 b_2\quad\text{a.e.}
$$
Indeed the determinant root is concave with equality on positive matrices only for proportional matrices, by the trace-infimum formula. The power $`b<1`$ removes all unequal proportional cases. The absence of singular Hessians is essential here. The two endpoint differences are affine functions on the connected projection interior. At the edge the fiber thicknesses tend to zero by compactness and strict convexity. Hence the affine functions agree there and so coincide everywhere. Call their common value l. The two bodies differ by a shear and translation in the fiber direction.

To eliminate this freedom, every maximizing body has a wall-contact support normal with nonzero component in the fiber direction. Otherwise apply the linear map stretching that direction by $`1+t`$. Its support increase at a unit normal u is at most $`C t |u_d|`$. The maximal positive violation of the wall inequalities is $`o(t)`$, since any sequence of violating normals has all its cluster points at contacts, assumed horizontal. Shrinking the stretched body toward an interior ball center of K by a fraction $`o(t)`$ restores feasibility. For a ball of radius r and maximal violation e, the fraction $`e/(r+e)`$ suffices. The resulting affine determinant exceeds one for small t, contradicting maximality since $`\Omega`$ scales by the determinant magnitude to power b.

Apply this to the mean body. Such a contact projects into the interior of D, since an edge contact would have a horizontal normal too, contradicting uniqueness of the normal by $`C^1`$. At the contact, the relevant endpoint height is bounded on one side by the affine wall support, with equality. The individual heights of the two bodies average to it and obey the same bound, hence both achieve equality. Their first derivatives there must both be the derivative of the wall support. Thus $`l=0`$ and $`\nabla l=0`$ at that point. The affine l is identically zero, proving uniqueness with the prescribed projection.

If K is reflection invariant, the reflected maximizing body has the same projection onto the mirror, hence agrees with the original. Affine covariance gives the conjugate statement. Coordinate sign changes and swaps generate the cube symmetries. Each coordinate pair of wall planes must be touched, since otherwise one can stretch the body in the unused direction. This last assertion uses the box constraints.

**Reproduction and limitations.** Check the homogeneous area factor (H1), the shifted weight covariance in (H4), and the linear-in-h lower cost of a singular slice in (H5). The proof of projection uniqueness would fail if equality of a.e. Hessians were used without controlling the singular part. The argument does not force two arbitrary maximizers to have the same projection. It also does not extend the inverse-square line argument to $`m>2`$, for which (H2) has a weaker exponent. The results are analytic, without machine verification. The lattice implication uses [LatticeGlobal](LatticeGlobal.md), only after the geometric proof.

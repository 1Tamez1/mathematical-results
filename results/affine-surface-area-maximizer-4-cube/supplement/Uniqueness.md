# Note Uniqueness. Unique enclosed affine-area maximizer in three dimensions

For compact convex bodies in $`\mathbb R^3`$ write
$$
  \Omega(L)=\int_{\partial L}\kappa_L^{1/4}\,dS,\qquad
  A(K)=\max_{L\subseteq K}\Omega(L),
$$
with a.e. generalized curvature and zero value for sets of empty interior. Let K have interior. Then

1. **There is exactly one maximizing L**, denoted $`M(K)`$.
2. If $`rB\subseteq K\subseteq RB`$ for the Euclidean unit ball B with a suitable choice of origin, then for every nonempty compact convex $`L\subseteq K`$
$$
       d_H(L,M(K))\le 18000\,\frac{R^2}{r}
                         \big(1-\Omega(L)/A(K)\big)^{1/4}.                    \tag{U1}
$$
3. The enclosed value has the Brunn–Minkowski inequality
$$
       A((1-t)K_0+tK_1)^{2/3}\ge
                    (1-t)A(K_0)^{2/3}+t A(K_1)^{2/3},\quad 0\le t\le1.       \tag{U2}
$$
This is an inequality for the **enclosed maximum**. The interpolation used to prove it is contained in the Minkowski mean and can differ from it. Its special feature in dimension three is an exact match of two exponents.

Existence, positivity, compact upper semicontinuity and the affine transformation formula $`\Omega(TL)=|\det T|^{1/2}\Omega(L)`$ for nonsingular linear T are as in [Compactness §1](Compactness.md). No optimizer regularity theorem or elliptic-type hypothesis is required. For background see [Sheng–Trudinger–Wang, Math. Z. 2006](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf) on regularity and [Schneider, Theorem 1](https://home.mathematik.uni-freiburg.de/rschnei/Aff.surf.ell.type.pdf#page=2) on elliptic-type walls.

## 1. Synchronized parallel sections

Fix a unit vector e. For $`i=0,1`$ let $`L_i`$ have interior, its projection on e being $`[a_i,a_i+\ell_i]`$. At $`0\le s\le1`$ take the nonempty planar sections
$$
     D_i(s)=\{y\in e^\perp : (a_i+\ell_i s)e+y\in L_i\}.
$$
Use the subscript t for scalar interpolation with weights $`1-t,t`$, taking the interpolated lower endpoint $`a_t`$ and width $`\ell_t`$. Define $`Q=Q_{e,t}(L_0,L_1)`$ by the sections $`D_t(s)=(1-t)D_0(s)+tD_1(s)`$ at height $`a_t+\ell_t s`$. Thus Q consists of the means of points in the two bodies at equal *relative* height. It is compact by the closed matching constraint, convex by its linearity, full-dimensional, and
$$
   Q\subseteq(1-t)L_0+tL_1,\qquad
   \boxed{\quad\frac{\Omega(Q)}{\sqrt{\ell_t}}\ge
             (1-t)\frac{\Omega(L_0)}{\sqrt{\ell_0}}
                  +t\frac{\Omega(L_1)}{\sqrt{\ell_1}} .\quad}                \tag{U3}
$$

First suppose both bodies are smooth with everywhere positive Gauss curvature. Write $`n=n(\theta)`$ for a unit vector of the oriented transverse plane, $`\tau=\partial_\theta n`$, and h for the section support in direction n, as a function of $`s,\theta`$. In the open slab it is smooth, by transverse cutting and positive curvature of each section. The parametrization of the side and its outer unit normal are
$$
   X=(a+\ell s)e+h n+h_\theta\tau,\qquad
   N=\frac{n-(h_s/\ell)e}{W},\qquad W=\sqrt{1+(h_s/\ell)^2}.
$$
Put $`J=h+h_{\theta\theta}`$. The tangent vectors are $`\ell e+h_s n+h_{s\theta}\tau,\ J\tau`$, the area Jacobian is $`\ell J W`$, and the matrix of $`-N\cdot X_{ij}`$ is $`\operatorname{diag}(-h_{ss},J)/W`$. Thus $`J,-h_{ss}>0`$ and
$$
        \kappa=\frac{-h_{ss}}{\ell^2 J W^4},\qquad
        \frac{\Omega(L)}{\sqrt\ell}
               =\int_0^1\int_0^{2\pi}(-h_{ss})^{1/4}J^{3/4}\,d\theta\,ds .    \tag{U4}
$$
For Q, $`h_t=(1-t)h_0+t h_1`$, with both displayed positive quantities still positive in the open slab. The two endpoint sections are singletons and have zero surface area. Consequently (U4) applies also to Q, without any condition on its tips. Concavity of $`x^{1/4}y^{3/4}`$ on positive pairs, equivalently two-term Hölder, proves (U3).

## 2. Passing to arbitrary bodies

For clarity, we need approximations recovering affine area, since arbitrary polytopal approximations do not recover it. Translate the interior origin of L to zero, write P for its convex homogeneous gauge and use a smooth nonnegative unit-mass mollifier supported in the unit ball with rescalings $`\rho_\epsilon`$. The smooth strongly convex defining function
$$
            G_\epsilon=P*\rho_\epsilon+\epsilon |x|^2
$$
gives $`L_\epsilon=\{G_\epsilon\le1\}`$ with smooth positively curved boundary for small $`\epsilon>0`$. The minimum is less than one. The gauge is Lipschitz and comparable to $`|x|`$, so on every ray the boundary position differs from that of L by $`O(\epsilon)`$ uniformly. Translate back for the corresponding approximants.

For almost every radial direction P has a second-order expansion at the point x of $`\partial L`$ on that ray. This follows by Alexandrov differentiability in the ambient annulus, homogeneity and polar coordinates. At the approximating boundary point $`x_\epsilon`$ on the same ray the gradients and Hessians of $`G_\epsilon`$ converge to those of the expansion at x. Indeed the remainder on the $`O(\epsilon)`$-ball is $`o(\epsilon^2)`$, and derivatives through order two of the mollifier have $`L^1`$ norms $`O(\epsilon^{-j})`$. The added quadratic goes to zero with its derivatives. The radial derivatives of the limit are positive by $`\nabla P(x)\cdot x=1`$. Hence normal, radial area Jacobian and curvature of these level surfaces converge to the corresponding quantities at the second-order point. Explicitly the area density on directions v is $`|x|^2/(N\cdot v)`$ and the second form is the tangential restriction of the defining Hessian divided by the gradient norm. These formulas also follow by solving the quadratic expansion for the normal height. The radial parametrization is bi-Lipschitz. Fatou on the sphere and upper semicontinuity give
$`\Omega(L_\epsilon)\to\Omega(L)`$.

The paired operation is continuous for Hausdorff convergence of two full-dimensional bodies. Limits of matching pairs still match, since extrema of their projections converge. For the reverse inclusion, first take a pair at a common interior fraction s. Approximate each point in its approximating body and move it on a segment toward the upper or lower endpoint section as needed to attain s exactly. The displacement is $`o(1)`$ since s is separated from 0 and 1. A pair at either endpoint can first be moved arbitrarily little toward any one fixed matching interior pair by a common convex combination. This proves both Hausdorff inclusions by compactness. Apply upper semicontinuity to the approximating Q and the recovering property to each input. This proves (U3) without any regularity assumption.

## 3. Equal widths and uniqueness

If $`L_0,L_1`$ maximize in the same K, so does their synchronized mean at $`t=1/2`$, for each e, since
$$
  1\ge\Omega(Q)/A(K)\ge
       \sqrt{(\ell_0+\ell_1)/2}\,\frac{\ell_0^{-1/2}+\ell_1^{-1/2}}2\ge1 .
$$
Strict convexity of $`x^{-1/2}`$ gives $`\ell_0=\ell_1`$. Thus **all** maximizers have equal widths in **every** direction. For a fixed e the resulting Q is itself a maximizer, so it has these same widths, including in directions other than e. It lies inside $`(L_0+L_1)/2`$, which also has exactly these widths by additivity of support functions. Equality of opposite support sums under inclusion forces equality of both supports separately. We obtain
$$
                       Q_{e,1/2}(L_0,L_1)=(L_0+L_1)/2                       \tag{U5}
$$
for every e. No equality analysis of the sectional Hessians in (U4) is necessary.

For almost every direction u both support points $`x_i(u)`$ are unique, by differentiability of the two support functions. Their midpoint must be realized by a matching pair in (U5), and equality of the support values forces the pair to use precisely these two points. Thus
$$
             (x_0(u)-x_1(u))\cdot e=a_0(e)-a_1(e).
$$
Use three orthonormal e's. The point difference is a fixed vector v, so by continuity the support functions differ by $`u\cdot v`$ everywhere. Hence $`L_0=L_1+v`$.

If $`v\ne0`$, K contains $`L_1+[0,v]`$. Write $`e'=v/|v|`$ and take K inside $`RB`$. The map
$$
              x\longmapsto x+\left(\tfrac12+(x\cdot e')/(2R)\right)v
$$
sends $`L_1`$ into this segment sum and has determinant $`1+|v|/(2R)>1`$, contradicting maximality. Thus the optimizer is unique.

For (U2) take $`L_i=M(K_i)`$ and use (U3). Hölder gives
$$
 \sum_i t_i A(K_i)^{2/3}
   =\sum_i t_i\,\ell_i^{1/3}\left(A(K_i)/\sqrt{\ell_i}\right)^{2/3}
   \le \ell_t^{1/3}
                 \left(\sum_i t_i A(K_i)/\sqrt{\ell_i}\right)^{2/3}
   \le \Omega(Q)^{2/3},
$$
where $`t_0=1-t,t_1=t`$. The inclusion in (U3) finishes the proof.

## 4. A quantitative form

Assume $`rB\subseteq K\subseteq RB`$ and take any $`L_0,L_1`$ with $`\Omega(L_i)\ge(1-\delta)A(K)`$, where $`0<\delta\le1/2`$. The proof gives a bound for their mutual distance. For each e apply (U3) with $`t=1/2`$ and put $`x=(\ell_0-\ell_1)/(\ell_0+\ell_1)`$. Then
$$
  \frac1{1-\delta}\ \ge\
   \frac{(1+x)^{-1/2}+(1-x)^{-1/2}}2\ \ge\ 1+\tfrac38 x^2 .
$$
The last inequality follows by the even power series on $`|x|<1`$. Since $`\ell_i\le2R`$, this proves
$$
     |\ell_0(e)-\ell_1(e)|\le 10R\sqrt\delta .                              \tag{U6}
$$
Every such Q again has value at least $`(1-\delta)A(K)`$. Apply (U6) to Q against each input in any direction. By inclusion, the missing support of Q relative to $`(L_0+L_1)/2`$ is nonnegative and at most the missing width, hence at most $`10R\sqrt\delta`$ on unit directions.

Write $`H_i`$ for the homogeneous support functions, $`f=H_0-H_1`$. At any u with $`|u|\le1`$ choose a matching pair $`y_i`$ attaining the support of Q at u. Thus
$$
    0\le H_i(u)-u\cdot y_i\le D:=20R\sqrt\delta,\qquad
    |(y_0-y_1)\cdot e-(a_0-a_1)|\le10R\sqrt\delta .
$$
The second statement uses equal normalized heights and (U6). For a real step s put
$`\Delta_s^2 H_i(u)=H_i(u+s e)+H_i(u-s e)-2H_i(u)\ge0`$.
The quantity $`H_i(u+s e)-H_i(u)-s e\cdot y_i`$ is at least $`-D`$, and at most $`\Delta_s^2 H_i(u)+D`$ by using the lower bound at the opposite step. Subtracting gives
$$
 |f(u+s e)-f(u)-s(a_0-a_1)|
    \le \Delta_s^2(H_0+H_1)(u)+2D+10R\sqrt\delta |s|.                       \tag{U7}
$$
This use of finite differences avoids estimates on the variation of individual support points.

Use e successively along three fixed orthonormal axes, going from 0 to a unit vector u by adding its three coordinates in order. All intermediate points have norm at most one. Divide each axis segment into $`N=\lceil\delta^{-1/4}\rceil`$ equal signed steps s, $`|s|\le1/N`$. In (U7) the second differences telescope to the difference of the two end increments, bounded by $`4R|s|`$ by Lipschitz continuity. Thus the error on each segment is at most
$$
         4R/N+40R\sqrt\delta N+10R\sqrt\delta\le94R\delta^{1/4}.
$$
For v with the three coordinates $`a_0(e)-a_1(e)`$, the support formula for Hausdorff distance now gives
$$
                      d_H(L_0,L_1+v)\le\eta:=300R\delta^{1/4}.             \tag{U8}
$$
If $`\eta/r\ge1`$, the bound $`2R`$ on the original distance suffices for (U1). Otherwise K enlarged by $`\eta B`$ contains $`L_1+[0,v]`$ and is inside $`(1+\eta/r)K`$. The segment stretch from §3, also allowing $`v=0`$ by continuity, gives
$$
    (1-\delta)\sqrt{1+|v|/(2R)}\le(1+\eta/r)^{3/2}.
$$
Consequently $`|v|/(2R)\le 28\eta/r+8\delta`$, using $`(1+x)^3\le1+7x`$ on $`[0,1]`$ and $`(1-\delta)^{-2}\le1+8\delta`$ on $`[0,1/2]`$, with the sharper bound 4 for the latter factor when multiplying the $`7x`$ term. Combining this with (U8) proves the stated constant. For larger deficits $`2R`$ suffices, and at zero deficit use §3. Choosing $`L_1=M(K)`$ proves (U1).

## 5. Implications and boundaries

* The optimizer respects every affine symmetry by uniqueness. Under Hausdorff convergence of walls with full-dimensional limit, it varies continuously. Indeed for $`K\supseteq rB,\ d_H(K,K')\le\epsilon r,\ 0<\epsilon<1`$, support inequalities give $`(1-\epsilon)K\subseteq K'\subseteq(1+\epsilon)K`$. Thus $`M(K')/(1+\epsilon)\subseteq K`$ has relative value at least $`((1-\epsilon)/(1+\epsilon))^{3/2}`$. Apply (U1). In particular the dependence is locally $`1/4`$-Hölder.
* In [LatticeGlobal](LatticeGlobal.md) the optimizer family for a three-dimensional uniform wall is now a singleton. Combining with [Rigidity §1](Rigidity.md), any admissible maximizing hull and site pair must be $`(M(K),\partial M(K))`$. This last implication uses the density of extreme points and the separate site constraint, beyond weak convergence of any empirical law. The same deterministic uniqueness can be used in a continuous probability law with this variational problem, subject to all the separate probabilistic bounds.
* In dimensions $`d\ge4`$ the corresponding sectional support integrand involves $`(-h_{ss})^{1/(d+1)}\det(\nabla^2_S h+h I)^{d/(d+1)}`$, where the matrix size is $`d-2`$. Its total homogeneity $`(d-1)^2/(d+1)`$ exceeds one, precluding this joint concavity. We do not extrapolate uniqueness. The power and constant in (U1) are sufficient bounds without sharpness assertions.

**Reproduce and test.** Check the mixed second-form entry is zero in (U4), use precisely the same *relative* height in the two sections, and apply the equal-width argument again to Q in **all** directions. Using ordinary Minkowski addition in place of Q discards (U4). Approximating arbitrary bodies by polytopes would give a vacuous lower bound in (U3). The proof is analytic. The links below are prior inputs or explicitly separated consequences.

Inputs: Note [Compactness](Compactness.md), Note [Rigidity](Rigidity.md), Note [LatticeGlobal](LatticeGlobal.md).

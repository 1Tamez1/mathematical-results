# Note RD3. Positive curvature at weighted affine-area maxima by centered sections

## 1. Statements

Put $`m=d-1\ge1,\ \beta=1/(m+2),\ b=m\beta`$. Let $`K`$ be a compact convex body with interior and $`w>0`$ a continuous function on $`K`$. Put
$$
  \varpi(t)=t+\sup\{|w(x)-w(y)|:x,y\in K,\ |x-y|\le t\}.
$$
Suppose $`M\subseteq K`$ is a convex body with interior, a Hausdorff local maximum among enclosed bodies of
$$
        J(L)=\int_{\partial L} w(x)\,\kappa_L(x)^\beta\,dS(x)+\Psi(L),      \tag{1}
$$
where $`\kappa_L`$ is generalized Gauss curvature a.e., $`dS`$ ordinary surface area, and the optional term satisfies
$`|\Psi(N)-\Psi(M)|\le C|N\triangle M|`$ for all sufficiently close enclosed bodies. An inward local maximum, with the comparison and last assumption only for $`N\subseteq M`$, suffices. For [CT1, (C1)–(C2)](CT1-Continuous.md) the applicable weight is $`w=f^b`$ and $`\Psi=0`$.

**D8.** With $`G=\kappa_M^\beta`$, there are constants $`c,C>0`$ such that at all small $`t>0`$,
$$
  S\{x\in\partial M:G(x)\le c t^b\varpi(t)^{-2/[(m+1)(m+2)]}\}
                    \le C\varpi(t)^{2/(m+1)} .                              \tag{2}
$$
In particular $`G>0`$ surface-a.e. The weighted affine measure has support $`\partial M`$, and exposed points are dense in $`\partial M`$. No modulus beyond continuity is needed for these conclusions.

**D9.** If $`w`$ is Hölder with exponent $`0<a\le1`$ and $`m(m+1)>2a`$, then for small $`s>0`$
$$
                 S\{G\le s\}\le C s^{\,2a(m+2)/(m(m+1)-2a)}.               \tag{3}
$$
When $`w`$ is Lipschitz, for $`m>1`$ we have the stronger endpoint bound
$`\int_{\partial M} G^{-2/(m-1)}\,dS\le C`$.
For $`m=1`$ and Lipschitz $`w`$ one has $`G\ge c>0`$ a.e.

**D10.** The estimates follow from the following local statements. Use an interior origin and write $`P`$ for the gauge of $`M`$. In any rotated chart write $`u(y)=P(y,1),\ y\in\mathbb R^m`$ and $`F=(\det D^2u_{\rm ac})^\beta`$, taking the a.c. Hessian density. Use sections
$$
   S=\{u<\ell\},\qquad \ell\text{ affine},\quad
      x=\text{barycenter of }S,\quad h=\ell(x)-u(x)>0,\quad |x|\le R .
$$
Here $`S`$ is bounded, $`R`$ is fixed, and $`\tfrac12 S`$ denotes homothety about $`x`$. Set $`\zeta=h^b |S|^{-2\beta}`$. For small heights,
$$
              \int_S F\,dy\asymp \zeta |S| .                              \tag{4}
$$
For $`0<\theta\le1/2`$ satisfying $`\varpi(\theta h)\le L\theta`$ with $`L`$ fixed, we have
$$
 \begin{split}
 \fint_{\frac12 S}
     \left(F/\zeta+\theta^{(m-1)/(m+1)}\right)^{-2/(m-1)}\,dy
        &\le C &&(m>1),\\
 |\{y\in\tfrac12 S:F(y)<c\zeta\}| &\le C\theta |S| &&(m=1).
 \end{split}                                                               \tag{5}
$$
All constants can depend on the ball bounds of $`M`$ about the origin, the dimension, $`R`$, positive upper and lower bounds on $`w`$, the local comparison radius and the constant for $`\Psi`$, also on $`L`$ in (5). The small-height threshold in (4) can be taken using just these data. Thresholds for (2)–(3) may also use the modulus of continuity, and the estimates in D9 allow dependence on the indicated Hölder or Lipschitz bounds.

The issue for continuous weights can already be seen in the inward gauge perturbation $`P+\epsilon|\cdot|`$ of [Rigidity, §1](Rigidity.md). Its gain on a singular a.e. Hessian has order at least $`\epsilon^b`$, whereas the weight error can be larger. We will normalize a section and test with a convex function whose Monge–Ampère measure is chosen there.

## 2. Centered sections and a covering

Centered sections are classical. See for example [Jhaveri and Savin, Lemmas 2.8–2.10](https://yash-jhaveri.github.io/degeneratedensities.pdf#page=7). We give the needed facts for gauges.

For any $`x`$ and $`h>0`$, minimize
$$
         \int_{\mathbb R^m}
              (u(x)+h+a\cdot(y-x)-u(y))_+\,dy
$$
over slopes $`a`$. This is finite for zero slope. If $`a\cdot e\ge P(e,0)`$ for any unit vector $`e`$, the gap along $`x+t e`$ is at least $`h`$ for all $`t\ge0`$, by subadditivity of $`P`$. The integral is infinite by the Lipschitz bound in a tube. Hence a minimizer exists by the resulting bound on the slopes and Fatou's lemma. It satisfies all inequalities strictly and with a positive margin by compactness, so sections for nearby slopes are bounded in a common ball by $`u(y)\ge P(y,0)-P(0,-1)`$. Differentiation gives $`\int_S(y-x)\,dy=0`$. The zero set of the gap is the boundary of $`S`$, by concavity and the positive gap at $`x`$. This proves existence with the specified barycenter. The same slope bound holds for every bounded section.

By John's ellipsoid theorem use coordinates $`y=x+T z`$ with
$$
              \mathbb B_m\subseteq S'=T^{-1}(S-x)\subseteq C_m\mathbb B_m
$$
using open balls. Indeed, first normalize with some center by that theorem. The barycenter stays a dimensional distance from each supporting plane by integrating the distances over the inscribed unit ball and using the upper volume bound. Then translate and rescale. In particular these sections have bounded asymmetry about $`x`$. The maximum gap $`\ell-u`$ is at most $`C h`$, by the concavity inequality at $`x`$ on a chord through a maximum. For $`|x|\le R,\ h\le1`$ all sections are in a fixed bounded chart region. Indeed if $`x+v`$ is in the section so is $`x-c_m v`$ for a fixed $`c_m>0`$. The corresponding weighted mean of the values of $`u`$ is bounded by $`\ell(x)`$, and $`u(y)\gtrsim\sqrt{1+|y|^2}`$. Also $`S`$ contains the Euclidean ball of radius $`c h`$ at $`x`$ by the slope bounds.

For each common small $`h`$, a finite collection of centered sections $`S_i`$ can be chosen with
$$
         \{|x|\le R\}\subseteq\bigcup_i \tfrac12 S_i,\qquad
                              \sum_i |S_i|\le C .                           \tag{6}
$$
Here is a detail important when sections have very different aspect ratios. Suppose two sections $`S_1,S_2`$ of the same height have intersecting $`\epsilon`$-copies about their centers, with $`\epsilon\le1/2`$. At an intersection point $`z`$ one has $`|\ell_1-\ell_2|\le C h`$, and on $`S_2`$ one has $`\ell_1-\ell_2\le C h`$ since $`\ell_1-u`$ has this upper bound globally. The normalized coordinates of $`S_2`$ give a fixed ball around $`z`$ in $`S_2`$ in those coordinates. Hence the affine difference is bounded in absolute value by $`C' h`$ throughout $`S_2`$. In particular $`u-\ell_1\le C'h`$ there. By convexity and the value $`-h`$ at $`x_1`$, this gives $`S_2\subseteq C'' S_1`$, a dilation about $`x_1`$. In the normalized coordinates of $`S_1`$, both sections now have bounded diameter, so their centers are within $`C'''\epsilon`$ of one another there. Fix $`\epsilon`$ so small that $`x_2\in\frac12 S_1`$. Take a maximal family with disjoint $`\epsilon`$-copies. It is finite by the radius and location bounds, covers as asserted, and disjointness gives the sum bound.

## 3. Perturbation inside a section

The graph area formula in CT1 §4 gives the weighted element
$$
     w((y,1)/u(y))\,u(y)^{-m} F(y)\,dy .
$$
On bounded chart portions this has coefficient between fixed positive constants in front of $`F`$. Ordinary surface area is comparable to $`dy`$ by the radial bi-Lipschitz parametrization. In the coordinates above let
$$
             U(z)=(u-\ell)(x+Tz)/h,\qquad
                  f=(\det D^2 U_{\rm ac})^\beta.
$$
Then $`-C\le U<0`$ on $`S'`$, $`U(0)=-1`$, and $`F(x+Tz)\asymp\zeta f(z)`$. In fact $`F=h^b|\det T|^{-2\beta} f`$.

We have $`\int_{S'} f\le C`$. To see this, for smooth strictly convex $`U`$ with these bounds use
$$
  \int_{S'}\frac{\det D^2 U}{(1+|\nabla U|)^{m+1}}\le C_m,\qquad
                       \int_{S'}(1+|\nabla U|)\le C .
$$
The first follows by changing variables under the gradient, the second by the oscillation bound and integrating variation on coordinate lines. Hölder gives the result since $`(m+1)\beta=1-\beta`$. For general $`U`$ first exhaust by smaller concentric dilates of $`S'`$ with scalar factors below one, applying convolution and a vanishing strictly convex quadratic on each such dilate. The estimates hold uniformly there. Hessian densities converge a.e. by differentiation of measures, giving the result by Fatou and exhaustion.

Take a convex $`\phi`$ on a neighborhood of $`\overline{S'}`$ satisfying $`-1/4\le\phi\le-1/8`$ there. On $`S'`$ replace $`U`$ by
$$
           U_\lambda=U+\lambda(\phi-U)_+,\qquad 0<\lambda\le1/2.
$$
It is the maximum of $`U`$ and $`(1-\lambda)U+\lambda\phi`$, and equals $`U`$ on a collar of the boundary. Undo the normalization and extend by the original $`u`$ outside $`S`$. Homogeneous extension gives a convex positive gauge greater than or equal to $`P`$, unchanged elsewhere. Indeed it is locally convex by the perspective formula and unchanged in a neighborhood of the chart equator, so is convex also globally by line restriction and positivity through zero. The new body $`N`$ lies in $`M`$, its radial motion is $`O(\lambda h)`$, and $`|M\triangle N|\le C\lambda h |S|`$ by radial integration. Thus the comparison in (1) is available at small $`h`$ and
$$
                 \frac{|\Psi(M)-\Psi(N)|}{\zeta |S|}
                         \le C\lambda h^{1-b}\le C\lambda .
$$

Write $`v=(\det D^2 U_{\rm ac})^{1/m}=f^{1/b},\ V=(\det D^2\phi_{\rm ac})^{1/m}`$. On $`\frac12 S'`$, $`U\le-1/2`$ by convexity, so the perturbation there uses the second branch. The determinant power of the new Hessian is at least $`[(1-\lambda)v+\lambda V]^b`$ there by determinant-root concavity. Everywhere on $`S'`$ it is at least $`(1-\lambda)^b f`$ since $`U_\lambda-(1-\lambda)U`$ is convex. The physical coefficient in front of $`F`$ changes by at most $`C\varpi(\lambda h)`$, using $`\varpi(Ct)\le\lceil C\rceil\varpi(t)`$ for $`C\ge1`$ by convexity of $`K`$. Use its positive lower bound on the gain, and integrate the baseline loss using $`\int f\le C`$. After dividing by $`h^b|\det T|^{1-2\beta}\asymp\zeta|S|`$, maximality gives
$$
 \int_{\frac12 S'} \left[
       ((1-\lambda)v+\lambda V)^b-((1-\lambda)v)^b\right]dz
                        \le C(\lambda+\varpi(\lambda h)).                  \tag{7}
$$
In particular the right side is at most $`C_L\lambda`$ when $`\lambda\ge\theta`$ and the premise of (5) holds, by subdividing into at most $`2\lambda/\theta`$ increments.

For the lower bound in (4), take fixed $`\lambda=1/2`$ and a fixed small positive quadratic added to the constant $`-3/16`$ in $`\phi`$. Then $`V\ge c>0`$. The new affine term on $`\tfrac12 S'`$ alone is at least $`c'\zeta|S|`$ after undoing the normalization. The cost from $`\Psi`$ divided by $`\zeta|S|`$ tends to zero as $`h\downarrow0`$. Outside $`S'`$ there is no change. Thus the old integral on $`S'`$ must be bounded below by a fixed positive constant in normalized units. Together with the upper estimate this proves (4).

## 4. A determinant test for small densities

We use the elementary convex Hessian construction in [RD2, §2](RD2-InverseDensity.md). Given a nonnegative integrable density $`D`$ of integral one carried by $`\tfrac12 S'`$, we can take $`\phi`$ as in §3 with
$$
                               V\ge c_m D^{1/m}\quad\text{a.e.}             \tag{8}
$$
Indeed rescale the fixed containing ball to the unit ball. The construction gives a convex function on a three times larger ball of uniformly bounded absolute value with Monge–Ampère measure dominating the prescribed probability. The determinant of the a.e. Hessian is its density a.e. Translate the function by a constant and scale its values by a small fixed factor to fit the required range, returning to the normalized chart. Only the finite-measure construction of RD2 is used here. In $`m=1`$ one can just integrate the density twice and make the same bounded adjustment.

For $`m>1`$ set
$$
    r=\frac2{m-1},\qquad \epsilon=\theta^{(m-1)/(m+1)},\qquad
       k=(f+\epsilon)^{-r},\qquad H=\int_{\frac12 S'} k\,dz .
$$
We need $`H\le C`$. Suppose $`H\ge1`$, use $`D={\bf1}_{\frac12 S'} k/H`$ in (8) and $`\lambda=\theta`$ in (7). In its nonnegative integrand we may replace $`V`$ by $`V_0=c_m (k/H)^{1/m}`$ on the half section. There one has
$$
       (1-\theta)v+\theta V_0\le C(f+\epsilon)^{1/b}
$$
since $`1/b+r/m=(m+1)/(m-1)`$ and $`\theta=\epsilon^{(m+1)/(m-1)}`$. The gain in (7) is therefore at least
$$
 b\theta V_0((1-\theta)v+\theta V_0)^{b-1}
       \ge c\theta H^{-1/m}(f+\epsilon)^{-r/m+(b-1)/b}
       = c\theta H^{-1/m} k .
$$
Integrating and using (7) gives $`H^{1-1/m}\le C_L`$. This proves the first bound of (5) since $`F/\zeta\asymp f`$ and $`|S'|\asymp1`$.

When $`m=1`$, $`b=1/3`$. Let $`E\subseteq\tfrac12 S'`$ be the set $`f<c_0`$, of length $`a`$. Fix $`c_1>0`$ small so that $`\lambda=c_1 a\le1/2`$. If $`\lambda<\theta`$ we already have $`a\le\theta/c_1`$. Otherwise use $`D={\bf 1}_E/a`$, so $`\lambda V\ge c c_1`$ on $`E`$. Choose $`c_0\le (c c_1)^b/2`$. Then (7) implies
$$
                     \tfrac12 (c c_1)^b a\le C_L c_1 a.
$$
For $`c_1`$ sufficiently small this is impossible at positive $`a`$, proving the second bound of (5).

## 5. From sections to the boundary

Use (6) at fixed height $`h`$. Since $`|S|\le C`$, all the factors $`\zeta`$ are at least $`c h^b`$. Thus in $`m>1`$, summing (5) gives
$$
     \int_{|y|\le R}
           \left(F/h^b+\theta^{(m-1)/(m+1)}\right)^{-2/(m-1)}dy\le C_L      \tag{9}
$$
under the same condition on $`\theta,h`$. In particular
$$
 |\{|y|\le R:F\le c h^b\theta^{(m-1)/(m+1)}\}|\le C_L\theta^{2/(m+1)} .
$$
This last bound also holds when $`m=1`$, directly by (5)–(6), reducing $`c`$ to include the non-strict level set.

Choose $`\theta=B\varpi(t),\ h=t/\theta`$, with $`B`$ fixed large enough for $`h\le1/B`$ to lie in the stated range and $`B\ge1`$. Take $`t`$ small so that $`\theta\le1/2`$. The premise holds with $`L=1`$. Since
$$
               b-\frac{m-1}{m+1}=\frac2{(m+1)(m+2)},
$$
this is (2) for the chart density. Finitely many such bounded charts cover the sphere. The affine element formula and radial area comparison give $`G\asymp F`$ there a.e., so (2) follows. The zero-curvature set lies in all the indicated sublevel sets, hence has zero surface area. At surface points with positive definite second-order graph expansion the tangent plane supports at that point alone, since a second contact would give a segment contradicting the expansion. Such points have full area, proving the support and density assertions of D8.

If $`\varpi(t)\le C t^a`$, the threshold in (2) dominates a constant times $`t^{[m(m+1)-2a]/[(m+1)(m+2)]}`$. This yields (3) and the positive lower bound for the planar Lipschitz case. When $`m>1`$ and $`w`$ is Lipschitz, fix a sufficiently small $`h>0`$ and take $`\theta\downarrow0`$ in (9) with fixed $`L`$. Monotone convergence and the same finite cover give the claimed integral. This finishes D9.

The argument gives a.e. positivity, with no deduction of pointwise positive curvature, strict convexity in all dimensions or uniqueness. It uses no differentiability of the weight. The estimates are upper bounds on sublevel mass and are not claimed to have optimal powers.

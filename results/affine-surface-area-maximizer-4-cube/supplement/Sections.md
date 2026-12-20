# Note Sections. Intrinsic cap estimates for enclosed affine-area maximizers

Throughout this note $`d=m+1\ge3`$. Let $`K`$ be a compact convex wall with interior. Write $`A(K)=\max_{L\subseteq K}\Omega(L)`$, where the affine measure of L is $`\nu_L=\kappa_L^\beta\,dS`$ with the a.e. generalized curvature, $`\Omega=\nu_L(\partial L)`$, $`\beta=1/(d+1)`$, $`b=(d-1)/(d+1)`$. A cap C of L is the intersection with any open halfspace of positive intercepted volume. Its surface part is denoted by $`\Gamma=\partial L\cap C`$, with no contribution from the cut face. The following constants depend only on d.

For any full-dimensional $`L\subseteq K`$ with deficit $`\delta=A(K)-\Omega(L)`$,
$$
 \boxed{ \qquad c_d |C|^b\ \le\ \nu_L(\Gamma)+\delta,\qquad
                  \nu_L(\Gamma)\le C_d |C|^b .\qquad}                       \tag{S1}
$$
The right inequality holds for every convex body. The lower bound is local even on arbitrarily eccentric caps. It has no regularity or strict convexity requirement. In particular every maximizing body M has $`\nu_M(\Gamma)\asymp_d |C|^b`$ simultaneously on all caps.

There is a stronger statement. Choose an interior origin o of L in affine normal position, meaning an affine change about o gives $`B\subseteq L\subseteq C(d)B`$ for a fixed dimensional constant. Such a choice can for example be obtained from a maximum-volume inscribed simplex. The cone measure is $`d\gamma=((x-o)\cdot N(x))\,dS/d`$, with total mass $`|L|`$. For any measurable $`E\subseteq\Gamma`$, $`\theta=\gamma(E)/\gamma(\Gamma)`$,
$$
             \nu_L(E)+\delta\ge c_d |C|^b\theta^{d/2},\qquad
             \nu_L(E)\le C_d |C|^b\theta^\beta .                            \tag{S2}
$$
If $`\delta=0`$, $`g=d\nu_L/d\gamma`$ further satisfies the strong inverse estimate
$$
   \left(\fint_\Gamma g\,d\gamma\right)
   \left(\fint_\Gamma g^{-2/(d-2)}\,d\gamma\right)^{(d-2)/2}\le C_d .          \tag{S3}
$$
Here each average divides by $`\gamma(\Gamma)`$. This is the $`A_{d/2}`$ weight condition **on the cap family**. It includes $`A_2`$ in d=4. It does not assert a corresponding estimate on arbitrary Euclidean balls. The estimate in [Inverse](Inverse.md) was a global one, without the local volume and cone factors.

## 1. Normalizing a cap

Apply the affine normalization above. To see the elementary simplex construction, on a maximum-volume simplex each barycentric coordinate of any point of L has absolute value at most one by replacing one vertex. Send this simplex to a fixed regular simplex about o with inradius one. All assertions are preserved since volume and cone mass transform by $`|\det T|`$ and affine mass and deficit by $`|\det T|^b`$. We write $`B\subset L\subset R B`$, where R is dimensional. No bound on K itself is required.

Take the cap $`x_d>\ell`$, where $`H=\max_L x_d\in[1,R]`$. Treat first $`\ell\ge H/2`$. Let $`P`$ be the gauge of L, $`\phi(y)=P(y,1)`$ on $`\mathbb R^m`$, $`a_0=1/H`$, $`a=1/\ell-a_0>0`$. Write $`S_j=\{y:\phi<a_0+ja\}`$, $`j=1,2`$. They lie in $`|y|\le3R`$. The minimum of $`\phi`$ is $`a_0`$, attained at some $`y_*`$. Put $`V=|S_1|`$; $`V\le|S_2|\le2^m V`$ by convexity and contraction toward $`y_*`$. The parametrization $`X=(y,1)/\phi`$ identifies $`\Gamma`$ with $`S_1`$, and [Rigidity (H1)](Rigidity.md) gives
$$
   d\gamma=\phi^{-d}\,dy/d,\qquad d\nu_L=\phi^{-m} f\,dy,
   \qquad f=(\det D^2\phi)^\beta .
$$
Use a.e. Hessians throughout. The volume of the physical cap satisfies
$$
             |C|=\frac1d\int_{S_1}(\phi^{-d}-\ell^d)\,dy\asymp aV .         \tag{S4}
$$
Indeed the integrand is comparable to $`a_0+a-\phi`$, which is at least $`a/2`$ on the contraction of $`S_1`$ by one half toward $`y_*`$. Thus $`\theta\asymp |X^{-1}(E)|/V`$. All comparisons in these two sections use dimensional constants only.

## 2. Upper estimate with no control of edge slopes

Normalize $`S_j`$ by $`y=y_c+Tz`$ so its image D satisfies $`B^m\subset D\subset C_mB^m`$, using the simplex argument on the closure. Then $`|\det T|\asymp V`$. Write
$$
 v(z)=\frac{\phi(y_c+Tz)-a_0}{a},\qquad
       F(z)=(\det D^2 v)^\beta,\qquad
              f(y_c+Tz)=(a^m/|\det T|^2)^\beta F(z).                        \tag{S5}
$$
One has $`0\le v\le2`$. At distance at least $`\eta>0`$ from $`\partial D`$ every subgradient is bounded by $`2/\eta`$ by one-dimensional convexity. Hence the integral of the a.e. determinant on this inner set is at most $`C\eta^{-m}`$. This follows by the subgradient-image volume bound, or by convolving v on the interior, adding a vanishing strictly convex quadratic, applying change of variables to its injective gradient and using Fatou. The convolved Hessians converge to the a.e. density at almost every point.

A boundary layer of width $`\eta\le1`$ has volume $`O(\eta)`$ by the inner unit ball and homothetic contraction. On the layer of distances between $`\eta/2`$ and $`\eta`$, Hölder now bounds the mass of F by $`C\eta^{1-\beta-m\beta}=C\eta^\beta`$. Sum geometrically. For any measurable $`E'\subset D`$ with $`0<|E'|<1`$, take $`\eta=|E'|`$. On the inner part Hölder gives $`C|E'|^{1-\beta}\eta^{-m\beta}=C|E'|^\beta`$ as well. The same bound up to constants holds for larger sets by the whole-domain bound. Therefore
$$
          \int_{E'} F\le C |E'|^\beta,\qquad
                  \int_{S_j} f\le C(aV)^b .                                \tag{S6}
$$
The latter follows by (S5), since $`1-2\beta=m\beta=b`$. This proves the upper part of (S2) in the thin cap, with no bound on the boundary gradient of the normalized convex graph.

## 3. Perturbing only in a double section

Now normalize $`S_2`$ as in (S5), and write $`D_1\subset D`$ for the image of $`S_1`$. Take any nonnegative probability density $`\rho`$ on $`D_1`$, extended by zero to D. By [Inverse (I3)](Inverse.md) there is a convex 1-Lipschitz function U with $`U(0)=0`$, $`\det D^2U\ge |B^m|\rho`$ a.e. In particular $`|U|\le C_m`$ on D. Choose a fixed small $`c_0>0`$ such that $`Q=3/2+c_0 U\in[5/4,7/4]`$ there. With $`0<t<1/2`$ use the replacement
$$
        v_t=\max(v,(1-t)v+t Q) \quad\text{on D}.                            \tag{S7}
$$
It equals v near the edge $`v=2`$, and equals the second branch on $`D_1`$. Undo (S5) and use the homogeneous extension of the gauge on the positive cone of this patch, leaving all other points unchanged. This gives a convex homogeneous function by the perspective formula and local convexity on lines away from zero. On lines through zero use positivity. It is at least P, so the resulting body lies inside L. The nonsmooth joining locus does not reduce the a.e. determinant estimate on either open branch, and on any tie set the a.e. Hessians agree at almost every density point.

The density factor from the weight $`\phi^{-m}`$ loses at most a relative $`Ct`$, and the determinant factor retains at least $`(1-t)^b F`$. On the preimage $`E'\subset D_1`$ of E it is also at least $`c t^b\rho^\beta`$. Keep this latter bound on $`E'`$ and the original lower estimate elsewhere. Since the affine mass outside the patch is unchanged and the total possible increase is at most $`\delta`$, (S5)–(S6) give, for $`\rho=1_{E'}/|E'|`$ and small t,
$$
   \nu_L(E)+\delta\ \ge\ (aV)^b\big[c\, t^b |E'|^{1-\beta}-C t\big].         \tag{S8}
$$
Use $`t=c_1\theta^{d/2}`$ with a small dimensional $`c_1`$, since $`|E'|\asymp\theta`$ and $`(1-\beta)/(1-b)=d/2`$. This proves (S2) and hence (S1) for these caps.

## 4. Strong inverse moment and broad caps

For a maximizer $`D^2v>0`$ a.e. by Rigidity. In (S7) use the relative increase over the bound $`(1-t)^b F`$. The weight is bounded below, and the total lost to the changes in that bound and in the weight is $`O(t)`$ in normalized units. On $`D_1`$ divide by t and use Fatou on the nonnegative determinant increments to obtain
$$
  C\ \ge\ \int_{D_1} F\,\mathrm{tr}((D^2v)^{-1} D^2 U)
      \ \ge\ c\int_{D_1} F^{-2/m}\rho^{1/m} .
$$
The second inequality uses the trace–determinant inequality. Taking all probability densities $`\rho`$ gives $`\int_{D_1}F^{-2/(m-1)}\le C`$ by $`L^m`$ duality. Together with (S5)–(S6) this proves (S3), since $`|D_1|\asymp1`$ and $`\phi\asymp1`$.

For $`\ell<H/2`$, the cap contains the contraction of L by factor $`1/(4R)`$ about a chosen top point up to its cut boundary, since the total axial width is at most $`2R`$ and $`H\ge1`$. Thus $`|C|\asymp1,\ \gamma(\Gamma)\asymp1`$ in the chosen coordinates. Use the whole-body estimates of Inverse (I1)–(I2), noting that cone measure and radial sphere measure have uniformly comparable densities in these coordinates. For the upper subset estimate one may also just use $`\int_{\partial L}\kappa\,dS\le |\mathbb S^{d-1}|`$, bounded area and comparability of area to cone measure. This proves all three assertions on broad caps, even if the cut passes through the origin or beyond it.

## 5. Consequences and limits

* On a maximizing M, normalize $`g`$ by its cap average. Its distribution under the normalized cone measure on the cap has tail at most $`C u^{-1/(1-\beta)}`$ above $`u>1`$, by the upper part of (S2) applied to a superlevel set and (S1). Thus its moments of any fixed order below $`1+1/d`$ are bounded uniformly. The reciprocal moment in (S3) holds at the written endpoint. Both estimates survive affine normalization of arbitrarily flat or eccentric caps.
* If the deficit is positive, (S1) still forces $`\nu_L(\Gamma)\ge(c_d/2)|C|^b`$ once $`|C|\ge(2\delta/c_d)^{1/b}`$. An inference at every smaller cap for a near maximizer would be false. Intersect a smooth maximizing ball with a polyhedral cone whose tip lies inside the ball at the upper end, so only a cap tending to zero is removed. More explicitly use supporting halfspaces of the cone $`x_d\le1-\epsilon-\sqrt\epsilon\max_{i<d}|x_i|`$ on the unit ball. The modified bodies agree with the ball outside a shrinking cap, yet their sufficiently small top caps have zero affine mass.
* For every maximizing M the mass of a cap with twice the depth is bounded above by a dimensional constant times the original mass. Indeed shrink the deeper cap toward a top point by one half and apply (S1). This is a doubling assertion about **affine mass**. It does not imply doubling of the full Monge–Ampère measure by the argument here.
* On the normalized D of (S5), the inverse estimate on $`D_1`$ bounds the measure where $`\det D^2v`$ is tiny. In particular every $`E'\subset D_1`$ satisfies $`\int_{E'}\det D^2v\ge c |E'|^{1+(m-1)(m+2)/2}`$ by Hölder. No pointwise lower bound follows. Nor does the proof establish unrestricted uniqueness in dimension four or higher.

**Checks.** Use the doubled section to make the competitor exactly equal to the old gauge near its boundary, even when the exposed face is not a point. Use a dyadic boundary decomposition before applying Hölder in (S6); a uniform bound on the total gradient image of the normalized section is not available. The only optimality input in (S8) is the absolute deficit. The argument is analytic and uses no empirical law, determinant PDE estimate or Lean assumption.

Inputs: Note [Rigidity](Rigidity.md), Note [Inverse](Inverse.md).

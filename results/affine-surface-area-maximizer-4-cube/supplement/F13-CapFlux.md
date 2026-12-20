# Note F13. A zero-integral correction to the upper tangent at the cube contacts

## 1. Statements

Use the original $`[-1,1]^4`$, generalized affine area $`\Omega`$, zero volume coefficient. The reference $`M`$ is first-order stationary as in Note [J1](J1-Stationary.md) (1). The target $`N`$ is **any** unconditional convex body with unit axial intercepts. This includes either order of every possible pair of global maximizers, by Note [J1](J1-Stationary.md) and J2. Use the fixed shift $`a=1/7`$ and set
$$
  \alpha=4/5,\quad \beta=1/5,\quad b=3/5,\quad k=4b,\qquad
  \delta=\beta-ba=4/35,\quad \mu=1-2\delta=27/35,\quad \sigma=\delta/\mu=4/27 .
$$

**F1.** There is an explicit divergence correction to Note [F12](F12-WeightTest.md) (2), given in (3)–(4) below. It preserves the exact integral comparison even for a rough target. The adjusted upper tangent test is still affine in the target Hessian before comparison with the determinant product. Thus the scalar elimination of Note [F12](F12-WeightTest.md) §4 applies with updated affine coefficients.

**F2.** On sufficiently small reference vertex neighborhoods, the corrected upper tangent dominates for *all* these targets, with the quantitative remainder (6). The constants are uniform. No closeness, two-sided weight ratio bounds, target pressure equation or leading asymptotic agreement is assumed. The proof covers all matrices in the closed target interval at each admissible weight. This removes the obstruction in Note [F11](F11-ShiftedDual.md) F3 there. The uncorrected upper tangent can fail even at realizable smooth data with the full cube symmetry.

**F3.** To certify a unique global maximizer it suffices to find one such $`M`$ for which the corrected upper tangent dominates at every remaining pair of weights allowed by Note [F12](F12-WeightTest.md) (10), for the full target matrix interval. One may add a further divergence with the properties specified in §6. The test on the remaining region, including the transition of the cutoff, is open. The correction gives no sign for that transition by itself.

## 2. Integral and flux

Use the open probability simplex of four weights $`w`$, with $`u=(w_1,w_2,w_3)`$, $`x=u-e/4,\ e=(1,1,1)^t`$. Recall the chart of Note [F12](F12-WeightTest.md) §§2–3,
$$
 \begin{split}
 F&=\max_{X\in M,\ X_i>0}\sum_i w_i\log X_i,\quad
 H=\sum_i w_i\log w_i,\quad P=(H'')^{-1}=\operatorname{diag}u-uu^t,\\
 p&=d_x(F+aH),\quad \psi=(F+aH)^*\ \text{in }x,\quad v=e^{-k\psi},\\
 x&=d_p\psi,\quad L=d_p^2\psi,\quad z=(x,L-kxx^t),\\
 \Phi(z)&=(\det P)^{-\alpha-ba}\det(P-aL)^\alpha\det((1+a)L-P)^\beta .
 \end{split}                                                            \tag{1}
$$
Put bars on the corresponding variables at $`N`$, paired at the same $`p`$. Hessians at $`N`$ are used a.e. and $`0<\bar P/(1+a)\le\bar L\le\bar P/a`$. With
$$
        G_0=1+d\log\Phi(z)[\bar z-z]-\Phi(\bar z)/\Phi(z)
$$
we have $`\Omega(M)-\Omega(N)=16\int\bar v\Phi(z)G_0\,dp`$.

In the chart omitting $`w_4`$, set $`s=1-w_4,\ \bar s=1-\bar w_4,\ d=\bar s/s,\ L_{ss}=e^t L e,\ \bar L_{ss}=e^t\bar L e`$. We will use the functions
$$
 \begin{split}
  \pi(t)&=\frac{a(1-t)}{a+t},\quad l(q)=\frac{a+q}{a(1+a)},\quad
  S(t)=\frac{\beta(1+a)}{1-t}-\frac{\alpha a}{t},\\
  Q(t)&=\delta-S(t),\qquad R(t)=(a+t)S(t),\quad l(\pi(t))=\frac1{a+t}.
 \end{split}                                                            \tag{2}
$$
Subscripts $`r,t`$ on their values refer to $`t_r=2/9,\ t_t=1/2`$, so $`\pi_r=7/23,\ \pi_t=1/9,\ l_r=63/23,\ l_t=14/9`$. In particular $`R_r=-138/1715`$ and $`S_t=2\delta`$. Put
$$
           K(d)=R_r\left(\frac{d^\sigma-1}{\sigma}-(d-1)\right)\ge0 .
$$
This choice makes $`R_r+K'(d)=R_r d^{\sigma-1}`$, with $`K(1)=K'(1)=0`$.

Choose a smooth cutoff $`\chi(s)`$ equal to one for $`s\le\epsilon`$ and zero for $`s\ge2\epsilon`$, with $`0\le\chi\le1`$ and $`0<\epsilon<1/4`$ sufficiently small. In this chart use
$$
 \begin{split}
  D_4&=\frac{\operatorname{div}_p(\bar v\Phi(z)\chi(s)K(d)e)}
                   {\bar v\Phi(z)}\\
     &=\chi(s)\left[K(d)(\partial_e\log\Phi(z)-k e\cdot\bar x)
          +dK'(d)\left(\frac{\bar L_{ss}}{\bar s}-\frac{L_{ss}}s\right)\right]
       +\chi'(s)L_{ss}K(d) .                                               \tag{3}
 \end{split}
$$
Here $`\partial_e`$ moves $`p`$ in direction $`e`$. Use the same rule for $`D_j`$ in the chart omitting $`w_j`$. The changes of centered coordinates are linear with determinant of absolute value one, and the dual changes are contragredient. In particular $`\Phi,v,\bar v,dp`$ are unchanged in the integral. The supports are disjoint. With a fixed $`0<\tau<1`$ sufficiently close to one, put
$$
       G_\tau=G_0+\tau\sum_j D_j,\qquad
       \Omega(M)-\Omega(N)=16\int_{\mathbb R^3}\bar v\Phi(z)G_\tau\,dp .     \tag{4}
$$

To prove (4), the product rule applies locally a.e. by local $`C^{1,1}`$ regularity of $`\bar\psi`$. Both the vector in (3) and its divergence are integrable. Indeed $`|K|+d|K'|\le C(1+d)`$, $`L_{ss}/s,\bar L_{ss}/\bar s\le 1/a`$ by the matrix intervals, and $`\partial_e\log\Phi`$ is bounded on this cap by §3. Also $`\bar v/v`$ is bounded, $`v\Phi\,dp`$ is proportional to the reference area law and $`1+d\le 1+\sum_i\bar w_i/w_i`$ is integrable against it by Note [F12](F12-WeightTest.md) §3. Integrating with smooth cutoffs on balls increasing to the whole space gives zero integral for the divergence. At fixed reference and paired weights, the addition is affine in $`\bar L`$, proving F1 by the calculation in Note [F12](F12-WeightTest.md) §4.

## 3. Uniform reduction at a vertex

In the fourth chart let
$$
  y=u/s,\quad n=\sqrt y,\quad S_0=\operatorname{diag}\sqrt u,\quad
  X=\operatorname{diag}(\bar u_i/u_i),\quad d=n^t Xn,\quad
  \bar n=X^{1/2}n/\sqrt d .
$$
Square roots of vectors are componentwise. Henceforth $`X`$ is a matrix. Put $`J=I-snn^t,\ \bar J=I-\bar s\bar n\bar n^t`$ and normalize matrices by congruence with $`A=J^{-1/2}S_0^{-1}`$, writing $`B^\#=ABA^t`$. Thus $`P^\#=I`$. Take
$$
 \begin{split}
   T&=(L^\#)^{-1}-aI,\qquad \Pi=\pi(T),\\
   B_*&=J^{-1/2}X^{1/2}\bar J^{1/2},\qquad
   \bar P^\#=B_* B_*^t,\qquad \bar L^\#=B_* l(Y) B_*^t,\quad 0\le Y\le I .
 \end{split}                                                            \tag{5}
$$
Use spectral calculus. All allowed $`\bar L`$ occur, and $`X=I,Y=\Pi`$ represents the reference. In this notation the asserted bound at $`s\le\epsilon`$ is
$$
             G_\tau\ \ge\
        c_0 \frac{\|X-I\|^2+\|Y-\Pi\|^2}{1+\operatorname{tr} X}            \tag{6}
$$
for a fixed $`c_0>0`$, using Frobenius norms. The weights may be any from the stated class, even when $`Y`$ is chosen independently.

Write $`E=nn^t,\ T_0=t_r E+t_t(I-E),\ \Pi_0=\pi(T_0)`$. Uniformly as $`s\downarrow0`$,
$$
 \begin{split}
      T&=T_0+O(s^{2/9}),\qquad
      (Le)_i/u_i=l_r+O(s^{2/9}),\qquad L_{ss}/s=l_r+O(s^{2/9}),\\
      \partial_e\log\Phi(z)-k e\cdot\bar x&=l_r+o(1),\qquad
      \bar L_{ss}/\bar s=(1-\bar s) l(q),\qquad q=\bar n^t Y\bar n .
 \end{split}                                                            \tag{7}
$$
Indeed $`T=J^{1/2}S_0 F''S_0 J^{1/2}`$. Use Note [F11](F11-ShiftedDual.md) (10)–(11), with the angular estimates in Note [F10](F10-RayPressure.md) §2. Multiplying $`L^\#`$ by the normalized radial vector gives the formula for $`L_{ss}`$. In the equation $`L^{-1}Le=e`$ use (11) there with $`|Le|=O(s)`$, giving the coordinate estimates for $`Le`$. In detail,
$`(a+1/2)(Le)_i/u_i=1+(5/18)L_{ss}/s+O(s^{2/9})`$.

For $`f(q)=q^\beta(1-q)^\alpha,\ \mathfrak f(Y)=\det f(Y)`$ one has $`\Phi=\mathrm{const}_a(\det P)^\delta\mathfrak f(\Pi)`$ by (1). Along $`\partial_e`$ the derivatives of $`\log u_i`$ are the displayed coordinate estimates, that of $`\log w_4`$ is $`O(s)`$, and those of $`\log y_i`$ are $`O(s^{2/9})`$. In particular $`\partial_e T=O(s^{2/9})`$. To see the error control up to the sides, the remainder in $`S_0 F''S_0`$ is a matrix with entries $`\sqrt{y_i y_j}\,O_*(s^{2/9})`$ by [F11](F11-ShiftedDual.md) (11) after subtracting $`aH''`$. The stars allow $`s\partial_s`$ and angular derivatives. The derivative of the root factors is controlled by the logarithmic estimates. Thus $`\partial_e\log\Phi=3\delta l_r+O(s^{2/9})`$, since $`\det P=\prod_i w_i`$. Also $`\bar s=O(s^{(a+2/9)/(1+a)})`$ by Note [F12](F12-WeightTest.md) (4), and $`3\delta l_r+3k/4=l_r`$. The last identity of (7) follows by (5).

Define the model, with the same $`n,X,Y,d,q`$, by
$$
 \begin{split}
 H_\tau={}&1-3\delta+Q(T_0):X+R(T_0):X^{1/2}l(Y)X^{1/2}
          -(\det X)^\delta\mathfrak f(Y)/\mathfrak f(\Pi_0)\\
       &+\tau\{l_r K(d)+dK'(d)(l(q)-l_r)\}.
 \end{split}                                                            \tag{8}
$$
The term with $`dK'`$ has continuous value zero at $`d=0`$. On the inner cap,
$$
                     G_\tau-H_\tau=o(1+\operatorname{tr}X) .              \tag{9}
$$
Moreover the difference tends to zero in $`C^2`$ in the independent variables $`X,Y`$ on a fixed small neighborhood of $`I,\Pi_0`$, uniformly in $`n`$ and $`M`$.

Indeed Note [F12](F12-WeightTest.md) (6) gives the uncorrected affine part as
$$
      1-3\delta+Q(T):\bar P^\#+R(T):\bar L^\#
                       +(Q(T)-kR(T))[Z,Z],\qquad Z=A(\bar u-u).
$$
Its determinant ratio is $`(\det\bar P^\#)^\delta\mathfrak f(Y)/\mathfrak f(\Pi)`$. Here $`\det\bar P^\#=(\det X)(1-\bar s)/(1-s)`$ and $`|Z|^2\le C(s+\bar s\operatorname{tr}X)`$, by summing $`\bar u_i^2/u_i`$ and $`u_i`$. Replacing $`B_*`$ by $`X^{1/2}`$ in either congruence in (5) costs $`O((s+\bar s)\operatorname{tr}X)`$. These estimates and $`3\delta<1`$ give (9) using (7), with the bound on $`K,dK'`$ from §2. Near the reference, $`d`$ stays bounded below, $`\bar s=sd`$, and $`X,Y,I-Y`$ stay uniformly positive definite. The same expressions then converge with the two indicated derivatives by smooth dependence, including the term in $`Z=\sqrt s\,J^{-1/2}(X-I)n`$. No derivative of the target as a function of its weights is needed in this comparison.

## 4. A global inequality for the model

Allow all unit $`n`$ with nonnegative components, nonnegative diagonal $`X`$ and $`0\le Y\le I`$. First take $`\tau=1`$. With
$$
           C(q)=\delta\{(1+2a)l(q)-1\}=(1+63q)/70,\qquad
           W=X^{1/2} C(Y) X^{1/2},
$$
one has $`C(\pi_t)=\delta`$. Resolve the linear terms in (8) into the $`n`$ direction and the transverse plane. Use $`Q_r+R_r l_r=\delta`$, $`S_t=2\delta`$ and the identity for $`R_r+K'`$. This gives
$$
  H_1=1-3\delta+\delta d+l_r K(d)+R_r d^\sigma(l(q)-l_r)
          +\operatorname{tr}((I-E)W)
          -(\det X)^\delta\mathfrak f(Y)/\mathfrak f(\Pi_0).              \tag{10}
$$
Terms containing $`q`$ and multiplied by $`d^\sigma`$ are read as zero at $`d=0`$.

For $`X>0`$, the determinant of the compression of $`W`$ to $`n^\perp`$ equals $`\det W\,n^t W^{-1}n`$ by cofactors. Cauchy–Schwarz bounds this below by $`\det W/(n^t W n)`$ and $`n^t W n=d C(q)`$ since $`C`$ is affine. Therefore
$$
       \operatorname{tr}((I-E) W)\ge 2\delta h,\qquad
                   h^2=\frac{\det X\,\det C(Y)}{d C(q)\delta^2},
                   \quad h\ge0.                                          \tag{11}
$$

Put $`g(q)=f(q)/C(q)^\delta`$. Its logarithmic derivative on $`(0,1)`$ has numerator $`(1-9q)(1+31q)`$ over the positive denominator $`5q(1-q)(1+63q)`$. Thus $`g`$ increases strictly up to $`\pi_t`$ and decreases strictly afterwards. One eigenvalue of $`Y`$ is at most $`q`$, one is at least $`q`$. Bounding the product of the three $`g`$'s by $`g(q)g(\pi_t)^2`$ now gives
$$
 \begin{split}
 (\det X)^\delta\mathfrak f(Y)/\mathfrak f(\Pi_0)
    &\le d^\delta h^{2\delta} f(q)/f(\pi_r)\\
    &\le 2\delta h+\mu d^\sigma (f(q)/f(\pi_r))^{1/\mu}\\
    &\le 2\delta h+\mu d^\sigma+R_r d^\sigma(l(q)-l_r) .                  \tag{12}
 \end{split}
$$
The middle step is weighted arithmetic-geometric mean. For the last step, $`q^{7/27}(1-q)^{28/27}`$ has second derivative with the sign of $`10q^2-4q-5`$ in the interior. After normalization to value one at $`\pi_r`$, its tangent there is $`1+R_r(l(q)-l_r)/\mu`$ and takes value $`5/9`$ at one. Thus it dominates strictly away from $`\pi_r`$, first by strict concavity and then by convexity of the function from the inflection point to one.

Subtracting (12) proves
$$
                  H_1\ge \mu[1+\sigma(d-1)-d^\sigma]+l_r K(d)\ge0.       \tag{13}
$$
This passes to singular $`X`$ by continuity. Equality requires $`d=1`$. In particular (11)–(12) also pass by continuity at any possible equality. Equality in the scalar tangent gives $`q=\pi_r`$, and the arithmetic-geometric mean then gives $`h=1`$. Thus $`X`$ is invertible. The product bound on $`g`$, since $`\pi_r>\pi_t`$, forces eigenvalues $`\pi_r,\pi_t,\pi_t`$, with $`\bar n`$ in the top eigenspace. Equality in Cauchy–Schwarz gives $`Wn`$ parallel to $`n`$. But $`Wn=C(\pi_r)Xn`$. Hence $`Xn=n,\ \bar n=n`$ and $`Y=\Pi_0`$. Equality in the transverse trace bound gives $`W|_{n^\perp}=\delta I`$, whence $`X=I`$. Conversely $`I,\Pi_0`$ gives equality.

Finally $`H_1\ge c_1\operatorname{tr}X`$ for $`\operatorname{tr}X`$ sufficiently large, uniformly. In (10), $`\delta d+l_rK(d)=Q_r d+O(1+d^\sigma)`$, $`Q_r>0`$, the transverse trace is at least $`(\operatorname{tr}X-d)/70`$, and the determinant ratio is at most $`C_1(\operatorname{tr}X)^{3\delta}`$.

## 5. Strict margin and transfer

There is a uniform quadratic lower bound for $`H_0`$ near $`I,\Pi_0`$. Indeed in independent matrix variables $`X`$ and $`D=X^{1/2}l(Y)X^{1/2}`$, this is exactly the normalized tangent gap of the function (1) of $`P,L`$ treated as independent, at $`P=I,L=l(\Pi_0)`$. The Hessian calculation Note [F11](F11-ShiftedDual.md) (15) applies with $`Z=0`$ and arbitrary symmetric increments of both matrices. In fact the first line and the negative square there are the two log determinant derivatives with the affine matrix arguments. The completion in [F11](F11-ShiftedDual.md) §4 uses no constraint on the increment of $`P`$. Here all $`t_i`$ lie in $`[11/50,51/100]`$, so $`B_{ij}\ge3/100`$, $`\gamma>0`$ there and after elimination of the $`L`$ increment at least $`5/8`$ of the positive diagonal part remains. With zero $`P`$ increment the $`L`$ part is positive definite by $`\gamma>0`$. This proves strict positivity of the gap Hessian. The change from $`X,Y`$ to $`X,D`$ is locally invertible and smooth. The value and first derivatives vanish at equality. Compactness in $`n`$ proves the stated uniform bound.

For $`0<\tau<1`$, $`H_\tau=(1-\tau)H_0+\tau H_1`$. Near equality this is bounded below by the preceding quadratic times $`1-\tau`$. At large trace, the linear bound of §4 persists for $`\tau`$ sufficiently close to one since $`|H_1-H_0|\le C(1+\operatorname{tr}X)`$. On the remaining compact set outside the fixed equality neighborhood $`H_1`$ is strictly positive uniformly by §4, and the same holds for $`H_\tau`$ sufficiently close to $`H_1`$. Fix one such $`\tau<1`$.

By (9) the estimates at large trace and on the remaining compact set persist at sufficiently small $`s`$. Near equality the Hessian of $`H_\tau`$ is uniformly positive definite on a possibly smaller neighborhood by the quadratic bound at equality and compactness. One may use the strict uniform gap on the intervening compact annulus. By the $`C^2`$ statement after (9) this positive Hessian persists for $`G_\tau`$. The actual equality point $`I,\Pi`$ tends uniformly to $`I,\Pi_0`$. At $`I,\Pi`$, $`G_\tau`$ has value and first derivatives zero. For (3) this uses $`K(1)=K'(1)=0`$ and exact equality of the two $`L_{ss}/s`$ ratios there. Taylor's formula proves (6) near equality, and the large and bounded trace estimates give (6) elsewhere, after decreasing $`c_0`$. This proves F2 uniformly at all four vertices.

## 6. The remaining global test

Take one stationary $`M`$. On the remaining set $`\max_i w_i<1-\epsilon`$, require for each $`p`$ with distinct entries including $`p_4=0`$ that
$$
           G_\tau\ge0\qquad\text{for all }\bar w\text{ satisfying}\quad
        \frac{p_i-p_j}{1+a}\le\log\frac{\bar w_i}{\bar w_j}
                              \le\frac{p_i-p_j}a\quad(p_i>p_j),
          \qquad \frac{\bar P}{1+a}\le\bar L\le\frac{\bar P}a .           \tag{14}
$$
The condition is unchanged as a sufficient test if in (14) one adds to $`G_\tau`$ a term of the form
$$
       (\bar v\Phi)^{-1}\operatorname{div}_p
                         (\bar v\Phi\,V_*(p,\bar x))
$$
with $`V_*`$ smooth, compactly supported in the remaining open $`p`$-region uniformly in $`\bar x`$, smooth through the closed target simplex. The integral of the addition vanishes, and at fixed weights the addition is again affine in $`\bar L`$. More generally only zero integral for all the tested bodies, no change on the inner caps and affinity in $`\bar L`$ are used here for such a replacement.

A global maximizer exists by compactness and upper semicontinuity as in Note [MP1](MP1-MountainPass.md) §2, with positive area by the inscribed ball. For any global maximizer $`N`$, the weights obey the constraints in (14) by Note [F12](F12-WeightTest.md) F3. The hyperplanes of tied entries are null. Thus (4), (6), and (14) imply $`\Omega(M)\ge\Omega(N)`$, hence equality. On each inner cap $`\bar x=x`$ a.e. and so everywhere by continuity. The two dual potentials are analytic on $`\mathbb R^3`$ by Note [F11](F11-ShiftedDual.md) §2 applied to both stationary bodies. Thus their gradients coincide everywhere. The constant difference is zero by the vertex values under duality, and the log supports determine the bodies by Note [Q4](Q4-SimplexEntropy.md) §2. This gives F3. Equivalently a tie forces a strict failure in the remaining region for every stationary reference and every such correction, using a distinct maximizing target.

The restriction to the remaining region is material. Cutting off (3) introduces $`\chi' L_{ss} K`$, which can have the wrong sign. No estimate here settles (14), or the weaker comparison limited to actual paired maximizing targets.

## 7. Inputs and scope

* Note [F12](F12-WeightTest.md), §§1–4 and (10). Rough comparison with a J1 reference, cap weight bounds, integrability, matrix interval and scalar test, target weight constraints.
* Note [F11](F11-ShiftedDual.md), §§1–4 and F3. Stationary chart, uniform expansions including derivatives, strict independent matrix Hessian via (15), and the obstruction for the uncorrected comparison.
* Note [F10](F10-RayPressure.md), §2 (9)–(10). Angular error estimates as extended to stationary bodies in Note [F11](F11-ShiftedDual.md) §2.
* Note [J1](J1-Stationary.md), (1) and J1–2. Original cube stationary class, symmetry and contacts.
* Note [J2](J2-Critical.md), §§5–6. Stationary coverage.
* Note [Q4](Q4-SimplexEntropy.md), §§2–3. Log supports and interior matrix bounds.

* Note [MP1](MP1-MountainPass.md), §2 first paragraph. Existence for the compact cube with zero volume coefficient.

All inequalities are analytic. The constants for sufficiently small cap size and closeness of $`\tau`$ to one are existential. There is no assertion of a global sign, uniqueness or a stationary counterexample.

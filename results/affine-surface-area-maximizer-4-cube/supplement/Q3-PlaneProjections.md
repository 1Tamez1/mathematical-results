# Note Q3. Plane projections of normalized affine area in reciprocal coordinates

## 1. Statements

Use the original cube $`[-1,1]^d,\ d=m+1\ge4`$, and the class of all bodies of first-order stationarity in it from Note [J1](J1-Stationary.md) (1). In particular all global maximizers are allowed. For such a body $`M`$, take a point $`X\in\partial M`$, its normal $`Y=\nabla p_M(X)`$ normalized by $`X\cdot Y=1`$, and
$$
        \xi_i=\operatorname{sgn}(X_i)\sqrt{X_iY_i},\qquad \xi\in\mathbb S^m .
$$
Here $`p_M`$ is the gauge. Let $`\pi_M`$ be the law of $`\xi`$ for $`X`$ sampled by generalized affine area divided by $`\Omega(M)`$. Thus we use both the boundary point and its normal. The coordinates $`\xi_i^2`$ are the logarithmic weights of Note [Lat-L1](Lat-L1-LogBlocks.md) §1. The projections below act on $`\xi`$.

Consider either of these signed measures $`\Delta\pi`$, with size $`D`$ as indicated.

* $`\pi_N-\pi_M`$ for distinct stationary bodies, $`D=d_H(M,N)`$. Their areas need not agree.
* The derivative at $`M`$ in any nonzero gauge velocity $`v`$ in its full fixed-wall energy kernel, $`D=\|v\|_{\mathcal E}`$ in Note [J2](J2-Critical.md). Use the fixed-plane comparison chart to take this derivative. No curve of stationary bodies is assumed.

Write $`E=\{\pm e_i:1\le i\le d\}`$, and $`P_V`$ for orthogonal projection onto a linear subspace $`V`$.

**Q1.** Each $`\pi_M`$ has a positive real analytic density away from $`E`$. In the coordinates
$$
             \xi=\sqrt{1-t}\,n+\sqrt t\,\zeta,\qquad
             n\in E,\quad \zeta\in\mathbb S^{m-1}\subset n^\perp ,
$$
the density against $`dt\,d\zeta`$, with ordinary spherical $`d\zeta`$, tends to a common constant $`c_m>0`$. Yet every $`\Delta\pi`$ is singular in the sense of smoothness at **each** pole. Its density with respect to the same coordinates has a nonzero leading term as an angular function in (3) below, even for an unequal-area pair. These measures are absolutely continuous, and $`\|\Delta\pi\|_{\rm TV}\le C D`$.

**Q2.** In each of the following cases $`(P_V)_\#\Delta\pi`$ is nonzero. Its restriction to every nonempty open subset of the open unit ball of $`V`$ is nonzero when $`\dim V\ge2`$.

1. All hyperplanes, and all subspaces of codimension two if $`d`$ is even. In particular **every plane in dimension four** works.
2. In odd $`d`$, all codimension two subspaces outside at most a fixed finite number per increment. Every coordinate subspace of codimension two works.
3. For each increment, almost every line, with the possible exceptions in the zero set of a nonzero homogeneous polynomial of uniformly bounded degree.

**Q3.** Take $`k=d-1`$, or $`k=d-2`$ for even $`d`$. There are finitely many unit vectors $`a_j`$ in $`\mathbb R^k`$ and positive integers $`q_j`$, common to all increments and isometries $`\iota:\mathbb R^k\to\mathbb R^d`$, such that
$$
     cD\le \max_j\left|\int(\xi\cdot\iota a_j)^{2q_j}\,d\Delta\pi\right|
                  \le C D.                                                \tag{1}
$$
The directions may be chosen from any prescribed dense set. This holds also for $`k=d-2`$ in odd dimension when the ranges are restricted to coordinate subspaces, or to some neighborhood of these in the Grassmannian.

Neither a second body, a nonzero kernel nor an exceptional projection is asserted to exist. The constants and finite list are existential. This gives a test for uniqueness using normalized projected measures.

## 2. Local coordinates, normalization and compactness

Use Note [J1](J1-Stationary.md) J1–2. The bodies are invariant under signed permutations, strictly convex and $`C^1`$, analytic with positive curvature off $`E`$. On a coordinate plane $`X_i=0`$ away from $`E`$, $`Y_i/X_i`$ extends positively and analytically by evenness of the gauge and positivity of its transverse second derivative. At $`X_i\ne0`$, $`X_iY_i>0`$ by strict convexity and reflection in that plane. Thus the signed roots are analytic across all free mirrors. On free tangent vectors
$$
  4|d\xi|^2=\sum_i\left(\frac{Y_i}{X_i}dX_i^2+2\,dX_i\,dY_i+
                                      \frac{X_i}{Y_i}dY_i^2\right)
           \ \ge\ 4\,dX\cdot dY .
$$
The last form is positive definite. The map is bijective, since on the relative interior of any coordinate orthant the prescribed positive weights $`\xi_i^2`$ on the nonzero coordinates give a unique maximizer of the weighted sum of log absolute coordinates in that section. Its supporting covector has those weights as coordinate products by differentiation and normal normalization. Conversely a point giving the weights maximizes that sum by the supporting inequality. This includes the axes by the contact description. Hence the density is positive and analytic on the free sphere.

At $`n\in E`$ write the inward graph as $`X=(1-u_M(x))n+x`$ for $`x\perp n`$. Put $`a=m^2/2,\ \beta=1/(m+2)`$, and let $`C_M,L_M`$ be as in Note [J1](J1-Stationary.md) J2. Change variables to
$$
         z=C_M^{1/a}x,\qquad U_M(z)=u_M(C_M^{-1/a}z),\qquad z=r\theta .
$$
Then $`U_M=r^a+O_*(r^{a+1})`$, with the same bound times $`d_H(M,N)`$ for differences of remainders. A star allows all fixed angular and $`r\partial_r`$ derivatives. The density of normalized area in these coordinates is
$$
     K_m(\det D^2 U_M)^\beta\, dz,\qquad
          K_m=C_M^{-2\beta}/\Omega(M).
$$
Indeed $`m(1-2\beta)/a=2\beta`$, and $`K_m`$ is independent of $`M`$ by Note [J1](J1-Stationary.md). The coordinate products determining $`\xi`$ are unchanged by this transverse scaling together with the inverse scaling of the conormal.

We record the exact input needed from Note [X5](X5-Sectors.md) §2, allowing for the change of scale. For every increment at every pole,
$$
 \begin{split}
 \Delta U(r\theta)&=r^\lambda\!\sum_{l\in\{j,j-m\}}Y_l(\theta)
                                      +O_*(r^{\lambda+\epsilon}),\\
 \lambda&=a/2+\sqrt{a^2/4+(a-1)j(j-2)},\qquad j\ge3 .                  \tag{2}
 \end{split}
$$
Here $`\epsilon>0`$, $`j`$ is an integer bounded in terms of $`d`$, and the $`Y_l`$ are invariant spherical harmonics of their indicated degrees under signed permutations in $`n^\perp`$. Negative degrees are absent and some harmonic is nonzero.

To check this, the expansions of Note [X5](X5-Sectors.md) (5) with Lipschitz coefficients and remainders pass to $`U`$ by dilation. In a kernel direction $`DC_M=0`$ and $`D\Omega=0`$ by Note [X5](X5-Sectors.md) §2, so the derivative rescales by the fixed dilation. For an unequal-area pair the two new graphs solve the same free affine maximal equation by linear change of coordinates, with a common leading coefficient one. They cannot agree on a punctured patch. That would give agreement of the two bodies after their respective transverse dilations on an open boundary patch, hence of the corresponding gauges on an open set. These are analytic off the same finite rays, so they agree everywhere by continuation and continuity. The transverse intercepts force the dilations to coincide, giving $`M=N`$.

Thus the infinite-order exclusion of Note [K1](K1-Coefficients.md) §4 applies exactly as in Note [X5](X5-Sectors.md) §2. It uses the averaged free Hessian pairing between the two normalized graphs or the exact linearized pairing, the $`O_*(r)`$ convergence of scaled Hessians to the common model, and nonvanishing on every tail. The midpoint error estimate in the distinct case is local to this pairing. The leading term is therefore a pure indicial mode with (2). For uniform boundedness of $`j`$, use the compactness in Note [X5](X5-Sectors.md) §2 of the normalized increments. Separated limits stay separated after the respective dilations by the argument above. In coalescing pairs $`|C_M-C_N|=O(D^2)`$ by Note [J1](J1-Stationary.md) (3), so dilation passes the nonzero limiting kernel increment to its fixed rescaling. Unit kernel increments have the same compactness. Unbounded $`j`$ would give a limit with all coefficients zero.

## 3. Response of the normalized law

Take $`n=e_d`$ by symmetry. Write $`e_l=l(l+m-2)`$. The density in Q1 is $`c_m+O_*(t^{1/a})`$ with $`c_m=L_M/(a\Omega(M))`$, independent of $`M`$. Its increment is
$$
 \begin{split}
 \frac{d\Delta\pi}{dt\,d\zeta}
  &=c_m(t/a)^{(\lambda-a)/a}
        \sum_{l\in\{j,j-m\}} k_lY_l(\zeta)
                          +O_*(t^{(\lambda-a)/a+\epsilon'}),\\
 a k_l&=\beta\left[\frac{\lambda(\lambda-1)}{a-1}
                           +(m-1)\lambda-e_l\right]
                     -\frac{\lambda^2}{a}+\frac{e_l}{2}.                 \tag{3}
 \end{split}
$$
As usual $`\epsilon'>0`$, possibly smaller. The star now uses $`t\partial_t`$.

Indeed in these coordinates
$$
  t=\frac{z\cdot DU}{1-U+z\cdot DU},\qquad
  \zeta_i=\operatorname{sgn}(z_i)\sqrt{\frac{z_i\partial_i U}{z\cdot DU}}.
$$
At the model $`U=r^a`$, $`t=a r^a/(1+(a-1)r^a)`$, $`\zeta=\theta`$. The area element at the model is
$`K_m a^{m\beta}(a-1)^\beta r^{a-1}dr\,d\theta`$, giving the asserted leading constant by Note [X5](X5-Sectors.md) §1. For a general graph, the map $`(\log r,\theta)\mapsto(\log t,\zeta)`$ is a perturbation of $`(a\log r+\log a,\theta)`$ by $`O_*(r)`$. In particular all inverse substitutions on a sufficiently small tail have the same differentiated control. This holds through $`z_i=0`$ because the scaled gradient component divided by $`\theta_i`$ is regular by oddness, with one additional derivative sufficient for the quotient, and it is close to the positive model value $`a`$.

For a variation with first term $`r^\lambda Y_l`$, the relative variation of the area integrand at fixed $`z`$ has leading term
$$
   \frac{\beta}{a}\left[\frac{\lambda(\lambda-1)}{a-1}
                             +(m-1)\lambda-e_l\right]r^{\lambda-a}Y_l
$$
by differentiating the determinant. The variations of $`t,\zeta`$ at fixed $`z`$ are to leading order
$$
          \lambda r^\lambda Y_l,\qquad
                       \frac{1}{2a}r^{\lambda-a}\nabla_\theta Y_l .
$$
The transport contribution to the density is minus the divergence of its current density times this velocity, in $`dt\,d\zeta`$. This follows by testing the pushforward on smooth functions supported off the pole. Substituting $`r=(t/a)^{1/a}(1+O_*(t^{1/a}))`$, the relative contributions from the two components at order $`r^{\lambda-a}`$ are $`-\lambda^2/a^2`$ and $`e_l/(2a)`$. This proves (3). All omitted terms have a positive power saving by (2), the $`O_*(r)`$ control and smooth inversion on scaled annuli. For a finite difference apply the calculation on the straight segment of $`U`$'s with $`K_m`$ fixed. These intermediate local graphs have the same leading terms and uniform scaled convexity on a tail, so integration gives (3) without assuming stationarity along the segment.

For total variation and compactness one needs just the lower-order bounds. On the tails the original stationary differences in $`dt\,d\zeta`$ are $`O(D t^{1/a})`$ by the scaled graph estimates above applied to the inverse map and density. For kernel derivatives use the bounds in Note [X5](X5-Sectors.md) §2. To justify differentiation as measures, along the fixed-plane charts of Note [J2](J2-Critical.md) §3 the gauge has the common scalar leading coefficient for each given chart member by symmetry, and the scaled remainder and its parameter derivative are $`O(r^{1/2})`$ through four cylinder derivatives by the stated Sobolev order. This passes to the graph by the implicit equation. The inverse map and density thus have bounded parameter derivatives on a tail in these coordinates, allowing also the varying normalization there. On compact free patches the same assertion follows from ordinary smooth inversion and the positive extension across mirrors. Hence the derivative is in total variation and depends only on the velocity. For stationary differences on compact free patches the charts and the bi-Lipschitz moments of Note [J3](J3-Saddles.md) give the stated Lipschitz bound. These arguments also show that along the subsequences in §2 the normalized signed measures converge in total variation to the corresponding limiting increment, with its normalization. Indeed one has convergence on every compact free patch by the chart derivative or the separated limit, and uniformly negligible tails in $`dt\,d\zeta`$.

## 4. Nonvanishing of the factors

Using $`\lambda(\lambda-a)=(a-1)j(j-2)`$, rewrite the coefficient as
$$
 a k_l=-2\beta\lambda+
          (1/a-1/2)j(j-2)+
 \begin{cases}
           a\beta j & l=j,\\
          -a\beta(j-2) & l=j-m.
 \end{cases}                                                            \tag{4}
$$
The second case is negative. If the first vanishes, put
$$
        c=(m+2)(1-2/a)/4,\qquad u=\lambda/j=a/2-c(j-2).
$$
The indicial equation gives $`u^2-2cu-a+1=0`$, so $`u>\sqrt{a-1}>m/2`$. This is impossible for $`m=3`$ since $`u\le a/2-c<\sqrt{a-1}`$. For $`m\ge4`$, $`c>m/4`$ forces $`j<m`$. With $`P=(m+2)^2(m-2)`$, clearing denominators gives
$$
             m^8-2(j-1)Pm^4+j(j-2)P^2-8m^6+16m^4=0 .
$$
For odd $`m`$ this would give $`m^4\mid j(j-2)`$, impossible. For $`m=2h`$ with $`h`$ odd, it gives $`h^4\mid j(j-2)<4h^2`$, impossible since $`h\ge3`$. If $`4\mid m`$, the power of 2 dividing $`P`$ is exactly 8, and no odd prime divisor of $`m`$ divides $`P`$. Thus $`m^4\le64j(j-2)<64m^2`$, leaving only $`m=4,\ j=3`$, where $`u=23/8`$ fails its quadratic equation.

In the tangential coordinate $`y=\sqrt{t}\,\zeta`$, the signed measure has Lebesgue density
$$
              |y|^\gamma\left[\sum_l b_l Y_l(y/|y|)
                                        +O_*(|y|^\eta)\right],
     \qquad \gamma=2\lambda/a-m,\quad
      b_l=2c_m a^{-(\lambda-a)/a} k_l,\quad \eta>0 .                     \tag{5}
$$
All indicated factors are nonzero. Moreover
$$
                        -m<\gamma<j-m\le l .
$$
Indeed $`2\lambda/a<j`$ by $`a^2/4>a-1`$ and $`j>2`$. The leading term cannot be a homogeneous polynomial, since its harmonic degrees exceed its homogeneity. Smoothness is impossible by Taylor expansion, proving Q1.

## 5. Projection near a pole

Fix $`n\notin V`$ in $`E`$. Then $`q=P_V n`$ lies in the open unit ball and $`L=P_V|_{n^\perp}`$ is onto $`V`$. For the coefficients in (5) at $`n`$, define on its tangent sphere
$$
  H_n(\theta)=\sum_l b_l\,(-i)^l 2^{m+\gamma}\pi^{m/2}
                \frac{\Gamma((m+\gamma+l)/2)}{\Gamma((l-\gamma)/2)}
                          Y_l(\theta).                                  \tag{6}
$$
Only even $`l`$ occur by symmetry. This is a real nonzero function. We claim the projected density fails to be smooth near $`q`$ if $`H_n`$ does not vanish identically on the unit sphere of $`L^*V=P_{n^\perp}V`$.

Localize the projected measure by a smooth cutoff equal to one near $`q`$, supported in the interior ball away from all other **distinct** images of poles. In the source take a smooth cutoff near $`n`$ equal to one in a smaller neighborhood. In local coordinates at $`n`$ the projection is $`q+Ly+(\sqrt{1-|y|^2}-1)q`$. Add $`(\sqrt{1-|y|^2}-1)e`$ to $`y`$ with $`Le=q`$, giving exactly the affine map $`q+Ly_{\rm new}`$. This change is tangent to the identity, so (5) holds in the new variables, with $`\eta`$ decreased if needed.

For the Fourier transform with phase $`-ix\cdot\omega`$, the contribution of this neighborhood at $`R\omega`$, $`\omega\in V\setminus\{0\}`$, is therefore
$$
 e^{-iR q\cdot\omega}(R|L^*\omega|)^{-m-\gamma}
      \left[H_n\left(\frac{L^*\omega}{|L^*\omega|}\right)+o(1)\right]
                      \qquad(R\to\infty).                               \tag{7}
$$
Here is a derivation of the homogeneous transform, also in Lemoine (1.3.3). Write $`P_l(y)=|y|^lY_l(\widehat y)`$, and integrate $`P_l(y)e^{-s|y|^2}`$ against $`s^{(l-\gamma)/2-1}ds/\Gamma((l-\gamma)/2)`$ for $`s>0`$. The representation is valid on Schwartz tests by $`-m<\gamma<l`$. The Gaussian transform times the harmonic factor is
$$
     (\pi/s)^{m/2}(-i)^l(2s)^{-l}P_l(\omega)e^{-|\omega|^2/(4s)}
$$
by differentiation, since all traces vanish. Integrating on frequency tests supported away from zero gives the factor in (6) and homogeneity $`-m-\gamma`$. Removing the part at large radii by a smooth cutoff changes this transform by $`O(R^{-N})`$ for arbitrarily large $`N`$, by integrability of derivatives of order $`N>m+\gamma`$ on the removed part. The error in (5) on a dyadic shell of radius $`r`$ contributes $`O_N(r^{m+\gamma+\eta}(1+Rr)^{-N})`$ by scaling and integration by parts. Summation gives the small error in (7).

If several poles project to $`q`$, their contributions are equal with correspondingly chosen cutoffs. Indeed the reflection normal to the difference of two such poles is a signed permutation fixing $`V`$ pointwise, and $`\Delta\pi`$ is invariant under it. The rest contributes a rapidly decaying transform since sphere projection is a submersion over the interior and the remaining localized density is smooth with compact support. Thus a nonzero leading term in (7) cannot cancel. Taking the target cutoff arbitrarily small proves the claim.

The projection is absolutely continuous, since the rank drops only on the intersection of the sphere with $`V`$, a null set. Off the finitely many projected poles it has analytic density in the interior ball. In fact integration over
$`x+\sqrt{1-|x|^2}\,\mathbb S(V^\perp)`$ uses an analytic Jacobian factor there and integrates analytic functions on a compact fiber uniformly separated locally from $`E`$. Local uniform analytic bounds follow by a finite cover. When $`\dim V\ge2`$ the punctured interior is connected. Thus a nonzero projection cannot vanish on any open patch there or on any nonempty open subset of the interior ball.

## 6. Which subspaces work

For a hyperplane take any $`n\in E\setminus V`$. The map $`L^*`$ has full range $`n^\perp`$, so (6) suffices. For lines spanned by a variable $`v`$, fix $`n`$ and use the nonzero homogeneous polynomial
$$
     |P_{n^\perp}v|^j H_n\left(P_{n^\perp}v/|P_{n^\perp}v|\right)
$$
when both degrees have the parity of $`j`$. If the only nonzero degree is $`j-m`$, one may always use its own degree instead, multiplying by $`|P_{n^\perp}v|^2`$ to cover the parallel direction. This gives the polynomial exception in Q2 with a uniform degree bound by (2).

Now suppose $`\dim V=d-2`$. For $`n\notin V`$ the range $`L^*V`$ is a hyperplane in $`n^\perp`$ perpendicular to the line $`V^\perp\cap n^\perp`$. There are only boundedly many such lines that can fail the test for that $`n`$. Indeed homogenize (6) as just done. A polynomial vanishing on a hyperplane is divisible by its linear form. The number of distinct factors is at most the degree. Two poles have linearly independent projections onto $`V^\perp`$ since $`E`$ spans, so the two corresponding lines $`V^\perp\cap n^\perp`$ span $`V^\perp`$. This proves the claimed finite bound on possible exceptional subspaces for each increment. For a coordinate subspace the restriction is to a coordinate mirror in $`n^\perp`$. It is nonzero even for the mixed degrees by the biharmonic argument in Note [K1](K1-Coefficients.md) §5, which applies to any nonzero invariant combination of these two degrees.

For even $`d`$, $`m`$ is odd so only one degree can occur. We show that a nonzero spherical harmonic invariant under signed permutations in $`m\ge3`$ variables cannot vanish on **any** linear hyperplane. This also covers degree zero trivially. If it vanished on the hyperplane with unit normal $`a`$, the homogeneous harmonic polynomial would be odd under the reflection $`s_a`$. Indeed its even part has both zero value and zero normal derivative on this hyperplane and hence is zero by the Laplace equation successively on the normal Taylor coefficients. For any signed permutation mirror normal $`b`$ of unit norm, the composition $`s_a s_b`$ then acts by $`-1`$ on the polynomial. Parallel normals are impossible. This plane rotation must have finite even order $`q`$, since for infinite order the even powers are dense in the rotation circle, and odd order cannot act by $`-1`$.

Consequently for a nonzero inner product the number $`4(a\cdot b)^2`$ is $`2+\zeta+\zeta^{-1}`$ with $`\zeta`$ a primitive $`q`$-th root of unity and even $`q\ge4`$. Its mean over Galois conjugates in a common cyclotomic field is at least $`3/2`$. In fact it is $`2+2\mu(q)/\varphi(q)`$ by summing the primitive roots by inclusion and exclusion, where $`\mu,\varphi`$ are the Möbius and Euler functions. For $`q=4,6`$ the means are 2 and 3, and otherwise $`\varphi(q)\ge4`$. Using $`b=e_i`$ and summing, the mean of the sum is 4, so at most two coordinates of $`a`$ are nonzero. One is impossible by symmetry. With exactly two, at $`i,j`$, choose a third index $`k`$ and take $`b=(e_i+e_k)/\sqrt2,(e_j+e_k)/\sqrt2`$. Now the sum is 2 and its mean would be at least 3. This contradiction proves the assertion and finishes Q2.

## 7. A common finite list

The normalized signed measures from §3 form a relatively compact family in total variation, and each subsequential limit is a nonzero increment up to normalization. Use its compact closure together with the compact family of frames under consideration, initially just coordinate ranges in the odd codimension two case. Each resulting projected measure is nonzero by Q2, even and of total mass zero. Some even moment in a direction from the dense list must be nonzero. Otherwise by continuity in the direction and polarization it annihilates every polynomial, hence every continuous function on the closed ball by uniform approximation. Each fixed moment is continuous in the measure and frame. A finite cover now gives the lower bound in (1), and the upper bound follows from total variation. In the coordinate case the strict bound persists with half its constant in some neighborhood of the allowed ranges by compactness. This proves Q3.

## 8. Inputs and limits

* Note [J1](J1-Stationary.md), J1–2 and (3)–(4) for all original stationary bodies.
* Note [J2](J2-Critical.md), J1 and §3 for the full energy kernel and strong comparison chart.
* Note [J3](J3-Saddles.md), §§2–3 for the common chart, symmetry and moment bounds at the original wall.
* Note [X5](X5-Sectors.md), §§1–3 for the graph expansion including derivatives, compactness of normalized increments and the fixed-height calculation for comparison.
* Note [K1](K1-Coefficients.md), §§4–5 for the local frequency and mirror arguments under the hypotheses checked in §2 here.
* Note [Lat-L1](Lat-L1-LogBlocks.md), §1 coordinate interpretation with singleton blocks, also verified directly in §2 here.

The weights $`X_iY_i`$ also occur in [Hu and Ivaki, Proposition 8.2](https://arxiv.org/pdf/2606.04774v3#page=43). We use no Poincaré conclusion from that paper. Their global smoothness and the weights of their Poincaré inequalities would require separate checks. For the standard Fourier identity see [Lemoine, p.126, (1.3.3)](https://www.numdam.org/item/ASNSP_1972_3_26_1_117_0.pdf#page=11).

At a pole the normalized leading density alone is identical for the entire family. The projection argument needs the higher discrepancy and the nonvanishing calculation. It concerns a fixed original cube and does not assert a similar result for projections of ordinary surface area or of the physical point $`X`$ alone.

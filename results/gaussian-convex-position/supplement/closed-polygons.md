# Closed Gaussian polygons beyond logarithmic order

## Result and scope

Take n independent points of density $f(z)=e^{-|z|^2}/\pi$ on the plane, n at least three. Condition on all being vertices, an event of probability $P_n$. Write $T=2\pi$, $s=\theta/T$, $u=(\cos\theta,\sin\theta)$, $t=u_\theta'$ and use normalized integration $ds$. Under the fixed-neighborhood estimate in [the localization argument](localization.md) the proposed equivalent is

$$
P_n\sim {1\over\sqrt2\,T^2}
 \prod_{k=2}^\infty{(k^2-1)^2\over k^4-3k^2+6}
 \left({2e\pi^2\over n^2}\right)^n.                                      \tag{1}
$$

The multiplier is about 0.0223333. There is no log n correction to the logarithm after removing the displayed nth power.

Let $h_n$ be hull support and $z_n$ the winning point, using right limits. Under conditioning,

$$
\sqrt n(h_n-1,z_n-u)\ \Rightarrow\ (H,Hu+H't)
$$

with uniform convergence topology for support and Skorokhod convergence to a continuous limit for the winner (equivalently one can interpolate negligible jumps). Primes denote radians. H is centered Gaussian with independent coordinates in the real orthonormal basis $1,\sqrt2\cos k\theta,\sqrt2\sin k\theta$. Variances are

$$
1/4\quad(k=0),\qquad 3/[2(k^4-3k^2+6)]\quad(k\ge1).                      \tag{2}
$$

Thus $\sqrt n(|z_n|-1)$ has limit H, as does the scaled radial excess of the boundary on rays. The scaled Hausdorff distance of the **sample** from the unit circumference converges to $\|H\|_\infty$. The mean support (perimeter divided by T) has limiting scaled variance 1/4. Multiply lengths by $\sqrt2$ for standard normals. Probability is unchanged under arbitrary nonsingular affine transformations, and the process result applies in whitened coordinates.

## 1. Localization and control of the tails

* Escape to infinity. In a disk of radius 2R the variation of each coordinate around a convex polygon is at most 8R. For k vertices bounded density M gives at most
$4\pi R^2 M^k k! T^{k-1}(16R)^{2k-2}/[(k-1)!(2k-2)!]$.
This absorbs into $(CR^2M)^k/(k!)^2$ including small k. Deletion works across shells even for a single extreme point. For the central disk the compact theorem with strict slack gives one prefactor independent of k by Stirling. Label allocation then gives a cubed multinomial, bounded in sum by the cube of the multinomial expansion. For Gaussian tails the sum of exterior cube roots is $O(R^{2/3}e^{-R^2/3})$ by successive ratios, unchanged in order by bounded exponential tilts. Take n large before removing slack and increasing R. This argument gives no uniform rate on its own. More generally the same proof only needs summability of the dyadic cube roots, e.g. a tail $r^{-2}(\log r)^{-p}$ with $p>3$. Integrability alone does not imply that summability (try p=2).
* The compact input uses ordered edge simplex volumes $\Delta^k L^{2k}/(k!(2k)!)$ with the last edge determined. Smearing bins adds O(mesh) closure error for bounded length, correctable by adding $(|e|-e\cdot t)/\pi$ to the speed for displacement error e. Long bins with length above square root mesh occupy O(square root mesh) angle, negligible by Hölder. The lower construction needs a fixed omitted cone before refining the other bins. These facts are consistent with the compact upper and lower bounds even when density jumps at the truncation boundary.
* The smooth potential below forces near extremizers to have support near 1 in measure via its squared remainder. An outward excess forces excess on a fixed angular interval by projecting the extreme point. This bounds radii, hence gives equicontinuity and uniform convergence, also of tangential coordinates to zero. The potential then tends uniformly to zero, forcing uniform limiting weighted angle measure by integration on complementary intervals. Consequently the first variation under $fe^{ag}$ for bounded continuous g is the circular mean of g for the log probability base (Taylor remainder uniform by the finite supremum, use $a^2$-near maximizers). Two-sided Chernoff and finitely many tests give the stated exponential weak concentration.
* Weak convergence alone allows appending one arbitrarily distant point. Convex position rules this out. Dense coverage forces containment of the radius $1-\eta$ disk by support. Rotate a persistent outlier to the positive axis, taking a convergent subsequence of rotations. The hull contains the convex hull of the centered disk of radius 1/2 and $(1+\eta,0)$, hence a fixed open ball about $(1,0)$ in its interior. Weak convergence forces a vertex there, impossible. An interior rogue point is excluded by disk containment. Conversely even an inscribed regular polygon has zero radial error but positive sample Hausdorff error, so angular gaps must be checked separately at fluctuation scale.
* In particular with exponentially high conditional probability $\sup|z_n-u|\le\delta$ for any fixed $\delta>0$ (use support and radius bounds). Edge normals are then close to their starting vertices, so counts on any fixed finite partition approach the uniform proportions with exponentially small fixed-tolerance failures, by continuous upper and lower approximations to arc indicators. All edges become uniformly short. This is the only localization input used below.

## 2. Exact reference measure

Draw n iid uniform s with independent marks x of density $g(x)=4xe^{-2x}$ on the positive half-line. Sort by s. Form the jumps $Tx t/n$ of z, starting at $u(0)+a/\sqrt n$, and impose $S=n^{-1/2}\sum x t=0$. Use density at zero, denoted by $\delta_0(S)$, without dividing by the density. Write

$$
Y=\sqrt n(z-u),\quad H_n=Y\cdot u,\quad V_n=Y\cdot t,\quad
 dC_n=(dN-n\,ds)/\sqrt n,\quad
 dL_n=(\sum x_i\delta_{s_i}-n\,ds)/\sqrt n .
$$

N counts jumps. On closure $H_n'=V_n$ almost everywhere, H continuous, and $dY=Tt\,dL_n$. With left limits at jumps,

$$
{P_n\over (2e\pi^2/n^2)^n}
 ={1\over T^2}\int_{\mathbb R^2} E[\delta_0(S)W]\,da,\qquad
 \log W=\sum_i(1-|z_{i-}|^2)+2\sum_i x_i-2n
 =-{1\over n}\sum_i|Y_{i-}|^2-2\int H_n\,dC_n .                         \tag{3}
$$

Indeed use the seam winner and ordered edges of a strictly convex counterclockwise polygon. Conversely ordered jumps closing to zero give that polygon by projection along each normal. Insert a two-dimensional delta on the sum of edges to integrate the final edge with unit Cartesian Jacobian. Each polar area element becomes $T^3 e^{2x}g(x)\,dx\,ds/(4n^2)$. The label factorial cancels the sorted iid density factorial. Closure costs $n/T^2$, initial area $da/n$. Finally $\int h_n ds=\sum x_i/n$ by integrating $d(z\cdot t)$, giving (3). The identity works with any bounded polygon observable inserted. All density slices here can equivalently be taken by eliminating one Cartesian edge, with exceptional degeneracies null.

The characteristic function of $xt$ is $(1+|\xi|^2/4)^{-3/2}$ by polar integration (differentiate the Laplace transform of the angular average, or integrate the Gaussian mixture below). Thus S has density $n/[\pi(3n/2-1)]$ at zero by Fourier inversion. Its limit is $2/(3\pi)$.

## 3. Reference bridge limit

Before closure the cumulative C,L converge jointly to integrated Gaussian noises. In the constant coordinate C vanishes and L has variance 1/2. In each nonconstant real orthonormal coordinate the covariance matrix in order C,L is
$\left(\begin{smallmatrix}1&1\\1&3/2\end{smallmatrix}\right)$,
independently across coordinates. This follows by the multivariate CLT and tightness from the uniform empirical bridge and independent partial sums of sorted centered marks at the empirical time change (Donsker's theorem). Closure sets both frequency-one L coordinates to zero. This last assertion needs a local argument.

Keep the first $\lfloor(1-\epsilon)n\rfloor$ **labels**. Their conditional law has density ratio the remaining sum density at minus their sum divided by the full zero density, both scaled by $\sqrt n$. The characteristic function above gives uniform local convergence to the Gaussian densities by dominated Fourier inversion (for fixed positive fraction use the integrable majorant from a fixed sufficiently large n by monotonicity of $(1+b/n)^n$). The retained processes centered by their own count therefore have the Gaussian limit weighted by this continuous bounded ratio, since S is a continuous functional by parts. The omitted centered processes are uniformly negligible as $\epsilon\downarrow0$ by the reverse bounded ratio and unconditioned tightness on their own scale. Gaussian regression gives the claimed bridge.

For fixed a this gives $Y\to a+T\int_0^s t\,dL$ in distribution with continuous limit. The last integral of (3) equals $-T\int C_n V_n ds$ by parts with $C_n$ denoting cumulative noise. The first term converges by uniform path convergence in a Skorokhod coupling and uniform convergence of the empirical cdf. The limiting exponent is

$$
F=-\int(H^2+V^2)ds-2\int H\,dC,\qquad V=H'.
$$

Here H denotes the support fluctuation before reweighting as well as the coordinate after changing law. The pairing is by parts, requiring no independence. We next prove that the local limit captures the full mass.

## 4. Uniform integrability by leaving one angular block unweighted

Here are details because a bridge costs a density, and bounding an unconditioned exponential moment without that density would lose powers of n.

Use a marked Poisson process with intensity $n\,ds\,g(x)dx$, restricting to $N(1)=n$ and dividing by its probability $\asymp n^{-1/2}$ at the end. Write $\mu_n$ for $da$ times the **fixed-count** reference measure with the closure density inserted. Divide the circle into m equal blocks, m a large fixed integer at least 4. On G require
$\sup |z-u|\le\delta$, all jumps of length at most d, and counts in each half-block at least $n/(4m)$. Here d and $\delta$ are small fixed positive numbers. Under the target law the complement has exponentially small probability by §1. Under the reference bridge for bounded a, G has probability tending to one by §3. We prove that for some $p>1,b>0$,

$$
\int_G W^p \exp(b\sup|Y|^2)\,d\mu_n=O(1).                              \tag{4}
$$

### Local intensity

Set $h=z\cdot u,\ v=z\cdot t,\ D=\sqrt{1+h^2}$,
$q=\sqrt2 h/D,\ B=(2\sqrt2/3)\arctan(v/D)$,
$\lambda=\partial_v B=2\sqrt2 D/[3(1+|z|^2)]$.
Between jumps $dB/d\theta=-2q/3$. For $r=Tx/n$ let

$$
R=\exp\{1-|z|^2+2x-(3n/T)[B(h,v+r)-B(h,v)]\}
$$

when $r\le d$ and $|z-u|\le\delta$, and set R to one otherwise. Use pre-jump z. For each exponent $\alpha\in[1,2]$ use the likelihood

$$
M_{\alpha,J}=\exp\{\sum_{s_i\in J}\alpha\log R_i
       -n\int_J E_g(R^\alpha-1)\,ds\}
$$

on an interval J starting with a specified state. It changes the predictable intensity to $nR^\alpha g\,dx\,ds$. This follows by multiplying successive waiting-time survival factors and mark densities including terminal survival. Bounded total intensity for each n ensures nonexplosion.

On G, summing the exact potential increments around the polygon gives
$\log M_{1,\mathrm{all}}-\log W=n\int(3-2q-E_gR)\,ds$.
Uniformly in the tube,

$$
E_gR=e^{1-|z|^2}(2/(3\lambda))^2+O(n^{-1})\le 2/D^2+O(n^{-1}).
$$

Indeed $\log R=1-|z|^2+(2-3\lambda)x+O(x^2/n)$ below cutoff. Its absolute value is at most $C(\delta+d)(1+x)$ there, since $3\lambda=2$ on the circle. Choose d and $\delta$ small enough to leave an exponential margin even after squaring R and multiplying by a small exponential in x. The mean-value bound on exponentials integrates the Taylor error, and the omitted tail is exponentially small. The inequality follows from $e^{1-y}\le4/(1+y)^2$. Thus $3-2q-2/D^2=(1-q)^2$ gives

$$
\log W\le\log M_{1,\mathrm{all}}-c\int H_n^2 ds+C                         \tag{5}
$$

since q has strictly positive derivative near 1.

Two more uniform estimates, with constants independent of m, follow from the same expansion. For $1\le\alpha\le2$,

$$
E_g[R^\alpha-1-\alpha(R-1)]
 \le C(\alpha-1)(|z-u|^2+n^{-2}),\qquad
 |E_g[xR^\alpha]-1|\le C(|z-u|+1/n).
$$

For the first use Taylor in $\log R=l$ on $e^{\alpha l}-1-\alpha(e^l-1)$, bounded by $C(\alpha-1)l^2(1+|l|)e^{2|l|}$, and $|l|\le C(|z-u|(1+x)+x^2/n)$ below cutoff. Both estimates hold outside the tube by definition.

### Paying for closure

Let $U=\sup|Y|$, $D_0=\int H_n^2ds$. For each omitted block j let J be its contiguous complement starting just after j, with cyclic order. The sum of the m log likelihoods at exponent one on these complements is $(m-1)\log M_{1,\mathrm{all}}$. Hence (5), the arithmetic-geometric mean inequality and the preceding estimates give on G, with $\alpha=pm/(m-1)\le2$,

$$
W^p e^{b U^2}\le {C\over m}\sum_j M_{\alpha,J}
 \exp\{-cD_0+[b+C(\alpha-1)]U^2\}.                                      \tag{6}
$$

In each summand move the starting integration variable a to the new seam. On closure this is just a translation depending on the marks and angles, of Jacobian one. The likelihood now acts forward on J without using the omitted block. The latter remains a free Poisson block before imposing count and closure.

Under this changed law define Z to be the sum of the three sup norms of the compensated, scaled jump increments on J and on the two successive free half-blocks. More explicitly each process is the cumulative $T\sum xt/\sqrt n$ minus its predictable integral on that interval, reset to zero at its start. Uniformly in initial a,

$$
\Pr(Z>r)\le C\exp[-c\min(r^2,r\sqrt n)].
$$

For each signed component the exponential compensator after centering is bounded by $C\beta^2$ for $0\le\beta\le c\sqrt n$ using $e^y-1-y\le y^2e^{|y|}/2$ and the uniform exponential mark margin. The exponential supermartingale maximal bound and optimization in $\beta$ give the claim.

The **same bound**, with prefactor $C_m$, holds for the mass at fixed a with count and closure imposed, divided by the Poisson count probability, restricting to the two free counts above threshold. To see this, for an excursion on J or either free half, reserve a different free half for the density. The excursion on a free half uses only its own centered increments. Conditional on all other processes the reserved count must equal a specific integer, with mass at most $C_m/\sqrt n$ by Stirling. Given count $k\ge n/(4m)$, its contribution to S has uniformly bounded density $C_m$. Indeed for one uniform angle on that half the vector $xt$ has bounded integrable planar density (polar Jacobian cancels x), so its characteristic function is square integrable, strictly below one in modulus off zero, and vanishes at infinity. Near zero positive definite covariance gives a Gaussian bound. The kth power has integral $O_m(1/k)$ by splitting at a small ball. Scaling to S multiplies the density bound by n. These bounds are uniform at the required residual displacement. Apply this argument separately to each excursion and also to total mass. Only the prefactor depends on m, **not** the exponential rate. This density argument can be read directly as convolution at the specified value, using the continuous convolution density for the reserved half. No conditioning on a positive-width window is required.

### Controlling the initial position

Under each changed law Y equals its initial a plus compensated increments plus an absolutely continuous drift of norm at most $C(|Y|+n^{-1/2})$ by the second intensity estimate. Consequently

$$
U^2\le C(|a|^2+Z^2+1),\qquad
 |a|^2\le C(D_0+Z^2+1).                                                  \tag{7}
$$

For clarity, the first is Gronwall. For the second, if no uniform bound existed, take a sequence with $|a|\to\infty$ and $(D_0+Z^2+1)/|a|^2\to0$. Divide Y by $|a|$. The drift primitives are uniformly Lipschitz and the compensated terms vanish uniformly. A subsequence converges uniformly to a continuous path starting at norm one, with normal coordinate identically zero by the integral assumption. But $dH_n/ds=T V_n$ in integral form even across jumps. Hence the limiting tangential coordinate vanishes too, a contradiction. This compactness proof is uniform in the seam, m and cutoffs within the chosen small range.

On G also $Z\le C(1+\delta\sqrt n)$ by subtracting the drift from each interval increment. Thus on G the preceding density tail bound gives bounded integrals of $\exp(\eta Z^2)$ for some fixed small $\eta>0$ independent of m, at each a. By (7), for a sufficiently small fixed $\epsilon>0$,
$-cD_0+\epsilon U^2\le -c'|a|^2+\eta Z^2+C$ for some $c'>0$ (use only a small fraction of the negative term). Choose m large, then p close enough to one and b small so the coefficient in (6) is at most $\epsilon$. Integrate in a. This proves (4).

On bounded a, (4) gives uniform integrability on G. For the unbounded region Hölder with the exponential factor gives a uniformly vanishing tail since $U\ge|a|$ and the reference density at zero is bounded. Thus (3) restricted to G tends to

$$
{2\over3\pi T^2}\int E_{\rm bridge} e^F\,da.                            \tag{8}
$$

The same argument applies to bounded continuous path tests. Removing G costs a relative exponentially small error by §1. In particular for some positive constants and all large n the conditional probability of $U>r$ is at most $C e^{-c r^2}+C e^{-cn}$ by (4) and Hölder (split the exponential between U and a). This bound does not assert Gaussian tails of arbitrary strength outside the localization region.

## 5. Evaluating the integral

In distributional radians $H''+H=L$ with L the density of the marked noise relative to ds. This follows by differentiating $V=Y\cdot t$ and using closure for periodicity. Write h,l,c for one real orthonormal Fourier coefficient of H,L,C (C here denotes the noise, not its primitive). Thus $l=(1-k^2)h$. The first harmonic of H is free. Translating a adds $a\cdot u$ to H and affects no other harmonic, so $da=2\,dh_{1,c}\,dh_{1,s}$ after a random translation. This change is made inside the nonnegative integral. The exponent is the sum of $-(1+k^2)h^2-2hc$. Parseval applies to the energy and the pairing follows by parts using $L^2$ convergence of the derivative of the truncated H against the continuous primitive of C.

* Zero mode. Since the sample count is fixed, $c=0$ and $l=h$ has variance **1/2**, not the uncentered second moment 3/2. Integration gives $1/\sqrt2$ and posterior variance 1/4.
* First pair. Here $l=0$ and c has conditional variance 1/3. Integrating out c leaves $\exp(-4h^2/3)$ per coordinate. Including the Jacobian the pair contributes $3\pi/2$.
* Higher modes. Given l, c has mean $2l/3$ and variance 1/3. The negative joint exponent including the prior is

$$
{l^2\over3}+{3\over2}(c-2l/3)^2+(1+k^2)h^2+2hc
 ={3\over2}(c-2l/3+2h/3)^2+{k^4-3k^2+6\over3}h^2 .
$$

The ratio of Gaussian integrals for a pair is $(k^2-1)^2/(k^4-3k^2+6)$. The precision coefficient is at least $(k^4+1)/6$ since the difference is $((k^2-3)^2+2)/6$. To justify the infinite product, on high frequencies the absolute exponent per coordinate is bounded by $C(l^2+c^2)/k^2$. The exponential of the sum of those bounds is integrable starting sufficiently far out by independence and the Gaussian square mgf with log bounded by $C'/k^2$. The finite remaining modes are integrable by the completed squares. This also identifies the tilted independent coordinates by inserting finite-coordinate tests.

Substitution in (8) yields (1) and (2). The tilted path is continuously differentiable in support because the bridge construction has continuous Y and $H'=V$. Tightness transferred from §3 by (4) includes the cumulative count process. In particular its modulus on shrinking intervals vanishes in probability. On an empty angle gap of normalized length g its change between interior endpoints approaches $\sqrt n g$ in absolute value. Tight sup norm first gives maximum gap $O_P(n^{-1/2})$, then the modulus gives $o_P(n^{-1/2})$, including the seam by splitting there.

## 6. Which radius and which distance?

The norm expansion is uniform since U is tight. The angular locations of the winners are within $O_P(n^{-1/2})$ of their normals. The largest jump of Y tends to zero by convergence to a continuous path, so the largest edge is $o_P(n^{-1/2})$. With high probability the hull contains a fixed disk. Along any ray the boundary therefore lies within one such edge of a vertex whose polar angle is within $o_P(n^{-1/2})$ of the ray. The support fluctuation at that vertex's winning normal differs negligibly from that at the ray by asymptotic equicontinuity. This proves the radial graph assertion. Every vertex wins somewhere, and distance to the circle is absolute radial error. In the reverse direction compare a circle point first to the boundary on its ray and then to a vertex. The two Hausdorff bounds match. For a uniformly chosen label, empirical uniformity of winning angles and path convergence give the marginal H at an independent uniform angle, hence a normal with variance $1/4+\sum_{k\ge1}3/(k^4-3k^2+6)$. A fixed normal gives the same marginal by stationarity.

Two independent consistency tests help distinguish the different notions of radius. The squared sample norm sum is exactly Gamma(n, rate 1) even after conditioning by scale invariance and polar independence in dimension 2n. Thus the root mean square radius has scaled limit $N(0,1/4)$ as predicted for the constant harmonic. Also the sample mean is independent of the centered configuration, hence unchanged by conditioning. In the limit its first Cartesian component on the scaled level is $\sqrt2 h_{1,c}+c_{1,c}/\sqrt2$ by integrating $Hu+H't$ and the count noise against u. The completed square gives $c_{1,c}=-2h_{1,c}/3+$ independent noise of variance 1/3. This yields variance $1/2$ as required.

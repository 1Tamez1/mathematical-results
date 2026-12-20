# Convex position under a density and concentration for the Gaussian sample

## 1. The directional question

For a point configuration $`z_1,\ldots,z_n\in\mathbb R^2`$, call $`i`$ **exposed on** $`I`$ if it strictly maximizes $`z_j\cdot u_\theta`$ at some $`\theta\in I`$, where

$$
u_\theta=(\cos\theta,\sin\theta),\qquad
 t_\theta=(-\sin\theta,\cos\theta).
$$

Throughout, $`I`$ is a closed interval of length $`0<\ell\le\pi`$, or one full turn. A direction may be chosen separately for each sample point. Let $`P_n(f,I)`$ be the integral of the indicator that **all** points are exposed against the density $`\prod_i f(z_i)`$. We allow nonnormalized finite densities. For a probability density and a full turn this is Sylvester's convex-position probability.

There are two classes of densities.

1. $`f`$ is continuous on a compact convex body $`K`$ of nonempty interior, positive in its interior and zero off $`K`$. Continuity across its boundary is unnecessary.
2. $`f`$ is positive and continuous on the plane, with $`f(z)=O(|z|^{-2-\epsilon})`$ at infinity for some $`\epsilon>0`$.

A smooth reference curve has a free starting point and

$$
\gamma'(\theta)=\rho(\theta)t_\theta,\qquad \rho>0.
$$

Use smooth speeds up to the endpoints. On a full turn take a periodic speed and require $`\gamma`$ to close. In the compact case take the image inside the interior of $`K`$. Define

$$
J_f(\gamma)=\int_I f(\gamma(\theta))^{1/3}\rho(\theta)^{2/3}\,d\theta,\qquad
 W_I(f)=\sup_{\gamma} J_f(\gamma).                                      \tag{1}
$$

This is weighted affine length. In any increasing regular parameter $`z`$ the differential is $`f(\gamma)^{1/3}|\det(\gamma',\gamma'')|^{1/3}dz`$. Thus a simultaneous invertible linear change of coordinates, of the density by pushforward and of the normal directions by inverse transpose, preserves the value, reversing orientation if necessary.

**Theorem 1 (free arc and closed curve).** For either density class, $`0<W_I(f)<\infty`$, and

$$
\lim_{n\to\infty} n^2 P_n(f,I)^{1/n}
   =\Lambda_I(f)=\frac{e^2}{4}\, W_I(f)^3.                                \tag{2}
$$

The same result holds if any fixed number of exceptions is allowed.

**Theorem 2 (Gaussian convex position).** For any nonsingular planar Gaussian and a full turn, $`\Lambda=2e\pi^2`$. For the standard normal, given convex position, the empirical measure tends to uniform measure on the circle of radius $`\sqrt2`$. The point set itself converges to that circle in Hausdorff distance. The conditional probability of leaving any fixed neighborhood in either assertion is exponentially small in $`n`$.

The compact uniform full-turn formula is Bárány's theorem. A weighted chain functional is also present in recent work on the longest chain with anchored endpoints in a triangle. Our proof uses successive edge vectors. It treats the closed curve and the free arc together, including the cost of the closing condition. The explicit radial maximization is a separate step. Section 8 details the comparisons.

## 2. Integrating a linearly ordered list of edges

The integral of any fixed degeneracy of collinearity, equal points, or an edge normal at a prescribed direction is zero. For an arc, start with the maximizing point at its left end and follow successive maximizers. If the event in Section 1 holds, all $`n`$ points occur in that order. The $`n-1`$ successive differences are

$$
z_{i+1}-z_i=r_i t_{\theta_i},\quad r_i>0,\quad
 \inf I<\theta_1<\cdots<\theta_{n-1}<\sup I.
$$

Indeed each projected difference changes sign from negative to positive. A pair can switch at most once in the interior of an arc of length at most $`\pi`$. Conversely, with ordered angles as above, projection at an intermediate angle first increases, then decreases, along the list. Every point is therefore a strict winner.

On a full turn, start with the unique maximizing point at the seam. The same description includes a last vector $`z_1-z_n=r_n t_{\theta_n}`$ with $`\theta_n`$ later than the previous angles. Conversely, strictly cyclically ordered angles and zero sum give a convex polygon. Project the whole cycle along any edge's normal, starting just after that edge. The increments are first nonpositive, then nonnegative and sum to zero. This proves the supporting-line assertion. Away from the null degeneracies the remaining vertices are strictly on the inner side, so each vertex is exposed. These descriptions apply for $`n\ge3`$, sufficient here.

The first point and the first $`n-1`$ edge vectors give triangular linear coordinates of Jacobian one. Passing to lengths and angles gives weight $`\prod_{i<n} r_i\,dr_i\,d\theta_i`$. Exactly $`n!`$ label orders contribute equally. In the closed case the final vector is **determined**, with no integration factor for it.

If all points lie in a disk of radius $`R`$, the total edge length is at most $`C R`$ for an absolute $`C`$, including the closing edge when present. Split the angle interval where a coordinate of the tangent changes sign. In each piece both coordinates are monotone, so their total variations bound the sum of lengths. The same bound holds for reference curves in the disk.

Divide $`I`$ into $`m`$ equal angular bins of width $`\Delta`$. If a bin contains $`k`$ integrated edges, restricting their total length to at most $`L`$ gives the volume factor

$$
\frac{\Delta^k}{k!}\;\frac{L^{2k}}{(2k)!}.                               \tag{3}
$$

The first factor orders the angles. For the second, split each length into two nonnegative coordinates and use the volume of a $`2k`$-simplex. A lower cutoff $`(1-\eta)L`$ multiplies the second factor by $`1-(1-\eta)^{2k}`$ when $`k\ge1`$.

Here is the arithmetic that will be used twice. For fixed $`m`$ and fixed weights $`b_j\ge0`$, sum, or maximize, over $`k_j\ge0`$ totaling $`n-1`$. The quantity

$$
n!\prod_j\frac{b_j^{3k_j}}{k_j!(2k_j)!}
$$

has limit (after the transformation $`a_n\mapsto n^2a_n^{1/n}`$) equal to $`e^2(\sum b_j)^3/4`$. Indeed $`(2k)!/(k!)^2`$ lies between $`4^k/(2k+1)`$ and $`4^k`$. The remaining product is the cube of a multinomial term times $`n!/[4^{n-1}((n-1)!)^3]`$. Polynomial factors have no effect. Equivalently, choose the $`k_j`$ in proportions $`b_j/\sum b_j`$ and use Stirling's formula. This also proves the statement with fixed rounding of the counts. The all-zero case is immediate.

## 3. Shape approximation on a compact set

**Upper bound.** Enclose $`K`$ in a fixed disk. Fix $`m`$, set $`\varepsilon=m^{-3}`$, and group admissible polygons by a square of side $`\varepsilon`$ for the first vertex and by bins of width $`\varepsilon`$ for the total length in each angular bin. Include the closing edge in these totals. There are finitely many groups independently of $`n`$. Also specify the $`m`$ counts of integrated edges, at polynomial cost. For a nonempty class take length ceilings $`L_j`$, and let $`p_j`$ be the supremum of $`f`$ over starting points of integrated edges in bin $`j`$ in the class, zero if there are none. Use $`\|f\|_\infty`$ for the last vertex and $`|K|`$ for the initial position volume. Dropping every other restriction and using (3) gives the upper estimate with

$$
b_j=(p_j L_j^2\Delta)^{1/3}.
$$

It suffices to show, uniformly over classes and $`n`$, that $`\sum b_j\le W_I(f)+o_m(1)`$. The polynomial estimates in Section 2 are uniform in the weights.

Take a representative polygon and replace its actual lengths $`l_j`$ in the bins by constant speeds $`l_j/\Delta`$. The displaced vector at the end of one bin changes by at most $`2\Delta l_j`$. As the total length is bounded, all bin endpoints stay within $`O(\Delta)`$ of the original endpoints. Across the class the same estimate is $`O(\Delta+m\varepsilon)`$, using the initial square and the length bins. For a full turn the smeared curve can have closing error $`e`$ of norm $`O(\Delta)`$. Add to its speed

$$
\frac{|e|-e\cdot t_\theta}{\pi}.
$$

This nonnegative function adds displacement $`-e`$, by integration over a whole turn. Inside any bin the smeared curve is at distance $`O(\Delta)`$ from the straight segment of the representative bin, comparing proportional progress along the segment. This bound holds even for long bins. All these segments lie in $`K`$.

To keep the curve strictly interior, take its convex combination, with weight $`\sqrt\Delta`$, with a fixed small circle in the interior, restricted to $`I`$ for an arc. The distance of that circle from the boundary is positive. Convexity absorbs the $`O(\Delta)`$ excursion, and the new speed is at least $`(1-\sqrt\Delta)l_j/\Delta`$ in bin $`j`$. This piecewise smooth competitor is sufficient in (1). Smooth the speed by a positive approximate identity and integrate from the initial point. On a full turn, periodic convolution preserves zero first Fourier coefficients and hence closure. On an arc extend the positive speed at the ends. For fixed $`m`$ the resulting paths converge uniformly and the speeds in $`L^1`$, which suffices by $`|x^{2/3}-y^{2/3}|\le |x-y|^{2/3}`$. They stay interior for sufficiently fine smoothing.

In bins $`l_j\le\sqrt\Delta`$, the class's starting vertices and the new trajectory throughout the bin are within $`O(\sqrt\Delta+m\varepsilon)`$ of one another. Uniform continuity of $`f^{1/3}`$ applies. In the other bins the total angular measure is $`O(\sqrt\Delta)`$. For any set of bins $`D`$,

$$
\sum_{j\in D} l_j^{2/3}\Delta^{1/3}
 \le \Big(\sum_{j\in D}l_j\Big)^{2/3} (|D|\Delta)^{1/3}.                   \tag{4}
$$

Thus the long bins contribute $`o_m(1)`$. Replacing actual lengths by ceilings costs at most $`\|f\|_\infty^{1/3}(m\varepsilon)^{2/3}\ell^{1/3}`$. Summing the small-bin comparisons now proves the required upper estimate. In particular no smoothness or bounded curvature was imposed on the sampled polygons.

**Lower bound.** Fix any smooth positive-speed reference in the interior. For a full turn omit a terminal angular interval of length $`0<d<\pi`$. Its net displacement is a positive combination with direction strictly inside that cone, since the speed is positive throughout. A sufficiently small vector perturbation preserves this property. For an open arc omit nothing.

Divide the remaining angle interval into $`m`$ equal bins and set $`l_j=\int_j\rho`$. Restrict the starting point to a small ball about the reference start. Keep the integrated lengths in each bin between $`(1-\eta)l_j`$ and $`l_j`$. The cumulative displacement error at the bin endpoints is bounded by $`(2\Delta+\eta)\sum l_j`$, with $`\Delta`$ now the remaining mesh. Within-bin excursions are at most $`2\max l_j`$ in the comparison. By taking $`m`$ large and then the start radius and $`\eta>0`$ small, all points are interior. On a full turn the closing vector has its direction in the omitted interval, so all these ordered polygons qualify.

Use density infima $`p_j>0`$ over the resulting neighborhoods of the respective reference segments, and a positive lower bound for the final vertex. Choose $`k_j`$ totaling $`n-1`$ in proportions $`(p_j l_j^2\Delta)^{1/3}`$. With all geometric choices fixed, every count grows, so the lower cutoffs in (3) have no exponential cost. Section 2 gives the lower bound. Refine the partition and shrink the neighborhoods. The sum of the weights tends to the corresponding integral in (1). Let $`d`$ tend to zero in the full-turn case, and finally take the supremum. This proves the compact version.

## 4. Unbounded densities and exceptions

The event is hereditary under deletion. For a set inside a disk of radius $`2R`$ on which $`f\le M`$, the integral for $`k`$ points all there and all exposed among themselves satisfies

$$
P_k(\text{set})\le\frac{(C R^2 M)^k}{(k!)^2}.                              \tag{5}
$$

For $`k\ge3`$, use the disk area, the length bound and (3) with one bin and $`k-1`$ edges, retaining the factor $`k!`$. The central binomial estimate absorbs the polynomial factors into $`C^k`$. Increasing the absolute $`C`$ handles $`k=1,2`$, and $`P_0=1`$.

Partition into a disk of radius $`R`$ and shells from $`R_j=2^j R`$ to $`2R_j`$, $`j\ge0`$. Write $`a_j=(C R_j^2\sup_{\text{shell }j} f)^{1/3}`$. Then $`\sum a_j=O(R^{-\epsilon/3})`$. For the disk, by the compact result and Stirling, the bound in (5) with numerator $`a_*^{3k}`$ holds up to **one** constant factor $`C_*`$ independent of $`k`$, for every $`a_*>W_I(f|_{\mathrm{disk}})/4^{1/3}`$. By heredity and the allocation of labels to the pieces,

$$
(n!)^2 P_n(f,I)
 \le C_*\!\!\sum_{\sum k_i=n}\binom{n}{(k_i)}^3\prod_i a_i^{3k_i}
 \le C_*\left(a_*+\sum_{j\ge0}a_j\right)^{3n}.
$$

The last step bounds the sum of cubes by the cube of the sum, first for finite partitions of the indices and then by monotone passage. One fixed radius already gives finiteness of the global supremum, by the compact lower bounds. Increasing disks exhaust the smooth competitors. Taking $`n\to\infty`$, then the disk slack to zero and $`R\to\infty`$, proves (2). Positivity follows by a small circular arc.

Allowing $`k`$ exceptions, with $`k`$ fixed, changes the two bounds to $`P_n`$ and $`\binom nk (\int f)^k P_{n-k}`$. Their transformed limits agree. This proves Theorem 1.

## 5. A sharp radial inequality

First work in units in which the prospective optimal circle has radius one. Let a continuous nonnegative weight $`w`$ satisfy

$$
w(z)\le \frac{4}{(1+|z|^2)^2}.
$$

Write $`h=\gamma\cdot u_\theta,\ v=\gamma\cdot t_\theta`$, so that $`h'=v,\ v'=\rho-h`$. Define

$$
D=\sqrt{1+h^2},\quad q=\frac{\sqrt2\,h}{D},\quad
 \lambda=\frac{2\sqrt2 D}{3(1+h^2+v^2)},\quad
 B=\frac{2\sqrt2}{3}\arctan(v/D).
$$

**Lemma 3 (pointwise bound with remainder).** On every smooth arc with nonnegative speed,

$$
w(\gamma)^{1/3}\rho^{2/3}
   +\frac{(q-1)^2}{3}\ \le\ 1+B'.                                         \tag{6}
$$

No condition on which side of the curve contains the origin is needed.

*Proof.* Direct differentiation gives $`B'=\lambda\rho-2q/3`$. Take $`a=\lambda\rho`$ and $`b=2/(3D^2)`$. The weight bound gives $`w\rho^2\le 27a^2b/4`$. The identity

$$
(a+b)^3-27a^2b/4=(a-2b)^2(4a+b)/4
$$

proves $`w^{1/3}\rho^{2/3}\le a+b`$. Finally $`b+2q/3+(q-1)^2/3=1`$. This proves (6).

**Corollary 4 (full turn).** Suppose a radial density has $`f(R)>0`$ at some $`R>0`$, and

$$
\frac{f(Rr)}{f(R)}\le \frac4{(1+r^2)^2}\qquad(r\ge0).                    \tag{7}
$$

With a full turn and the circle of radius $`R`$ allowed, one has

$$
W(f)^3=(2\pi)^3 R^2 f(R).
$$

The only smooth extremizing image is that circle centered at the origin.

*Proof.* Scale to radius one and normalize the weight by $`f(R)`$. The potential is periodic. Integration bounds the normalized length by $`2\pi`$, attained by the unit circle. Equality implies $`q=1`$ everywhere, so $`h=1,v=h'=0`$. Rescale. This also handles a circle at the boundary of a compact radial support by approximation, interpreting the maximum as a supremum there.

One sufficient condition for (7) is log concavity of $`t\mapsto f(\sqrt t)`$ and an interior maximum of $`t f(\sqrt t)`$ at $`R^2`$. The slope $`-1/R^2`$ supports the concave log density there, by the one-sided derivatives. Thus $`f(Rr)/f(R)\le e^{1-r^2}\le4/(1+r^2)^2`$, the last inequality following from $`1+s\le e^s`$ at $`s=(r^2-1)/2`$. Another example is the normalized density proportional to $`(1+|z|^2)^{-2}`$, for which the majorant is exact.

For the standard normal take $`R=\sqrt2`$ and $`f(R)=1/(2\pi e)`$. The cube of the weighted length is $`8\pi^2/e`$, giving

$$
{\lim_{n\to\infty} n^2
   \Pr(\text{all vertices})^{1/n}=2e\pi^2.}
$$

Every nonsingular Gaussian is an invertible affine image of this one. Convex position is invariant under that transformation.

## 6. The conditional Gaussian sample

We give details because a maximizing curve alone need not control isolated extreme points. Use the scaled probability density $`f(z)=\pi^{-1}e^{-|z|^2}`$, so the maximizing radius is one. Let $`\sigma`$ be the uniform probability on that circle.

**Lemma 5 (stability).** If smooth closed reference curves $`\gamma_j`$ approach the maximum, they converge uniformly in normal angle to $`u_\theta`$, and their normalized weighted length measures converge weakly to uniform angular measure.

*Proof.* Equation (6) implies $`h_j\to1`$ in measure, since $`h\mapsto\sqrt2 h/\sqrt{1+h^2}`$ is strictly increasing with limiting values different from one. Each $`h_j`$ is the supporting value in direction $`u_\theta`$. Indeed along the curve the derivative of this linear functional has the sign of $`\sin(\theta-z)`$ at angle $`z`$. A point of norm at least $`1+\eta`$ would force $`h_j\ge1+\eta/2`$ on an interval of fixed positive length depending only on $`\eta`$. Therefore $`\sup|\gamma_j|\le1+o(1)`$. The $`h_j`$ are equi-Lipschitz because $`|h_j'|=|v_j|\le|\gamma_j|`$. Consequently $`h_j\to1`$ uniformly, and $`v_j^2=|\gamma_j|^2-h_j^2\to0`$ uniformly as well.

The potentials $`B_j`$ tend uniformly to zero. On any angular interval (6) bounds the normalized integrand's integral by its angular length plus $`o(1)`$, where the normalization divides $`f`$ by $`f(1)`$. The full integral tends to $`2\pi`$, so the complementary intervals give the matching lower bound. This proves weak convergence and the uniform location claim.

**Proposition 6 (conditional exponential concentration).** Under the conditioning in Theorem 2, for every weak neighborhood of $`\sigma`$ the conditional probability of an empirical measure outside that neighborhood is $`O(e^{-c n})`$ for some $`c>0`$. The same holds for any fixed positive Hausdorff distance from the circle.

*Proof.* Take a bounded continuous function $`g`$ and put $`f_t=f e^{tg}`$. Uniformly over reference curves,

$$
J_{f_t}(\gamma)=J_f(\gamma)
 +\frac{t}{3}\int_I g(\gamma)\,dJ_f + O(t^2),
$$

where $`dJ_f`$ is the integrand measure of (1). The uniform estimate follows from boundedness of $`g`$ and of $`W(f)`$. Choose curves within $`t^2`$ of the supremum for $`f_t`$. They approach the supremum for $`f`$, and by Lemma 5 their linear terms converge to $`W(f)\int g\,d\sigma/3`$. The exact circle supplies the opposite comparison. Thus $`\log\Lambda(f_t)`$ is differentiable at zero with derivative $`\int g\,d\sigma`$. By (2) the conditional scaled log moment generating function of $`\sum_i g(z_i)`$ converges at each fixed $`t`$ to $`\log\Lambda(f_t)-\log\Lambda(f)`$. The exponential Markov inequality at sufficiently small positive and negative $`t`$ proves the assertion for one test. Finitely many such tests suffice for a given weak neighborhood.

For the second assertion, it suffices to prove a deterministic sequential implication. Consider configurations in convex position with empirical measures tending weakly to $`\sigma`$. Every fixed small ball centered on the circle eventually contains a point. By a finite cover, the circle is eventually as close as desired to the sample. The hulls contain every disk of radius $`1-\eta`$ centered at zero, eventually, by their support values. Hence vertices cannot be deep inside.

If an outlying vertex of radius at least $`1+\eta`$ persists, rotate each configuration to put it on the positive first axis. Weak convergence to $`\sigma`$ persists, by compactness of the rotations and invariance of the limit. The hull then contains $`(1+\eta,0)`$, and a disk of radius, say, $`1/2`$. Their convex hull contains a fixed neighborhood of $`(1,0)`$ in its interior. That neighborhood must eventually contain a sampled point, contradicting convex position. This proves the sequential implication. Since weak convergence of probability measures in the plane is metrizable, a fixed Hausdorff violation excludes a whole weak neighborhood of $`\sigma`$. The exponential estimate follows. Rescale to obtain Theorem 2.

# The unrestricted likelihood fails every uniform higher-moment test

We use the notation of [the closed polygon calculation](closed-polygons.md). Here $\nu_n$ is planar translation measure times the iid sorted angle and mark law with the two-dimensional closure density inserted, and W is its weight in (3). Write $T=2\pi$. For every fixed $p>1$,

$$
\lim_{n\to\infty}{1\over n^2}\log\int W^p\,d\nu_n
   ={8(p-1)^2\over pT^2}.                                                \tag{O1}
$$

The same exponent holds under the normalized edge bridge after analytically integrating translation. This is compatible with the **localized** bound (4) of [the closed polygon calculation](closed-polygons.md). It explains why naive extrapolation of Monte Carlo standard errors is unsafe. The counterexample has two almost opposite macroscopic spikes and a shallow chain.

## A sharp perimeter inequality

For a finite set of vectors $z_j$ in one closed half-plane through zero,

$$
\operatorname{per}\operatorname{conv}\{z_j\}\le\sqrt{8\sum |z_j|^2}.         \tag{O2}
$$

Include the origin if desired, by monotonicity of perimeter. A segment has perimeter twice its length. Equality is possible for two opposite equal vectors. Rotate the half-plane to $y\ge0$. For a polygon the perimeter is the integral of support over ordinary radians (sum the contributions between consecutive edge normals). Let $w_j$ be the integral of u on the normal cell of vertex j. The cells partition the circle into intervals of width at most $\pi$ for a nondegenerate hull. The degenerate case follows by continuity, or directly for a segment. Project $w_j$ onto the upper half-plane, giving $w_j^+$. Then

$$
P=\sum z_j\cdot w_j\le\Big(\sum |z_j|^2\sum |w_j^+|^2\Big)^{1/2}.
$$

It suffices to show the last squared-cell sum is at most 8.

Split any cell containing the bottom direction $-\pi/2$ in its interior at that direction. Its original integral has nonpositive y component by its width and midpoint, and its two pieces have opposite signs of x component. Thus splitting can only increase the projected squared sum. At the positive horizontal direction let the crossing cell have upper angular extent a and lower extent d, where $0\le d\le\pi/2$. If this is already a division point take $a=d=0$. Define b and its lower extent analogously by reflection at the negative horizontal direction. The right crossing cell and all wholly lower right cells contribute at most

$$
(\sin a+\sin d)^2+(\cos d-\cos a)_+^2+(1-\sin d)^2.
$$

Indeed the other lower cells project horizontally and their nonnegative horizontal lengths sum to $1-\sin d$. If $a\le\pi/2$, the bound is at most $(1+\sin a)^2$. When $\cos d\le\cos a$ simply merge the two nonnegative horizontal components. Otherwise write $s=\sin a,t=\sin d$ and expand as
$3-2\cos a\cos d-2(1-s)t+t^2\le 1+3s^2\le(1+s)^2$,
using $t\le s$. For $a\ge\pi/2$ the expansion is bounded by $4+\cos^2 a$ via $-2\cos a\cos d\le\cos^2a+\cos^2d$. The left bound is identical with b.

Wholly upper cells have total extent $\pi-a-b$ and contribute at most $4\sin^2((\pi-a-b)/2)=2+2\cos(a+b)$, by superadditivity of $\sin^2(x/2)$ for nonnegative arguments summing to at most $\pi$ (expand the difference). When both a and b are at most $\pi/2$, set $s=\sin a,t=\sin b$. Adding and using $2\cos a\cos b\le2-s^2-t^2$ gives $8-2(1-s)(1-t)\le8$. When $a\ge\pi/2$ use $\cos(a+b)\le-\sin b$ and $\sin b\le\sin a$ to get at most $7+\cos^2a+\sin^2b\le8$. The other case is symmetric. This proves (O2).

For n points all vertices write $E=\sum |z_j|^2$. Some vertex has radius at most $\sqrt{E/n}$. Its supporting line places the entire polygon on one side at offset at most this amount. Clip any negative heights to zero in the corresponding rotated coordinates. This decreases E and moves each point by at most $\sqrt{E/n}$, so each support value changes by at most that amount. Consequently

$$
P\le(\sqrt8+T/\sqrt n)\sqrt E .                                          \tag{O3}
$$

Convex position is essential here. Three vertices of a centered equilateral triangle and a large sample at or near the origin would give limiting squared ratio 9.

## Proof of (O1)

In polygon variables $\log W=-n-E+2nP/T$. By the exact change of variables (3) the integral is

$$
T^2(n^2/(2e\pi^2))^n \pi^{-n}
 \int_{\text{all vertices}}
     \exp[-pE+2(p-1)nP/T-(p-1)n]\,dz_1\cdots dz_n .
$$

Keep a factor $e^{-E/n}$ for integration and maximize the rest in $\sqrt E$ by (O3). The retained Gaussian integral and all prefactors have logarithm $O(n\log n)$, giving the upper rate.

For the lower rate set $L=2(p-1)/(pT)>0$. Use endpoints $(\pm Ln,0)$ and $n-2$ equally spaced abscissae in $[-1,1]$ at heights $-1+x^2/(8Ln)$. For large n the successive chord slopes of the interior chain increase by at least $c_L n^{-2}$, and their absolute values are at most $1/(4Ln)$. The joining endpoint slopes have absolute values at least $1/(2Ln)$ with negative left and positive right signs. Perturb each point arbitrarily within radius $n^{-5}$. Interior slopes change by $O_L(n^{-4})$, the joining slopes by still less. Every vertex therefore persists, with the line joining endpoints above the chain. Uniformly $E=2L^2n^2+O_L(n)$ and $P=4Ln+O_L(1)$ by monotone horizontal progress and bounded total vertical variation. The volume cost has logarithm $O(n\log n)$. The exponent divided by $n^2$ tends to $-2pL^2+8(p-1)L/T$, attaining (O1).

Finally W at fixed closed edges has the form $w_* e^{-|a-a_*|^2}$ in the scaled translation. The integral of $W^p$ in a is $\pi w_*^p/p$, whereas the pth power of the translation integral is $\pi^p w_*^p$. Normalizing the closure density also changes only a bounded factor. Thus (O1) applies to the actual edge-only importance sampler. The formal standard deviation of its normalized sample mean can grow at rate $\exp(2n^2/T^2+o(n^2))$ for a subexponential-in-$n^2$ sample count. This conclusion concerns variance, not convergence in probability of a truncated estimator. In fact (4) in [the closed polygon calculation](closed-polygons.md) supplies exactly the uniform integrability needed near the maximizing circle, and the original fixed-neighborhood theorem supplies exponential suppression of the target tail.

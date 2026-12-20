# Note QT1. Sharp fixed-tolerance costs for hulls, sites and Wasserstein distance

## 1. Statement

Let $`d=m+1\ge3,\ \beta=1/(m+2),\ b=m\beta,\ P=1/b`$. Use ordinary spherical measure $`d\omega`$ and $`H(v)=\nabla_S^2v+vI`$. Take a fixed convex body $`K`$ and a certified pair $`M\subseteq K`$ as in either setting of [SC1, §1](SC1-Stationary.md) with its contact test satisfied. We write
$$
  \nu_L=\kappa_L^\beta\,dS,\quad \Omega(L)=|\nu_L|,\quad
  A=\Omega(M)>0,\quad\pi=\nu_M/A .
$$
Use generalized a.e. curvature and zero affine measure on thin compact convex sets. Choose coordinates with zero interior to $`M`$. Its spherical gauge $`p`$ is $`C^2`$ with $`H(p)>0`$. Denote by $`\lambda\ge0`$ the **gauge** pressure in (S1), supported on $`p=p_K`$. No symmetry or absolute continuity of this measure is required. All constants below may depend on the fixed pair.

Let $`B(z,R)`$ be the open angular ball on $`\mathbb S^m`$ and fix a small constant $`R_0>0`$. Define the minimum cap mass and cost, for $`0<t<1/2`$, by
$$
 \begin{split}
 \ell(R)&=\inf_z\lambda(B(z,R)),\\
 \mathcal D(t)&=
 \begin{cases}
  \displaystyle\inf_{0<R\le R_0}\{t\,\ell(R)+t^2 R^{m-4}\} & m=2,3,\\
  t^2/(1+\log(1/t)) & m=4,\\
  t^{m/2} & m>4 .
 \end{cases}
 \end{split}                                                                \tag{Q1}
$$
Then for all sufficiently small $`t>0`$,
$$
 \inf_{\substack{\varnothing\ne L\subseteq K\,\text{compact convex}\\d_H(L,M)\ge t}}
             [A-\Omega(L)]\ \asymp\ \mathcal D(t).                          \tag{Q2}
$$
The same holds for $`>t`$. This includes $`K=M`$. For $`m=2,3`$ the cost is comparable to $`t^2`$ precisely when some open cap has zero pressure. If $`\ell(R)\asymp R^\gamma`$ at zero, then $`\gamma\ge m`$ and for $`m=2,3`$
$$
                 \mathcal D(t)\asymp t^{\,2-(4-m)/(\gamma+4-m)} .
$$
In particular a density bounded above and below by positive constants gives $`t^{1+m/4}`$ in these two cases.

For the conditional probability statement take the model of [CT1, (C1)–(C2)](CT1-Continuous.md) with uniform limiting weight. Namely $`K_n\to K`$ in Hausdorff distance, all convex bodies in a fixed ball, $`n`$ labelled iid sites in $`K_n`$ in row $`n`$, densities proportional to positive continuous $`f_n`$ with $`\sup_{K_n}|f_n-1|\to0`$. Write $`\mathbb P_n`$ for conditioning on all sites being strict vertices. Let $`H_n,Z_n,\mu_n`$ be hull, site set and empirical probability. All distances on the ambient space are Euclidean. For a cost $`\mathcal R(t)`$ in the table and corresponding distance $`D_n`$, there are $`0<c<C`$ such that at every sufficiently small **fixed** $`t>0`$,
$$
 -C\mathcal R(t)\ \le\ \liminf_n n^{-1}\log\mathbb P_n\{D_n>t\}
 \ \le\ \limsup_n n^{-1}\log\mathbb P_n\{D_n\ge t\}\ \le\ -c\mathcal R(t).
                                                                            \tag{Q3}
$$

| Distance $`D_n`$ | Cost $`\mathcal R(t)`$ |
|---|---|
| $`d_H(H_n,M)`$ | $`\mathcal D(t)`$ |
| $`d_H(Z_n,\partial M)`$ | $`t^m`$ |
| $`W_j(\mu_n,\pi),\ 1\le j<\infty`$ | $`t^{\max\{2,mj/(m+j)\}}`$ |
| $`W_\infty(\mu_n,\pi)`$ | $`t^m`$ |

The order $`j`$ is fixed. We use the usual infimum of $`L^j`$ norms of distance over couplings, using essential supremum at infinity. We claim orders up to constants in (Q2)–(Q3). No simultaneous shrinking-tolerance limit, lattice law or universal uniqueness hypothesis is used.

## 2. Deterministic lower cost

Here are the precise deterministic inputs. $`M`$ uniquely maximizes affine area in $`K`$. For $`L\subseteq K`$ with $`\delta=A-\Omega(L)`$ small, the bodies have common inner and outer ball bounds. Put $`q=p_L,\ v=q-p,\ E=H(v)_{\rm ac}`$, with $`\perp`$ denoting the singular part. By SC1 (S3),
$$
 \int v\,d\lambda+\|v\|_{H^1}^2
       +\int\min(|E|^2,|E|)\,d\omega+\|H(q)^\perp\|_{\rm TV}\le C\delta.    \tag{Q4}
$$
In particular $`v\ge0`$ on $`\operatorname{supp}\lambda`$. By (S2) the deficit is bounded below by a positive constant times $`d_H(L,M)^2`$ when $`m<4`$, and $`\mathcal D(d_H(L,M))`$ for $`m\ge4`$ at small distances. Large distances cost a fixed amount by compactness, upper semicontinuity and uniqueness. Thus it remains to improve the bound in $`m=2,3`$.

Write $`\eta=\|v\|_\infty\asymp d_H(L,M)`$, using the inner and outer ball bounds and comparison by dilations. For small $`\delta`$ we may assume $`\eta`$ small. On great circles $`v''\ge-C`$ by convexity of the homogeneous gauge of $`L`$ and the smooth reference bound on $`p`$. Comparing values at distances $`\sqrt\eta`$ gives $`\operatorname{Lip}(v)\le C\sqrt\eta`$. The minimum cap mass is at most $`C R^m`$ by averaging in the center against spherical area. Therefore, choosing $`R=\eta^{1/4}`$,
$$
           c\eta^2\le\mathcal D(\eta)\le C\eta^{1+m/4}=o(\eta^{m/2})
                       \qquad(m<4).                                       \tag{Q5}
$$
We may take $`0<\delta\le\eta^{m/2}`$.

At a point $`z`$ attaining the absolute maximum, use normal coordinates on a ball of radius $`4R_0`$. The Euclidean distributional Hessian of $`v`$ there is the sum of an $`L^2`$ field of norm at most $`C\sqrt\delta`$ and a measure of variation at most $`C\delta`$. Indeed retain the $`E`$ of size at most one in (Q4), and put the chart terms involving $`v,\nabla v`$ into the $`L^2`$ field. On the inner ball convolve with an ordinary smooth probability kernel at radius $`c_0\sqrt\eta`$ for small fixed $`c_0`$, obtaining $`w`$. Then
$$
             \|w-v\|_\infty\le\eta/16,\qquad
             \|D^2w\|_2\le C(\sqrt\delta+\delta\eta^{-m/4})\le C'\sqrt\delta .
$$
For $`0<R\le R_0`$ an affine function $`a_R`$ satisfies
$$
                  \|w-a_R\|_{L^\infty(B_R)}
                       \le C R^{2-m/2}\sqrt\delta.
$$
Use the ordinary $`H^2`$ embedding into continuous functions on the unit ball for $`m<4`$, after subtracting the affine function fixing the mean and mean gradient, twice applying Poincaré and rescaling. Choose
$$
              R=\min\{R_0,\ c_1(\eta^2/\delta)^{1/(4-m)}\}
$$
with $`c_1`$ small to make the last bound at most $`\eta/16`$. Up to the sign at the center, $`a_R(0)\ge7\eta/8`$ and $`|a_R|\le9\eta/8`$ on the ball. Its slope is at most $`\eta/(4R)`$ by evaluating toward its maximum. It follows that $`v`$ has constant sign and absolute value at least $`\eta/2`$ on that angular ball. If negative, the ball has zero pressure. Otherwise $`\int v\,d\lambda\ge \eta\,\ell(R)/2`$. Thus in either case $`\eta\,\ell(R)\le C\delta`$, and $`\eta^2R^{m-4}\le C\delta`$ by the choice of $`R`$ and the original quadratic bound. This proves $`\mathcal D(\eta)\le C\delta`$. In every dimension $`\mathcal D`$ is increasing and comparable under any fixed rescaling of its argument near zero, directly from (Q1). This gives the lower bound in (Q2).

## 3. Matching inward competitors

Every smooth nonnegative $`v`$ of sufficiently small $`C^2`$ norm gives a gauge $`q=p+v`$ of a body $`L\subseteq M`$, since $`H(p)>0`$ and $`q>0`$. Taylor expansion of
$$
             \Omega(L)=\int q^{-m}(\det H(q)_{\rm ac})^\beta\,d\omega
$$
about $`p`$ and (S1) give
$$
                 0\le\delta\le\int v\,d\lambda+C\|v\|_{H^2}^2.              \tag{Q6}
$$
Choose height $`\eta=C_*t`$ for a fixed sufficiently large $`C_*`$ so that $`d_H(L,M)>t`$ whenever the constructed bump has that maximum.

For $`m=2,3`$ take an $`R`$ giving at most twice the infimum in (Q1) at $`\eta`$. Choose its center so that $`\eta\,\lambda(B(z,R))\le\eta\,\ell(R)+\mathcal D(\eta)`$. Since $`\eta^2R^{m-4}\le2\mathcal D(\eta)=o(\eta^{m/2})`$, one has $`R/\sqrt\eta\to\infty`$. Use a nonnegative smooth unit-height bump supported strictly in the unit ball, rescaled to height $`\eta`$ and radius $`R`$ in normal coordinates about $`z`$. Its $`C^2`$ norm tends to zero and the squared $`H^2`$ norm is at most $`C\eta^2 R^{m-4}`$, proving the upper bound. If some open cap has zero pressure, a fixed $`R`$ already gives the quadratic order. Conversely if $`\mathcal D(t_i)=O(t_i^2)`$ along any $`t_i\downarrow0`$, the radii of approximate minimizers stay bounded below and the cap masses can tend to zero. A converging subsequence of centers then gives a smaller open cap of zero pressure. The power case in §1 follows by balancing the two summands at $`R=t^{1/(\gamma+4-m)}`$, with larger radii costing through mass and smaller ones through the second term.

For $`m>4`$ use the same bump at radius $`R=C_0\sqrt\eta`$, with $`C_0`$ fixed large for the smallness of its $`C^2`$ norm. Choose a center with pressure mass at most $`C R^m`$ by averaging. This gives $`\delta\le C\eta^{m/2}`$.

For $`m=4`$ choose a center with $`\lambda(B(z,R))\le C R^4`$ at $`R=\eta^{1/3}`$. In normal coordinates let
$$
 v(y)=\eta\,\chi(y/R)\frac{\log(R^2/(|y|^2+\eta))}{\log(R^2/\eta)}
$$
with smooth cutoff between zero and one supported inside the half-unit ball and one near zero. This is nonnegative, has maximum $`\eta`$, and its second derivatives are bounded by $`C\eta/[(|y|^2+\eta)\log(R^2/\eta)]`$. On the cutoff annulus the numerator logarithm is bounded. The $`C^2`$ norm tends to zero and integration of the squared bound gives $`C\eta^2/\log(R^2/\eta)`$, also bounding the lower-order contributions by scaling and Poincaré. Here $`\log(R^2/\eta)=\frac13\log(1/\eta)`$, while $`\eta R^4=o(\eta^2/\log(1/\eta))`$. This finishes (Q2).

## 4. A transport estimate on the sphere

Write $`\mathsf H^2(\sigma,\xi)=\int(\sqrt{d\sigma}-\sqrt{d\xi})^2`$ with a common dominating measure. Suppose $`\sigma`$ is a probability on $`\mathbb S^m`$ with density between fixed positive bounds against $`d\omega`$, and $`\xi`$ is an absolutely continuous probability there. For small $`a>0`$ with $`\mathsf H^2(\sigma,\xi)\le a`$, we prove
$$
                 W_j(\xi,\sigma)\le C_j a^{\min\{1/2,1/m+1/j\}},
                     \qquad 1\le j\le\infty,                               \tag{Q7}
$$
using angular distance and $`1/\infty=0`$.

**Dimension $`m=2`$.** Let $`E`$ be a nonempty closed set, $`F=\{\operatorname{dist}(\cdot,E)\ge h\}`$ nonempty, and $`V`$ the separating layer. Put $`x=\min\{\omega(E),\omega(F)\}`$. Then
$$
                    \omega(V)\ge c(h^2+h\sqrt x)
$$
for small $`h`$. A midpoint in the distance range gives an open ball of radius $`h/2`$ in $`V`$. For the second term test the spherical $`W^{1,1}`$ Sobolev–Poincaré bound into $`L^2`$ on the distance truncated at $`h`$, whose gradient vanishes a.e. off $`V`$. The centered $`L^2`$ norm is at least $`h\sqrt x/2`$. This bound also follows by the chart proof in WallLaw (WL16), using the planar product of the two line-integrated absolute derivatives and $`L^1`$ Poincaré for cutoff errors.

For every set $`B`$ the square roots of its two masses differ by at most $`\sqrt a`$, by the triangle inequality in $`L^2(B)`$. Thus if $`E`$ has smaller area then $`\xi(E)-\sigma(E)\le C\sqrt{ax}+a`$. If $`F`$ has smaller area use $`B=E^c`$ and the upper bound $`C\sqrt{a(x+\omega(V))}+a`$ for $`\sigma(E^c)-\xi(E^c)`$. Absorb the extra term by half the lower density bound times $`\omega(V)`$, plus $`Ca`$. Choosing $`h=C_1\sqrt a`$ with $`C_1`$ sufficiently large gives $`\xi(E)\le\sigma(E^h)`$, using the open $`h`$-neighborhood, also automatic for empty $`F`$. This gives $`W_\infty\le h`$. Indeed partition both copies into small Borel cells of diameter below $`\epsilon`$, allow pairs whose closures have distance at most $`h`$, and apply the inequalities on closures of finite unions for weighted Hall. The finite mass allocation given by max-flow/min-cut couples the conditional cell laws with distance at most $`h+2\epsilon`$. Take a weak limit as $`\epsilon\downarrow0`$. Smaller orders follow.

**Dimensions $`m>2`$.** Set $`j_*=2m/(m-2)`$. We produce a coupling whose displacements have simultaneously $`L^{j_*}`$ norm at most $`C\sqrt a`$ and essential supremum at most $`C a^{1/m}`$. This yields (Q7) by monotonicity below $`j_*`$ and interpolation on that same coupling above $`j_*`$.

Let $`g,f`$ be the densities of $`\sigma,\xi`$, with $`0<c_0\le g\le C_0`$. We first modify $`f`$ to $`f_1`$ between fixed positive bounds with $`\|f_1-g\|_2\le C\sqrt a`$. Only mass $`O(a)`$ will move, by distance at most $`R=C_2 a^{1/m}`$ for a large fixed $`C_2`$. Truncate above at $`4C_0`$. The removed mass is $`O(a)`$ since $`(\sqrt f-\sqrt g)^2\ge f/4`$ there. Spread it uniformly from each source over its $`R`$-ball. The added density is bounded by $`Ca/R^m`$ and has integral $`O(a)`$, giving an $`O(\sqrt a)`$ $`L^2`$ norm. The truncated part differs from $`g`$ by $`O(\sqrt a)`$ in $`L^2`$ by boundedness of the square roots and pointwise decrease of their difference.

For the resulting density let $`E`$ be the set where it is below $`c_0/2`$, of area at most $`C a`$. Fill its deficiency up to $`c_0/2`$ by drawing for each recipient $`y\in E`$ uniformly from $`B(y,R)\setminus E`$ with respect to area. The area available is at least $`c R^m`$ for $`C_2`$ large. Total density taken anywhere is at most $`Ca/R^m\le c_0/4`$ with this choice increased if needed, so this is a valid transport with donor density remaining at least $`c_0/4`$. The constants bounding the deficient area can be chosen uniformly for $`C_2\ge1`$. These adjustments retain $`O(\sqrt a)`$ error in $`L^2`$ by bounded densities and $`O(a)`$ mass. The two steps together cost at most $`2R`$ in essential displacement and $`C R a^{1/j_*}=C'\sqrt a`$ in $`L^{j_*}`$.

For the bounded densities $`g,f_1`$, first assume smoothness. Solve
$$
      \Delta u=g-f_1,\qquad \int u\,d\omega=0,\qquad Y=\nabla u .
$$
Then $`\|Y\|_{j_*}\le C\sqrt a`$ by the $`H^1`$ Sobolev bound on $`Y`$ and the $`L^2`$ Hessian estimate on the sphere. The latter follows from $`\int(\Delta u)^2=\int|\nabla^2u|^2+(m-1)\int|\nabla u|^2`$ by integration by parts. Further, $`\|Y\|_\infty\le C a^{1/m}`$ by the derivative bound $`C r^{1-m}`$ for the spherical Green function at distance $`r`$, as given by radial integration in SC1 §6. Split at $`a^{1/m}`$, using the $`L^\infty`$ density bound inside for cost $`C a^{1/m}`$, and Cauchy–Schwarz outside for cost $`C\sqrt a(a^{1/m})^{1-m/2}`$.

Use the flow of $`Y/[(1-\theta)g+\theta f_1]`$ for $`0\le\theta\le1`$. Its continuity equation holds with exactly this interpolated density by the divergence identity. Differentiating the Jacobian along the flow gives the stated marginals. The uniform lower bound on the denominator and Minkowski's integral inequality along paths give both required displacement bounds, since the densities along the flow are bounded above as well. For measurable bounded $`g,f_1`$, apply common spherical rotation mollifications preserving the bounds and the $`L^2`$ estimate, then use weak compactness of couplings on the sphere. The constraints on essential displacement are closed and the finite moment is continuous. Gluing to the two earlier adjustments by their common marginals yields the stated simultaneous estimates. This proves (Q7).

## 5. From the joint rate to physical distances

By CT1 (C2) a finite rate at $`(L,\mu)`$ requires $`L\subseteq K`$, $`\Omega(L)>0`$, $`\mu\ll\nu_L`$, and is then
$$
            I=P\big[D(\mu\Vert\nu_L/\Omega(L))+\log(A/\Omega(L))\big].      \tag{Q8}
$$
Here $`D`$ denotes relative entropy. For small rate, $`\delta=A-\Omega(L)\le CI`$, and (Q4) applies. Put $`X_L(z)=z/q(z), X_M(z)=z/p(z)`$ and denote radial projections to $`\mathbb S^m`$ of $`\mu,\pi,\nu_L/\Omega(L)`$ respectively by $`\xi,\sigma,\xi_L`$. Each is absolutely continuous. Indeed in these coordinates the unnormalized affine density of $`L`$ is
$$
                       q^{-m}F(H(q)_{\rm ac}),\qquad F(C)=(\det C)^\beta ,
$$
by CT1 §4 or SC1 §2. In particular $`\sigma`$ has density bounded above and below by positive constants.

We have
$$
              \mathsf H^2(\xi,\sigma)\le C I.                               \tag{Q9}
$$
To see this, $`\mathsf H^2(\xi,\xi_L)\le D(\mu\Vert\nu_L/\Omega(L))`$ by Jensen on the affinity, using the radial bijection on $`\partial L`$. Also
$$
     \big(\sqrt{F(H(p)+E)}-\sqrt{F(H(p))}\big)^2
            \le C\min(|E|^2,|E|)
$$
for a.e. $`E`$ as in (Q4), by local smoothness, boundedness on compact matrix sets and growth of degree $`b<1`$. Comparing the square roots of the two affine densities uses the uniformly bounded $`q^{-m/2}`$ in front of this difference and the Lipschitz bound in $`p,q`$ for the other factor multiplying $`\sqrt{F(H(p))}`$. The change in normalization adds $`O(\delta)`$ to the $`L^2`$ norm. Hence $`\mathsf H^2(\xi_L,\sigma)\le C\delta`$ by (Q4), giving (Q9).

From (S2), for all $`m\ge2`$ and small $`I`$ one has $`\|v\|_\infty\le C I^{1/m}`$, since $`t^m`$ is at most a constant times the cost there. This includes $`m=4`$ with the logarithm. The angular coupling of (Q7), applied with $`a=CI`$, costs in physical space at most a constant times its angular norm plus $`C\|v\|_{L^j(\xi)}`$, by the Lipschitz property of $`X_M`$ and $`|X_M-X_L|\le C|v|`$. The last norm is already controlled for $`m=2`$ and for $`j=\infty`$. For $`m>2`$, the $`H^1`$ embedding at $`j_*`$ and (Q4) give $`\|v\|_{L^{j_*}(d\omega)}\le C\sqrt I`$. The region where the density of $`\xi`$ exceeds four times the upper bound for that of $`\sigma`$ has $`\xi`$-mass $`O(I)`$ by (Q9). On it the supremum bound costs at most $`C I^{1/m+1/j_*}=C\sqrt I`$ in $`L^{j_*}(\xi)`$. Thus $`\|v\|_{L^{j_*}(\xi)}\le C\sqrt I`$, and interpolate with the supremum as in §4. We conclude
$$
        W_j(\mu,\pi)\le C_j I^{\min\{1/2,1/m+1/j\}},\qquad
                   1\le j\le\infty .                                      \tag{Q10}
$$
Zero rate is immediate by uniqueness. For larger finite rates the bound follows from boundedness.

For finite $`j`$ use the weak continuity of $`W_j`$ on probabilities on a compact ball and the CT1 upper bound on the closed failure event. For $`j=\infty`$, we must also control sites carrying vanishing mass. We give the closure argument of WallLaw (WL19). For finite lists with all sites vertices, suppose $`(H_i,\mu_i)\to(L,\mu)`$ in the joint topology and pass to a subsequence of site sets $`Z_i\to Z`$ in Hausdorff distance. If the limiting rate is small, $`L`$ contains a common interior ball and $`Z\subseteq\partial L`$, by taking limits of supporting unit normals. In particular
$$
                 \sup_{x\in Z}\operatorname{dist}(x,\partial M)
                            \le C\|v\|_\infty\le C'I^{1/m}.
$$
We have
$$
 \limsup_i W_\infty(\mu_i,\pi)
 \le \max\big\{W_\infty(\mu,\pi),\ \sup_{x\in Z}\operatorname{dist}(x,\partial M)\big\}.
                                                                            \tag{Q11}
$$
Otherwise take a subsequence exceeding $`u`$ and choose $`w<u`$ above the right side. By weighted Hall there are nonempty subsets $`F_i\subseteq Z_i`$ with $`\mu_i(F_i)>\pi(F_i^u)`$, where the neighborhood is open in ambient distance. Indeed the target can be partitioned by its eligible sites within $`u`$, so the finite mass allocation would otherwise give a coupling. Pass to $`F_i\to F\subseteq Z`$. Weak convergence on closed shrinking neighborhoods gives
$$
          \mu(F)\ge\pi(F^{u'})\quad(w<u'<u),\qquad
          \mu(F)\le\pi\{\operatorname{dist}(\cdot,F)\le w\}
$$
by the limiting coupling for the second inequality. The distance function to $`F`$ takes a value below $`w`$ on $`\partial M`$, and if it takes a value above $`w`$, connectedness and full support of $`\pi`$ give positive mass between $`w`$ and $`u'`$. If it never exceeds $`w`$, all of $`\partial M`$ eventually lies in $`F_i^u`$. Both conclusions contradict the witness. This proves (Q11).

Apply the CT1 upper bound to the closure of the set of joint pairs of actual finite convex-position lists in the enclosing ball with $`W_\infty\ge t`$. By (Q10)–(Q11), every point of finite rate in this closure has $`I\ge c t^m`$ for small $`t`$, taking subsequences in the argument as needed. This proves the $`W_\infty`$ upper bound. The site upper bound follows since Hausdorff distance of the supports of two probabilities on a compact set is at most $`W_\infty`$. The hull upper bound follows directly from (Q2), (Q8) and the closed-set bound. This establishes all upper estimates of (Q3).

## 6. Matching probabilities

For the hull, take the inward competitor in §3 with distance strictly above $`t`$ and use the CT1 open-set lower bound for the hull, with cost $`P\log(A/\Omega(L))\le C\mathcal D(t)`$.

For a small change of density, take any nonconstant linear coordinate $`u`$ on $`\partial M`$ and center it to have zero $`\pi`$-mean. Then $`d\mu=(1+c_1 t u)\,d\pi`$ on $`L=M`$ has $`I=O(t^2)`$ by Taylor expansion for fixed $`c_1`$. Testing the difference of the means of $`u`$ bounds $`W_1`$ from below by $`c_1 t\int u^2\,d\pi/\operatorname{Lip}(u)`$, above $`t`$ for a sufficiently large choice. All larger orders have at least this distance.

For a missing ball center $`x\in\partial M`$, restrict $`\pi`$ to $`\{|y-x|\ge r\}`$ and normalize, retaining $`L=M`$ in the joint pair. The rate is $`O(r^m)`$ since $`\pi`$ gives each small ambient boundary ball of radius $`r`$ mass comparable to $`r^m`$, by the positive bounded angular density and bi-Lipschitz radial map. The original mass in the half-radius ball has to move at least $`r/2`$. Thus $`W_j\ge c_j r^{1+m/j}`$, including $`j=\infty`$. Choosing $`r`$ a sufficiently large fixed multiple of $`t^{j/(m+j)}`$, or of $`t`$ at infinity, gives the second lower estimate. Use the smaller of the two costs. Both examples give strict inequalities inside open events in the weak probability topology. In fact $`W_\infty`$ is weakly lower semicontinuous by compactness of couplings with bounded displacement. Applying the CT1 lower bound at these pairs proves all the transport lower bounds.

The missing-mass example alone does not ensure the absence of even one site near $`x`$. For the site lower bound put all sites away from $`B_{\rm amb}(x,2t)`$ by using only part of the lower construction of CT1 §4. Here are the details. First shrink $`M`$ homothetically about zero sufficiently little that the copy $`L`$ has positive buffer in $`K`$, $`d_H(L,M)<t/2`$, and $`\Omega(L)> A-t^m`$. It eventually lies in $`K_n`$. Its boundary outside the closed ambient $`3t`$-ball about $`x`$ has affine measure at least $`A-Ct^m`$, by the same uniform cap bound and homothety. Use only disjoint small closed graph tiles inside this open boundary portion. They can cover all but arbitrarily small affine measure of the portion, by the finite Vitali selection in CT1 §4 or by first exhausting the portion by compact sets. The $`C^2`$ positive radii give the upper and lower graph Hessian bounds and uniform quadratic approximations needed there. Take the mesh small so every allowed inserted point is within $`t/2`$ of its boundary tile. All sites then miss the $`2t`$-ball. The exposing-plane argument in CT1 uses only disjointness of the chosen traces and containment in the body, so losing other tiles leaves it valid. No Hausdorff approximation to the entire boundary is needed.

For specificity if $`V_i`$ is the ambient Jacobian of tile $`i`$ and $`\theta`$ the horizontal shrink factor loss in CT1, allocate $`k_i/n`$ tending to the proportions of $`[(1-\theta)^{m+2}V_i]^b`$. The multinomial lower integral and (C5) give lower $`n^{2/m}`$-scaled $`n`$-th root at least
$$
             c_d\bigg(\sum_i [(1-\theta)^{m+2}V_i]^b\bigg)^P.
$$
Use the unnormalized integral of the row weights, which cost only $`\exp(o(n))`$. Each tile family is fixed for its own large-$`n`$ limit. Sending the mesh, integration error and missed mass to zero and then $`\theta\downarrow0`$ gives the bound $`c_d(A-Ct^m)^P`$. Divide by the total integral, with scaled root $`c_d A^P`$ from (C1). The event forces $`d_H(Z_n,\partial M)>t`$, and the resulting lower log bound is at least $`-C't^m`$. This finishes (Q3).

## 7. Checks and limits

For the unit ball with itself as wall, the gauge pressure is a positive constant times spherical area by (S1). Equations (Q1)–(Q2) give powers $`3/2`$ and $`7/4`$ in ambient dimensions three and four, respectively, and the logarithmic case at ambient dimension five. With genuine open slack the minimum cap mass vanishes on a fixed range of small radii. Then (Q2) recovers the orders of SC1 (S2). The more general criterion for quadratic order in $`m<4`$ allows a pressure gap even with a coincident wall. The transport crossover is at $`j=2m/(m-2)`$ for $`m>2`$, with no logarithmic penalty at this order.

Only (S1)–(S3) in their stated setting, the smooth gauge formula, and CT1 (C1)–(C2) with the indicated lower construction are needed from those notes. In particular (Q4) is required only for small deficits. The inputs also include WallLaw (WL13)–(WL19) for radial projection, the spherical layer argument and the closure issue, and Site as a separate Gaussian model. No Gaussian estimate, lattice pressure law or numerical value of $`c_d`$ enters.

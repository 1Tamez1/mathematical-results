# Note S1. Stability for all competitors and analytic structure of the maximizing family

## 1. Statements

Put $`K=[-1,1]^4`$, $`A=\max_{L\subseteq K}\Omega(L)>0`$ and
$$
           \mathcal M=\{M\subseteq K:\Omega(M)=A\},\qquad
           \Omega(L)=\int_{\partial L}\kappa_L^{1/5}\,dS .
$$
Throughout the competitors are all nonempty compact convex subsets, with the a.e. generalized curvature and zero value for thin sets. Distances are Hausdorff distances in the indicated coordinates.

**S1.** There exist $`c>0`$ and $`2\le P<\infty`$ such that **every** competitor satisfies
$$
              A-\Omega(L)\ \ge\ c\, d_H(L,\mathcal M)^P,\qquad
              d_H(L,\mathcal M)=\min_{M\in\mathcal M}d_H(L,M).             \tag{1}
$$
The constants are existential. There is no assumption of uniqueness, regularity or symmetry on the competitor.

**S2.** At any $`M\in\mathcal M`$ use the local family $`p(k)`$ of feasible gauges from Note [A1](A1-Analytic.md) with base $`p=p(0)`$, and let $`M(k)`$ be the body with gauge $`p(k)`$. There is $`c_M>0`$ such that every feasible $`L`$ sufficiently close to $`M`$ has gauge $`q`$ about zero and satisfies, with $`k=\ell(q-p)`$,
$$
                 \Omega(M(k))-\Omega(L)
                     \ \ge\ c_M\|q-p(k)\|_\infty^2
                     \ \ge\ c'_M d_H(L,M(k))^2 .                          \tag{2}
$$
Here $`\ell`$ consists of the finitely many smooth linear measurements of Note [A1](A1-Analytic.md) on spherical gauges. In particular for each small $`k`$, $`M(k)`$ is the unique maximizer among sufficiently close feasible bodies with those moments, on a fixed neighborhood of $`M`$. This is a local constrained comparison. If the nullspace of Note [A1](A1-Analytic.md) is zero at every global maximizer, the family is finite and $`P=2`$ is possible in (1).

**S3.** Near every $`M`$, the maximizing family is exactly the image by $`k\mapsto M(k)`$ of the zero set of the nonnegative real analytic function
$$
                            \Phi(k)= A-\Omega(M(k)).
$$
This is a local parametrization with Lipschitz inverse on its image. The compact family $`\mathcal M`$ has finitely many connected components and is locally connected. Either it is finite or it contains a nonconstant real analytic arc of global maximizers, with analyticity in the gauge spaces of Note [A1](A1-Analytic.md). The dichotomy leaves uniqueness open.

The proof is for the fixed cube. The assertions transport to its invertible affine images, with constants and gauge measurements in normalized coordinates, by affine covariance and equivalence of the two Hausdorff metrics. We first prove (2), including for competitors whose curvature may concentrate or vanish.

## 2. Inputs and reduction to smooth competitor gauges

Use A1–3 of Note [A1](A1-Analytic.md) at $`p`$. Recall the degree-one gauge convention and write on $`\mathbb S^3`$
$$
 A_v=\nabla^2_Sv+v I,\qquad \beta=1/5,\quad F(B)=(\det B)^\beta,\quad
                       J(q)=\int q^{-3} F(A_q)\,d\omega=\Omega(L).
$$
For $`v`$ in an affine chart $`v_c(x)=v(n+x)`$, $`x\perp n`$, the local formulas use $`D^2v_c`$ in place of $`A_v`$, as in Note [A1](A1-Analytic.md) §2. On buffered charts the two Hessians differ by uniformly invertible linear pullback and a bounded positive scalar. The points $`E=\{\pm e_i\}`$ are the eight poles. For $`m=p(k)`$ and $`f=F(A_m)`$, all sufficiently small $`k`$ satisfy the uniform bounds
$$
 A_m\asymp r^{5/2}I,\qquad f\asymp r^{3/2},\qquad
      m(n+x)=1+O(r^{9/2})\quad(r=|x|\text{ near a pole }n).                \tag{3}
$$
The first two use powers replaced by one on the remaining core. This follows from Note [A1](A1-Analytic.md) (1) and Sobolev embedding on fixed translated strips. All $`m`$ stay uniformly bounded in $`C^2`$, and $`m\to p`$ there as $`k\to0`$. The nullspace $`\mathcal K`$ of the continuous nonpositive form $`Q=J''(p)`$ in the Note [A1](A1-Analytic.md) space $`\mathcal E`$ has coordinates $`\ell|_{\mathcal K}`$. No symmetry is required for $`\mathcal E`$. Its local condition is
$$
              r^{-9/4}v_c(r\theta)\in H^2(dt_{\rm cyl}\,d\theta),
                                \qquad t_{\rm cyl}=-\log r .              \tag{4}
$$

All sufficiently close bodies contain a fixed ball around zero and are in a fixed larger ball. Thus their gauges are uniformly Lipschitz and uniformly bounded above and below by positive constants on the sphere. The sup norm of gauge differences on the sphere and Hausdorff distance are uniformly comparable there. Indeed inclusion up to an additive ball gives inclusion up to dilation using the fixed inner ball, in both directions. Conversely gauge closeness gives both dilation inclusions and the outer bound gives Hausdorff closeness.

It suffices for (2) to treat smooth feasible $`q`$ with $`A_q>0`$, keeping the reference $`p`$ fixed. For any feasible $`q`$ in the neighborhood average its rotations with a smooth nonnegative approximate identity on $`SO(4)`$, supported in distance $`\epsilon`$ of the identity, and add $`C\epsilon|\cdot|`$ with a large fixed $`C`$. The new homogeneous gauges are smooth off zero, strictly positively curved on the sphere and at least $`q`$ by the Lipschitz bound, hence feasible. They converge uniformly to $`q`$. Their spherical Hessians converge a.e. to the absolutely continuous density of the Hessian of $`q`$. Indeed in smooth local frames $`A_q`$ is a finite matrix measure by convexity. The pulled-back measures are averaged by kernels supported on caps of radius $`O(\epsilon)`$ and bounded by $`C'\epsilon^{-3}`$ there. This follows from the rotation submersion onto the sphere in local product coordinates using group kernels bounded by $`C'\epsilon^{-6}`$. The frame changes differ from the identity by $`O(\epsilon)`$. Differentiation of measures then gives the stated convergence, the singular part having density zero almost everywhere. Fatou gives $`J(q)\le\liminf J(q_\epsilon)`$, sufficient for passing the upper bound on $`J(q_\epsilon)`$ from (2) to $`q`$ by continuity of the moments and the reference family. The inward approximation parallels Variable §1.

## 3. What an almost vanishing loss implies

Suppose (2) fails near $`p`$. There is a sequence of such smooth competitors $`q\to p`$ uniformly, with $`m=p(k)`$, $`k=\ell(q-p)`$, satisfying
$$
             g=q-m,\qquad t=\|g\|_\infty>0,\quad t\to0,\qquad
                           J(m)-J(q)\le o(t^2).                           \tag{5}
$$
The gap on the left has not been assumed nonnegative. Suppress the sequence index. We have $`\ell(g)=0`$, and $`g(n)\ge0`$ for $`n\in E`$ by feasibility at the poles. Put
$$
       B=A_m,\quad X=B^{-1/2} A_g B^{-1/2},\qquad
       \mathcal D=F(B)+DF(B)[A_g]-F(A_q).
$$
These expressions are taken off the poles. With $`|X|`$ the Frobenius norm,
$$
                     \mathcal D\ge c_0 f\min(|X|^2,|X|).                  \tag{6}
$$
Indeed divide by $`f`$ and use the tangent gap of $`\det^\beta`$ at $`I`$ evaluated at $`I+X>0`$. Near $`I`$ this follows by (5) of Note [A1](A1-Analytic.md). Away from $`I`$ the gap is strictly positive by strict concavity and also on singular nonnegative matrices since $`1-3\beta>0`$. At infinity the tangent grows linearly while the determinant power grows at most as the power $`3\beta<1`$. Compactness yields (6).

The exact expansion, with integrals against $`d\omega`$, is
$$
\begin{split}
 J(q)-J(m)={}&-c(k)\sum_{n\in E}g(n)\\
    &+\int f[q^{-3}-m^{-3}+3m^{-4}g]\\
    &+\int (q^{-3}-m^{-3}) DF(B)[A_g]
                        -\int q^{-3}\mathcal D .                         \tag{7}
\end{split}
$$
The first line uses Note [A1](A1-Analytic.md) (2), since $`g`$ is $`C^2`$ and its moments are zero. The coefficient is bounded below by a positive constant. The second line is $`O(t^2)`$. The mixed integrand is bounded by $`C |g| f |X|`$. On $`|X|\le1`$ use Young's inequality, and on $`|X|>1`$ use small $`t`$, absorbing at most half the last integral up to $`O(t^2)`$. Thus (5) forces
$$
        \sum_{n\in E}g(n)+\int f\min(|X|^2,|X|)\le C t^2 .                 \tag{8}
$$

Normalize $`v=g/t`$, so $`\|v\|_\infty=1`$ and $`v(n)=O(t)`$. On each buffered affine chart decompose its flat Hessian into the parts $`G`$ and $`H`$ where $`|X|\le1`$ and $`|X|>1`$ respectively, extending each part by zero elsewhere in the chart. From (3), (8) and the bounded chart transformations,
$$
                 \int r^{-7/2}|G|^2\le C,\qquad
                 \int r^{-1}|H|\le Ct .                                  \tag{9}
$$
Again take the weights one on a fixed core. In particular the unweighted bounds are uniform on the finite cover.

## 4. Compactness in sup norm

In any smaller chart
$$
                         |\nabla v_c|\le C t^{-1/2}.                       \tag{10}
$$
Indeed $`q_c`$ is convex, the $`m_c`$ have uniformly bounded Hessians, and the difference is bounded by $`C t`$. Difference quotients over length $`\sqrt t`$ in both directions give (10).

For a ball of radius $`R`$ in such a chart, centered at $`y`$, differentiate the spherical mean of $`v_c`$ in its radius $`s`$. Its derivative is the integral of $`\Delta v_c`$ over $`B_s(y)`$ divided by $`4\pi s^2`$, by the divergence theorem. On $`0<s<t^{3/4}`$ use (10) directly to bound the derivative. Above that radius, (9) gives the bound $`C(s^{-1/2}+t s^{-2})`$. Integrating up to $`R`$, then taking volume means, proves
$$
       \left|v_c(y)-\fint_{B_R(y)}v_c\right|
                                 \le C(t^{1/4}+R^{1/2}).                  \tag{11}
$$
For each fixed small $`R`$ the means are uniformly equicontinuous in $`y`$ on buffered subcharts by boundedness and translation of balls. This gives uniform subsequential convergence of $`v`$, first on each smaller chart by (11) and then on the whole sphere by a finite cover. Write the limit as $`v_*`$. We have
$$
           \|v_*\|_\infty=1,\quad \ell(v_*)=0,\quad v_*(n)=0\quad(n\in E).  \tag{12}
$$
The good parts in (9) converge weakly along a subsequence in weighted $`L^2`$, and the other parts vanish in $`L^1`$. Distributional Hessian convergence identifies the weak limits with $`D^2(v_*)_c`$. In particular $`v_*`$ is locally $`H^2`$, with finite weighted Hessian integral at each pole. We still have to check (4). A weighted Hessian estimate alone would allow an affine slope at a pole.

## 5. Excluding a slope by the wall constraint

Work in one pole chart, centered at zero, suppressing the subscript $`c`$. For all sufficiently small $`R`$, (9) gives
$$
  \int_{B_R}|D^2v|\le C(R^{13/4}+tR),\qquad
  \int_{B_R}|D^2v|/r\le C(R^{9/4}+t).                                     \tag{13}
$$
For the first part of the Hessian use Cauchy–Schwarz with the weight $`r^{-7/2}`$, and for the second use its $`r^{-1}`$-weighted $`L^1`$ bound. Let
$$
             a_R=\fint_{B_R}v,\qquad b_R=\fint_{B_R}\nabla v .
$$
Integrating the same spherical derivative as in (11), now from zero and using the second bound of (13) after swapping integrations, shows $`|a_R|\le C(R^{9/4}+t)`$ since $`v(0)=O(t)`$. Two applications of the $`L^1`$ Poincaré inequality and the first bound of (13) give
$$
 \begin{split}
 \fint_{B_R}|v-a_R-b_R\cdot x|&\le C(R^{9/4}+t),\\
 \fint_{B_R}|\nabla v-b_R|&\le C(R^{5/4}+t/R).                             \tag{14}
 \end{split}
$$

In this affine chart cube feasibility means $`q_c(x)\ge1`$ everywhere near zero. Hence $`v\ge -C R^{9/2}/t`$ on $`B_R`$ by (3). The mean of the negative part of $`b_R\cdot x`$ is a positive universal multiple of $`R|b_R|`$. The value bound and (14) therefore imply
$$
                         |b_R|\le C(R^{5/4}+t/R+R^{7/2}/t).                \tag{15}
$$
At $`R=t^{4/9}`$ all three terms tend to zero. Moreover the gradient estimate in (14) bounds $`|b_R-b_S|\le C(R^{5/4}+t/R)`$ whenever $`R/2\le S\le R`$. For fixed small $`R`$, descend dyadically from $`R`$ to $`t^{4/9}`$, with a last comparable step. The two geometric sums and (15) at the small end give
$$
                        |b_R|\le C(R^{5/4}+t^{5/9})
$$
for all sufficiently small $`t`$ at that fixed $`R`$. Passing to the limit at fixed $`R`$ is justified for the gradient averages by the divergence theorem and uniform convergence, or by the trace formula for the limiting $`H^2`$ function. We obtain
$$
             \left|\fint_{B_R}v_*\right|\le C R^{9/4},\qquad
             \left|\fint_{B_R}\nabla v_*\right|\le C R^{5/4}.                \tag{16}
$$

Here is the full summability check. Take $`R_j=2^{-j}R_0`$ small and overlapping annuli $`U_j=\{R_j/4<r<R_j\}`$. Let $`a_j^*,b_j^*`$ be the respective means of $`v_*,\nabla v_*`$ on $`U_j`$, and set
$$
      e_j=\left(\int_{U_j}r^{-7/2}|D^2v_*|^2\,dx\right)^{1/2},
      \qquad h=9/4 .
$$
The sequence $`e_j`$ is square summable by (9). On the fixed annulus $`1/4<|y|<1`$, rescaling and the $`L^2`$ Poincaré inequality give
$$
   \|v_*(R_j y)-a_j^*-R_j b_j^*\cdot y\|_{H^2_y}\le C R_j^h e_j .           \tag{17}
$$
Indeed the squared norm of the second derivatives of the rescaling is bounded by $`C R_j^{4-3+7/2}e_j^2=C R_j^{2h}e_j^2`$. The annulus is centered, so the chosen means control the lower orders. On the common annulus of adjacent scales, equivalence of norms on affine functions yields
$$
      |a_j^*-a_{j+1}^*|+R_j|b_j^*-b_{j+1}^*|
                          \le C R_j^h(e_j+e_{j+1}).
$$
Both coefficient sequences tend to zero by (16) and subtraction of ball integrals. Summing from $`j`$ to infinity gives square summability of $`R_j^{-h}|a_j^*|`$ and $`R_j^{1-h}|b_j^*|`$, by convolution with geometric sequences of ratios $`2^{-h},2^{1-h}<1`$. Together with (17) this is (4), since on every rescaled annulus the cylinder derivatives are uniformly equivalent to the corresponding ordinary derivatives there. We have proved $`v_*\in\mathcal E`$ without assuming that the competitors respect a reflection.

## 6. The limiting second variation

Return to (7), divide by $`t^2`$, and discard the nonpositive pressure term. The scalar term tends to $`6\int p^{-5}F(A_p)v_*^2`$ by Taylor expansion and uniform convergence. For the mixed term, on $`|X|>1`$ its absolute integral after division is at most $`C t^{-1}\int_{|X|>1} f|X|=O(t)`$ by (8). Elsewhere $`A_g/t`$ restricted to $`|X|\le1`$ converges weakly in the weighted $`L^2`$ of (9) to $`A_{v_*}`$, in spherical coordinates by the chart transformations. The coefficients
$$
               \frac{q^{-3}-m^{-3}}{t}\,DF(A_m)
$$
converge strongly in the dual weighted norm to $`-3p^{-4}v_*DF(A_p)`$. Indeed their norm is at most $`C r^{-1}`$ near an end with square-integrable bound against $`r^{7/2}d\omega`$, and there is ordinary convergence off the poles. This identifies the mixed limit.

For the determinant term we have
$$
     \liminf \int q^{-3}\mathcal D/t^2
       \ \ge\ -\tfrac12\int p^{-3}D^2F(A_p)[A_{v_*},A_{v_*}].              \tag{18}
$$
To see this, first work on a fixed compact free region. For $`0<\epsilon<1/2`$ keep only $`|X|\le\epsilon`$ by nonnegativity. The discarded normalized Hessian has $`L^1`$ norm $`O_\epsilon(t)`$ there by (8), using $`|X|\le |X|^2/\epsilon`$ for the intermediate part. The retained normalized Hessians therefore still converge weakly in $`L^2`$ to the same limit on this region. Taylor's inequality for the gap at the identity gives its quadratic expression times $`1-O(\epsilon)`$ as a lower bound, by the strictly positive negative Hessian in (5) of Note [A1](A1-Analytic.md). Weak lower semicontinuity for the positive quadratic form, uniform convergence of coefficients away from the poles, and then $`\epsilon\downarrow0`$ prove the estimate on this region. Exhaust the free part. The full integral on the right is finite by (4).

By (5) the limsup of $`(J(q)-J(m))/t^2`$ is nonnegative. The preceding estimates and Note [A1](A1-Analytic.md) (6) imply
$$
                           0\le \tfrac12 Q(v_*,v_*)\le0 .
$$
Thus $`v_*\in\mathcal K`$. But $`\ell(v_*)=0`$ forces $`v_*=0`$, contradicting its unit sup norm in (12). This proves the uniform local comparison (2) for smooth feasible gauges. The approximation in §2 proves it for arbitrary feasible bodies near $`M`$.

## 7. Analytic consequences and the global estimate

For small $`k`$ the reference $`M(k)`$ lies in the same fixed neighborhood and has moments $`k`$. Hence (2) yields the constrained uniqueness in S2. Since these bodies are feasible, $`\Phi\ge0`$, and it is analytic by Note [A1](A1-Analytic.md). Any maximizer near $`M`$ has $`\Phi(k)=0`$ and must equal $`M(k)`$ by (2). Conversely every such zero gives a maximizer. Shrinking the parameter ball and the physical neighborhood as necessary gives a parametrization of the maximizing family locally, with continuous and locally Lipschitz map and inverse. Indeed the family is analytic into $`C^2`$ gauges and the inverse is obtained by the bounded linear measurements on gauges, using the norm comparison in §2. More explicitly one may take a small parameter ball all of whose reference bodies lie in the comparison neighborhood, then intersect that neighborhood with the condition that the measured parameter belongs to this ball.

By the finite-dimensional semianalytic set results of [Bierstone and Milman, Corollaries 2.7 and 2.11](https://www.numdam.org/item/10.1007/BF02699126.pdf#page=10), the analytic zero set is locally connected, has locally finitely many components and admits a locally finite analytic stratification compatible with it. These assertions are used inside open parameter neighborhoods, shrinking to relatively compact subneighborhoods. Compactness of $`\mathcal M`$ gives finitely many connected components, since its components are open in the locally connected family. If it is infinite, take a nonisolated point. A small relatively compact parameter neighborhood there must meet a positive-dimensional analytic stratum of the zero set, since a finite union of connected zero-dimensional strata is finite. A nonconstant analytic arc in this stratum maps by $`p(k)`$ to the required arc with distinct points, since the parameters are recovered by $`\ell`$. This proves S3.

Use also [Bierstone and Milman, Theorem 6.4 and Remark 6.5](https://www.numdam.org/item/10.1007/BF02699126.pdf#page=31), the finite-dimensional Łojasiewicz inequality. On a small closed parameter ball inside the analytic neighborhood, writing $`Z`$ for the zero set there, one has
$$
                         \Phi(k)\ge c_2\,\operatorname{dist}(k,Z)^{P_M}   \tag{19}
$$
for some $`P_M\ge2`$, increasing the exponent on a bounded ball if necessary. Indeed the two functions have compact subanalytic graphs on the ball, since $`Z`$ is compact semianalytic and its distance function there is subanalytic. If $`\Phi`$ is identically zero the distance is zero, and this includes the case of zero-dimensional parameter space.

Take a nearby competitor with $`k`$ inside that ball. Adding (2) and (19) gives
$$
 A-\Omega(L)\ \ge\ c_M\|q-p(k)\|_\infty^2+
                         c_2\operatorname{dist}(k,Z)^{P_M}.
$$
The sum $`\|q-p(k)\|_\infty+\operatorname{dist}(k,Z)`$ bounds $`d_H(L,\mathcal M)`$ from above up to a fixed factor, by taking a closest zero in the ball, the local Lipschitz parametrization and §2. Thus (1) holds in this neighborhood with exponent $`P_M`$. A finite subcover of $`\mathcal M`$ and the maximum of the finitely many exponents suffice there since distances are bounded. The complement in the compact class of all nonempty compact convex subsets of the cube has a strictly positive area gap when nonempty by upper semicontinuity. This gives (1) globally, including thin sets. If all the nullspaces vanish, each local parameter set is a singleton, whence finiteness by compactness, and (2) alone gives exponent two.

## 8. Provenance, boundary tests and limits

* Note [A1](A1-Analytic.md), A1–3, (1)–(6) and the spaces of §§3–5. Use the local result at each 4D cube optimizer, including the eight contact evaluations, the fact that $`\ell`$ separates the **whole** kernel and the analytic family of feasible gauges. The affine slope mentioned in Note [A1](A1-Analytic.md) §8 has cylinder rate $`-5/4`$ and is already excluded by $`\mathcal E`$. An unrestricted degree-one crossing at $`+5/4`$ corresponds to physical order $`r^{7/2}`$. The slope here is excluded by (13)–(16) before using the Hilbert-space kernel statement.
* The compactness and upper semicontinuity input for the global step is the same as for Note [C1](C1-Contacts.md), namely Compactness §1, with weight one and fixed compact wall.
* Variable §§1–2, is prior work on inward smoothing, comparing gauges with one rough competitor, and the concave tangent gap. These ingredients were rederived here. Its near-ellipsoid theorem is not used for the cube. Flux, also concerns support-distance powers there, using translation estimates different from the argument (9)–(17).
* [Bierstone and Milman, Semianalytic and subanalytic sets, Publ. Math. IHÉS 67 (1988)](https://www.numdam.org/item/10.1007/BF02699126.pdf). The finite-dimensional inputs are Corollaries 2.7 and 2.11 and Theorem 6.4 with Remark 6.5. We use them only after establishing the comparison for arbitrary nearby convex competitors.
* To test the proof, a linear function through a pole has zero chart Hessian and does not satisfy (4). Ignoring feasibility at positive radii in (15) would therefore leave a gap even with a pointwise zero limit at the pole. Likewise a unit supremum can disappear under mere weak $`L^2`$ convergence. The spherical mean estimate is used in dimension three of the chart to avoid that loss. The argument does not give an explicit exponent in the possibly degenerate case or exclude multiple isolated maximizers.

# Note NR1. Arbitrary perturbations of a nonround enclosure with a free region

Fix $`d=m+1\ge3,\ \beta=1/(m+2),\ \alpha=1-\beta,\ b=m\beta,\ k=db`$. Write $`H(v)=\nabla^2_{\mathbb S^m}v+vI`$. Surface area on the sphere is unnormalized. For a convex body $`L`$ put $`\Omega(L)=\int_{\partial L}\kappa^\beta\,dS`$ using a.e. generalized curvature. Set it to zero on thin compact convex sets. Let $`A(K)`$ be the supremum of $`\Omega`$ over nonempty compact convex subsets of the convex body $`K`$.

## 1. Statement

Suppose $`K_0`$ has **a unique global maximizer** $`M_0`$ whose support $`h`$ is smooth with $`B=H(h)>0`$. Put
$$
 D=\det B,\quad s=D^{-\beta},\quad S=H(s),\quad T=\operatorname{tr}(B^{-1}S),\quad Z=\{T=0\}.
$$
The necessary pressure condition is $`T\ge0`$, with $`T=0`$ off $`\{h=h_{K_0}\}`$. Assume that for every nonzero real $`\psi\in H^2(\mathbb S^m)`$ with $`T\psi=0`$ a.e.,
$$
 {\cal Q}(\psi)=
 \alpha\int sD\{\alpha(\operatorname{tr}X)^2-\operatorname{tr}(X^2)\}<0,
 \qquad X=B^{-1}H(\psi).                                                     \tag{1}
$$
Here and below matrix products inside the trace are ordinary products. The condition holds in each of the following situations.

* $`Z`$ has spherical measure zero, in particular if there is a strictly positive trace margin.
* $`S=0`$ everywhere on $`Z`$. This includes every such smooth $`M_0`$ of elliptic type, since $`S\ge0`$ there.
* $`Z`$ is a finite union of disjoint compact sets, each contained in an open hemisphere. The hemispheres may differ. No matrix sign on $`S`$ is required.

Then there are $`\epsilon,c>0`$ such that **every** convex body $`K`$ with $`d_H(K,K_0)<\epsilon`$ has just one maximizer $`M`$, and every nonempty compact convex $`L\subseteq K`$ satisfies
$$
                  A(K)-\Omega(L)\ \ge\ c\,d_H(L,M)^{\,2+k}.                \tag{2}
$$
The constants are existential and depend on the reference. The nearby walls and competitors need no regularity or symmetry. No sign is asserted for general nonelliptic free regions. A test at one body alone does not exclude other optima far away in $`K_0`$.

## 2. First and second variations at the reference

Choose $`0\in\operatorname{int}M_0`$. For any body about zero let $`P`$ be its gauge, $`p=P|_{\mathbb S^m}`$, $`A=H(p)_{\rm ae}`$, $`F(A)=(\det A)^\beta,\ f=F(A),\ U=\sqrt f`$. The radial formula is
$$
                      J(p)=\Omega(L)=\int p^{-m} f .                         \tag{3}
$$
Indeed in either chart $`Y=(y,\pm1)`$, $`\phi(y)=P(Y)`$, the radial parametrization $`Y/\phi`$ has Jacobian $`|\nabla P(Y)|\phi^{-m-1}`$, and its second form is $`D^2\phi/(\phi|\nabla P(Y)|)`$ in the positive convention. The chart integral is $`\int\phi^{-m} F(D^2\phi)`$. Since $`D^2\phi=|Y|^{-1}\Pi^t A\Pi`$ for the projection of the horizontal plane onto $`Y^\perp`$, $`|\det\Pi|=|Y|^{-1}`$, the chart density $`F(D^2\phi)`$ is $`f(Y/|Y|)/|Y|`$. These computations apply at Alexandrov points. A finite cover by bounded interior charts gives $`\int f^{m+2}\le C`$ uniformly under fixed inner and outer radii, by the volume bound on subgradient images. Equivalently convolve on a buffered chart, add a vanishing strictly convex quadratic, use the injective gradient change of variables, and pass by Fatou.

At the smooth reference use $`p_0`$ for its gauge on the sphere. The normal formula $`\Omega=\int D^\alpha`$ follows by the Gauss map. Support variation $`h+t\psi`$ gives derivative
$$
              \alpha\int s\,\operatorname{cof}B:H(\psi)=\alpha\int DT\psi .    \tag{4}
$$
Here the cofactor is divergence free by the Codazzi identity for $`H(h)`$, so two integrations by parts move $`H`$ onto $`s`$. The second derivative is (1). All smooth nonpositive $`\psi`$ are feasible for small positive $`t`$, and both signs are feasible on compact subsets of the open slack set. This proves the pressure condition. In particular $`\int \alpha hDT=k\Omega(M_0)>0`$.

For radial direction $`z=z(n)`$ corresponding to outer normal $`n`$, the support velocity induced by $`p_0+t u`$ is
$$
                  \psi(n)=-h(n)u(z)/p_0(z).
$$
The change of direction is a smooth diffeomorphism. The support acceleration is
$$
              h(n)\{2v(z)^2+p_0(z)|\nabla v(z)|_{H(p_0)^{-1}}^2\},
                      \qquad v=u/p_0.                                       \tag{5}
$$
Indeed maximize $`(n\cdot z)/(p_0(z)+tu(z))`$ over $`z`$. At the maximizer when $`t=0`$ the negative Hessian of its logarithm is $`H(p_0)/p_0`$, and the derivative of the log gradient is $`-\nabla v`$. The envelope derivative gives (5). Thus if $`T\psi=0`$ a.e., then $`J''(p_0)[u,u]={\cal Q}(\psi)`$. The acceleration term vanishes by (4) because $`v`$ and its weak gradient vanish a.e. on the preimage of $`\{T>0\}`$. The second derivative identity, initially for smooth functions including the acceleration term, extends by density to $`H^2`$ by continuity of all quadratic integrals.

To check the second sufficient condition in §1 use the mixed determinant identity
$$
 \int sD\{(\operatorname{tr}X)^2-\operatorname{tr}(X^2)\}
 =\int \psi D\{T\operatorname{tr}X-\operatorname{tr}(B^{-1}S X)\}.          \tag{6}
$$
For smooth $`\psi`$ differentiate the integration-by-parts identity in (4) in the support argument $`h`$, holding $`s,\psi`$ fixed. Approximation gives (6) in $`H^2`$. If $`S=0`$ on $`Z`$ and $`T\psi=0`$, (6) vanishes. Then (1) reduces to $`-\alpha\beta\int sD(\operatorname{tr}X)^2`$. At equality $`\operatorname{tr}X=0`$ a.e. Apply (6) with weight $`h`$ in place of $`s`$, so its right side is $`(m-1)\int \psi D\operatorname{tr}X=0`$. As $`h>0`$ and $`X`$ is similar to a symmetric matrix, $`H(\psi)=0`$ a.e. The degree-one extension has zero distributional Hessian off zero, hence is linear. This translation velocity vanishes on the nonempty open set $`\{T>0\}`$, forcing zero. No general affine velocities were discarded.

For the third condition split $`\psi`$ using disjoint smooth cutoffs equal to one around the respective compact sets. The integral is additive for the separated pieces. For one piece with normal support in $`\{n\cdot e>0\}`$ write the upper surface as a graph $`b_0(y)`$ along $`e`$ on the interior of the projection. Approximate the piece in $`H^2`$ by smooth functions supported in a fixed slightly larger compact part of this hemisphere. Changing the support there leaves the graph fixed outside a compact subdomain and does not change the projection or lower graph. Its velocity is $`w(y)=\psi(n(y))/(n(y)\cdot e)`$. The graph path $`b_0+tw`$ gives the same support velocity and an acceleration quadratic in $`\nabla w`$, by maximizing $`n\cdot(y+(b_0(y)+tw(y))e)`$ at fixed normal. Only the upper graph patch changes. Its curvature stays strictly positive for small $`|t|`$ for each smooth approximant. By (4) the acceleration contributes zero in the limit because $`w,\nabla w`$ vanish a.e. where $`T>0`$. The second derivative in the graph is $`\int F''(-D^2 b_0)[D^2w,D^2w]`$, strictly negative unless $`D^2w=0`$ a.e. Indeed
$$
       -F''(A)[E,E]=\beta F(A)
         \{\operatorname{tr}((A^{-1}E)^2)-\beta(\operatorname{tr}(A^{-1}E))^2\}
$$
is positive definite on symmetric matrices since $`m\beta<1`$. Compact support excludes a nonzero affine $`w`$. This proves the last test.

## 3. Normalized pairs at a smooth limit

We include the compactness details to specify exactly how a nonround reference enters. The argument adapts Notes Origins, Lines, FourWall and Variable. A shorter line-wise treatment of singular mass below suffices here.

The maximum exists by upper semicontinuity of generalized affine area and Blaschke compactness. At thin limits upper semicontinuity follows by enclosing the bodies in bounded boxes of volumes tending to zero, scaling to a unit cube, and using the affine factor $`|\det|^b`$ and the uniform area bound there by Hölder. If $`K_j\to K_0`$, inner and outer dilations of $`K_0`$ by factors tending to one sandwich $`K_j`$. Hence $`A(K_j)\to A(K_0)`$, and by uniqueness every sequence of vanishing deficits in these walls converges to $`M_0`$.

For an exact maximizer with interior origin, $`A>0`$ a.e. Indeed $`P+\eta|\cdot|`$ is feasible inward, the weight in (3) loses at most $`C\eta`$ in relative terms, and on singular $`A`$ the determinant power gains at least $`\eta^b`$ with $`b<1`$. Write $`+`$ for an exact maximizer and $`-`$ for a competitor of deficit $`\delta`$. We prove for nearby walls and sufficiently small deficits
$$
 \int \bar f\,a^2\le C\delta,\qquad
 p=(p_++p_-)/2,\quad a=(p_+-p_-)/2,\quad \bar f=(f_++f_-)/2 .                \tag{7}
$$
Otherwise take a sequence of walls and pairs as above with $`t^2=\int\bar f a^2>0,\ \delta=o(t^2)`$, $`\delta\to0`$. Both gauges converge uniformly to $`p_0`$ and their gradients converge uniformly a.e. to its gradient by convexity and smoothness of the limit. In particular $`t\to0`$.

One may smooth the minus gauge from above by a rotation mollification at scale $`\eta`$ plus $`C\eta|\cdot|`$, using a Lipschitz bound and $`C`$ sufficiently large. This remains feasible and has positive definite spherical radii. For each fixed body the mollified Hessians converge to the a.e. density at almost every point by differentiation of matrix measures. In local sphere frames the projected mollifiers have mass one, bound $`C\eta^{-m}`$ and support of radius $`O(\eta)`$, by smooth group charts, with frame rotations tending uniformly to the identity. The $`L^{m+2}`$ bound following (3) gives $`L^1`$ convergence of the determinant powers. Choose the errors in $`t^2`$ and in area to be $`o(t^2)`$. The plus body stays exact.

Write $`A_0=H(p_0)>0`$, $`f_0=F(A_0)`$. Both $`A_\pm\to A_0`$ in $`L^1`$. Indeed their full matrix measures converge weakly by distributional convergence and the bounded trace masses. The integral of the nonnegative tangent remainder of $`F`$ at $`A_0`$, weighted by $`p_0^{-m}`$, plus the integral of the tangent coefficient against any singular part, tends to zero by (3) and convergence of areas. The remainder is uniformly strictly positive away from $`A_0`$, and grows at least linearly at infinity by $`b<1`$. Thus $`U_i\to U_0=\sqrt{f_0}`$ in $`L^2`$.

Set $`G(A,B)=F((A+B)/2)-(F(A)+F(B))/2`$. The following inequalities hold for positive definite $`A,B`$,
$$
 G(A,B)\ge c|\sqrt{F(A)}-\sqrt{F(B)}|^2,\qquad
  |\chi(A)-\chi(B)|^2\le C_\chi G(A,B) ,                                     \tag{8}
$$
where $`\chi`$ is any smooth cutoff compactly supported inside the positive cone. For the first, determinant-root concavity reduces to the two-point power mean of order $`1/b>1`$ of the two $`F`$'s. Normalize their sum to one and use strictness and the positive second derivative of the difference from their arithmetic mean at equality. For the second, take one matrix in the compact support, use the strictly negative second derivative near it, and strict concavity on the interior of segments to a distinct semidefinite endpoint. At infinity $`F((A+B)/2)`$ tends uniformly to infinity and is at least $`2^{-b}F(B)`$.

The midpoint gauge is feasible. Taylor expansion of its weight relative to the endpoints gives
$$
           \int G(A_+,A_-)+\int(U_+-U_-)^2\le C(t^2+\delta)\le C't^2.         \tag{9}
$$
Indeed the error is bounded by $`C\int[\bar f a^2+|a|\sqrt{\bar f}|U_+-U_-|]`$ and the cross term is absorbed using (8). This estimate uses only fixed radii. For $`r=p_-/p_+`$ and the tangent remainder
$$
          {\cal B}=DF(A_+):(A_--A_+)-(f_--f_+)
$$
we also have
$$
      \int {\cal B}+\int f_+|\nabla r|_{A_+^{-1}}^2\le C t^2.                 \tag{10}
$$
Use the feasible gauge $`((1-\theta)P_+^2+\theta P_-^2)^{1/2}`$. The a.e. Hessian at $`\theta>0`$ dominates $`(1-C\theta)A_+`$ by the norm chain rule, so Fatou applies to the derivative from the right with an integrable lower bound. After factoring out $`p_+^{-m}`$, the derivative integrand is
$$
 r{\cal B}+\beta p_+ f_+|\nabla r|^2_{A_+^{-1}}+
 r(f_--f_+)-\tfrac b2 f_+(r-1)^2-\tfrac m2 f_+(r^2-1).
$$
Subtract $`r^{-m}f_--f_+`$ from the last three terms. The absolute error is at most $`C(|a||f_--f_+|+\bar f a^2)`$, of integral $`O(t^2)`$ by (9). The derivative has nonpositive integral by maximality, and the subtracted expression integrates with the weight to $`-\delta`$. This proves (10).

## 4. Strong compactness and derivatives on retained lines

First we show that $`U_+ a/t`$ is precompact in $`L^2`$. Use buffered rectangles in a fixed chart, with $`a_c=\phi_+-\phi_-`$ the full chart difference. In this section $`U_i`$ in chart formulas means $`\sqrt{F(D^2\phi_i)}`$. For any fixed unit coordinate direction $`e`$, writing $`\omega=1+\partial^2_{ee}\phi_+`$ with its a.e. derivative,
$$
                 \int U_+^2|\partial_e a_c|^2/\omega\le C t^2.             \tag{11}
$$
Indeed $`a_c=(1-r)\phi_+`$. For the derivative of $`r`$, use (10) in the chart via (3) and $`|\partial_e r|^2\le(\partial^2_{ee}\phi_+)|\nabla r|^2_{(D^2\phi_+)^{-1}}`$. Other terms use the slope bound and the definition of $`t`$.

Common translation of both bodies and the wall by a small horizontal vector $`\lambda e`$ changes the chart coordinate to $`Y_i(y)=y+\lambda\phi_i(y)e`$, leaves the value $`\phi_i^\lambda(Y_i(y))=\phi_i(y)`$, and transforms $`U_i^2`$ by division by $`1+\lambda\partial_e\phi_i(y)`$ by the area formula (3). These maps are uniformly bi-Lipschitz. The translated version of (9) is still bounded by $`Ct^2`$. In fact on each of the two full charts the squared normalization is comparable to
$`\int |a_c|^2(\phi_++\phi_-)^{-m-2}(U_+^2+U_-^2)`$.
At $`Y_i(y)`$ the translated difference is $`O(|a_c(y)|)`$ by the slope bound, and the density Jacobian cancels. Thus for either ordered pair $`i,j`$ of opposite indices, $`z=Y_j^{-1}Y_i(y)`$, $`J_{ij}=(1+\lambda\partial_e\phi_i(y))/(1+\lambda\partial_e\phi_j(z))`$, we have on a buffered box
$$
                        \int |U_i(y)-\sqrt{J_{ij}}U_j(z)|^2\le Ct^2 .
$$
Integrate over small $`\lambda`$. For each $`y`$ with $`a_c(y)\ne0`$ set
$$
     z=y+\tau a_c(y)e,\qquad \lambda_{ij}=\tau a_c(y)/(\phi_i(y)-\phi_j(z)).
$$
For $`|\tau|\le\tau_0`$ sufficiently small this is uniformly bi-Lipschitz in $`\tau`$ onto its image, since the denominator is $`\pm a_c(y)+O(|\tau a_c(y)|)`$ and its derivative is $`O(|a_c(y)|)`$. Also $`y\mapsto z`$ is uniformly bi-Lipschitz for each $`\tau`$. Use (9) to replace both densities by $`U=U_+`$. In $`L^2(dy\,d\tau)`$ the two errors $`U(y)-\sqrt{J_{ij}}U(z)`$ are $`O(t)`$. Consequently $`U(y)(J_{+-}-J_{-+})`$ has norm $`O(t)`$ as well. At a zero of $`a_c`$ take both Jacobians equal to one for this comparison.

For $`p_i^e=\partial_e\phi_i`$, the two increments $`s_i=p_i^e(z)-p_i^e(y)`$ have the same weak sign by convexity along lines. We have
$$
 J_{+-}-1=c_+(\partial_e a_c-s_-),\quad
 J_{-+}-1=c_-(\partial_e a_c+s_+),
$$
where $`c_+=\lambda_{+-}/(1+\lambda_{+-}p_-^e(z))`$ and $`c_-=-\lambda_{-+}/(1+\lambda_{-+}p_+^e(z))`$ are bounded and have the same sign. Hence $`|J_{ij}-1|\le C|\partial_e a_c|+C|J_{+-}-J_{-+}|`$. We obtain
$$
       |U(z)-U(y)|\le C U(y)|\partial_e a_c(y)|+R(y,\tau),
               \qquad \|R\|_2=O(t).
$$
Choose a smooth probability density $`\rho`$ compactly supported in $`(-\tau_0,\tau_0)`$, and put $`v_e(y)=(a_c(y)/t)\int U(z)\rho(\tau)d\tau`$. Then
$$
 \|v_e-a_c U/t\|_2=o(1),\qquad \int |\partial_e v_e|^2/\omega\le C .         \tag{12}
$$
The first follows from uniform smallness of $`a_c,\nabla a_c`$. For the second,
$`\partial_e v_e=-t^{-1}\int U(z)(1+\tau\partial_e a_c(y))\rho'(\tau)d\tau`$
by integration by parts for smooth $`U`$, then by $`L^2`$ approximation using bi-Lipschitz changes. Subtract $`U(y)`$ inside, apply the last difference estimate and (11), and bound the constant part by (11) too.

On almost every line parallel to $`e`$ the integral of $`\omega`$ is uniformly bounded by convexity and bounded slopes. The weak derivative formula ensures an absolutely continuous representative there. Cauchy–Schwarz and Fubini now give $`\int|v_e(y+he)-v_e(y)|^2dy\le C|h|`$ in a smaller box. Use (12) in each direction and telescope translations. Approximation by means on a finite grid gives strong precompactness locally, hence globally using finitely many charts.

Returning to spherical notation, extract a subsequence so that
$$
                U_\pm a/t\to U_0u\quad\text{strongly in }L^2,\qquad
                    \int f_0u^2=1 .                                        \tag{13}
$$
The minus sign uses (9) and $`\|a\|_\infty=o(1)`$. We next need sets of asymptotically full measure on which the following restricted sequences, extended by zero, have the indicated weak $`L^2`$ limits,
$$
          \nabla a/t\rightharpoonup\nabla u,\qquad
            (A_+-A_-)/(2t)\rightharpoonup H(u),\qquad u\in H^2 .              \tag{14}
$$
Here $`A_\pm\to A_0`$ uniformly a.e. on those sets.

To see why line integrations by parts are legitimate, fix a direction $`e`$ on a buffered chart and replace the plus gauge by the average of its shears $`P_+(x+sze,z)`$ for a mean-zero random $`s`$ supported on $`[-h,h]`$. The average dominates $`P_+`$ and is feasible. Write $`A_s`$ for the shifted a.e. chart Hessian, $`f_s=F(A_s)`$, $`M`$ for the a.e. Hessian of the average. Then $`M\ge\mathbb E A_s`$ a.e. by positivity of singular Hessian measures. On any compact box
$$
                  \int [F(M)-\mathbb E f_s]\le C h^2 .                       \tag{15}
$$
Indeed each shifted full gauge has unchanged area by the chart translation. In both full charts write $`w`$ for the power $`-m`$ of the averaged gauge and $`\bar f_c=\mathbb E f_s`$. Taylor expansion of the shifted weights gives the integrand error above $`w\bar f_c`$ at most $`Cw(h^2\bar f_c+h\sqrt{\bar f_c\operatorname{Var}(\sqrt{f_s})})`$. Here shifted heights have relative oscillation $`O(h)`$, mean deviation zero, and one subtracts $`(\mathbb E\sqrt{f_s})^2`$ in the linear term. By Jensen applied to independent pairs and (8), $`F(M)-\bar f_c\ge c\operatorname{Var}(\sqrt{f_s})`$. Absorb the cross term upon integrating both charts and use maximality. This proves (15).

For a two-point symmetric shift, (8) and (15) give bounded local $`H^1`$ norms of $`\chi_y(D^2\phi_+)`$ for any smooth family of compact positive-cone cutoffs with common compact support locally. The smooth variation in $`y`$ costs $`O(h)`$ in the difference estimate. Use cutoffs equal to one near $`D^2\phi_0(y)`$ and vanishing outside a fixed small neighborhood. Their complements have $`L^2`$ norm tending to zero. The integral over transverse coordinates of the squared line supremum of a complement $`g`$ is bounded by $`C\|g\|_2(\|g\|_2+\|\partial_e g\|_2)`$ by one-dimensional Sobolev slicing. Thus outside whole lines of vanishing transverse measure the plus Hessian is uniformly a.e. close to the reference along entire buffered intervals. Let the cutoff radius decrease sufficiently slowly.

On those retained lines there is no singular second derivative in direction $`e`$ on smaller intervals. Here is a direct proof, for each fixed body and retained family. The directional measure disintegrates into the one-dimensional second derivatives on lines by Fubini, and their a.e. densities are the corresponding directional entries of the Alexandrov Hessian. For the uniform averaging shift in (15) the $`ee`$ entry of $`M-\mathbb E A_s`$ is the interval average $`q_h`$ of the singular line measure, by this same disintegration. On the retained lines $`\mathbb E A_s`$ lies in a fixed compact positive range, $`0\le q_h\le C/h`$ by the slope bound, and
$$
       F(M)-\mathbb E f_s\ \ge\ F(M)-F(\mathbb E A_s)
                 \ \ge\ c[(1+c q_h)^\beta-1]\ \ge\ c' h^{1-\beta}q_h .
$$
The middle inequality uses the determinant of $`I`$ plus a positive semidefinite matrix, which is at least one plus its trace. Integrate and use (15). The resulting integral of $`q_h`$ is $`O(h^{1+\beta})`$. It dominates the total singular mass on a further interior interval integrated over retained transverse coordinates. Sending $`h`$ to zero proves the assertion. This argument needs no claim about the full Monge–Ampère measure.

On retained lines (13) gives strong unweighted local convergence of the normalized height (with the factor $`|Y|`$ for homogeneous extension), and (11) bounds the normalized directional gradient in $`L^2`$. The remainder in (10) is bounded below there by $`c\min(|A_--A_+|^2,|A_--A_+|)`$, by strict concavity and sublinearity at infinity on the compact reference range. Hence where $`|A_--A_+|>\rho_t`$ for $`\rho_t\downarrow0,\ t/\rho_t\to0`$, the normalized Hessian has $`L^1`$ cost $`O(t/\rho_t)`$ on retained lines. This additional deletion has measure $`O(t^2/\rho_t^2)`$, and the rest has bounded $`L^2`$ norm. Integrate once and twice along the **whole** retained lines against smooth compact tests before the additional deletion, using the previous paragraph and smoothness of the minus body. This identifies the directional weak derivative limits. Use coordinate and pairwise-sum directions, polarization, finite buffered covers, and then intersect the retained and truncated sets. Further deletions of vanishing measure do not affect weak $`L^2`$ limits of bounded sequences. This proves (14). Also by Taylor expansion of $`\sqrt F`$ there and (9) globally,
$$
       (U_+-U_-)/t\rightharpoonup U_0\beta\,\operatorname{tr}(A_0^{-1}H(u))
                                                           \quad\text{in }L^2. \tag{16}
$$

## 5. Mixed variation and the nonround cancellation

Fix any smooth real $`w`$. Take a positive constant $`c<\min p_0/2`$, let $`r_0=p-c,\ l=a/r_0,\ Z_1=\nabla a-l\nabla p,\ \lambda=\max p/p_0\to1`$. For a sufficiently large fixed $`N=N(w)`$ use the gauge
$$
             q=p+twa+a^2/r_0+Nt^2(\lambda p_0-p).                            \tag{17}
$$
It dominates the wall gauge by $`|tw|\le1`$ and nonnegativity of the last two corrections. Its spherical Hessian is $`K+R`$, where
$$
\begin{split}
 K&=\gamma H(p)+\xi H(a),\qquad \gamma=1-Nt^2-l^2,\quad \xi=tw+2l,\\
 R&=Nt^2\lambda A_0+cl^2 I+2Z_1\otimes Z_1/r_0
       +ta\nabla^2 w+t(\nabla w\otimes\nabla a+\nabla a\otimes\nabla w).
\end{split}
$$
Indeed the homogeneous perspective $`a^2/r_0`$ contributes $`2lH(a)-l^2H(r_0)+2Z_1\otimes Z_1/r_0`$. The formula holds for measures with the continuous coefficients on the Hessian measures and the bounded gradient products taken a.e. One can regularize on chart interiors, pass using uniform convergence of coefficients, weak convergence of Hessian measures with bounded variation, and bounded a.e. convergence of gradients. Eventually $`\gamma>|\xi|`$, so $`K`$ is a positive combination of the two full positive Hessian measures. In a unit direction $`e`$ the last two terms of $`R`$ cost at most $`C_w t(|l|+|e\cdot Z_1|)`$. Young's inequality and $`A_0\ge c_0 I>0`$ give $`R\ge0`$. Positivity of the distributional Hessian gives convexity off the origin by convolution in charts, and positivity and homogeneity handle lines through zero. This proves admissibility even for rough plus gauges.

Write $`\widehat f=(f_+-f_-)/2`$, $`\bar\Omega`$ for the mean endpoint area, and use only a.e. densities inside $`F`$. By concavity,
$`F(K)\ge\gamma^b\bar f+\gamma^{b-1}\xi\widehat f`$.
Let $`W=p_0^{-m} f_0,\ V=\beta\operatorname{tr}(A_0^{-1}H(u))`$. Then
$$
 \liminf\frac{\int q^{-m}F(K)-\bar\Omega}{t^2}
 \ \ge -C+\int W[-mwu/p_0+wV-bN],                                      \tag{18}
$$
with $`C`$ independent of $`w,N`$. In detail,
$`\bar\Omega=\int p^{-m}\bar f+O(t^2)`$,
$`\int |a\widehat f|=O(t^2)`$, $`\int|\widehat f|=O(t)`$ by (9). Also $`\bar f a/t\to f_0u`$ strongly in $`L^1`$, and $`\widehat f/t`$ pairs against bounded fixed tests with limit $`f_0V`$, by factoring differences of squares and using (13),(16). Expand $`\gamma^b`$ as $`1-bNt^2-bl^2+o_w(1)(t^2+l^2)`$. The $`l^2`$ and $`2l\widehat f`$ costs are bounded by $`Ct^2`$ independently of the test. Uniformly convergent coefficients in the $`\xi\widehat f`$ term incur $`o_w(t^2)`$. The height correction $`Nt^2(\lambda p_0-p)=o_w(t^2)`$ uniformly. Expand $`q^{-m}-p^{-m}`$ to first order, with the $`a^2/r_0`$ cost $`O(t^2)`$ and squared remainder $`o_w(t^2)`$ integrated against $`\bar f`$. This gives (18).

Since $`R\ge0`$, keep the determinant gain only on the common good sets of (14). There $`K\to A_0,\ R\to0`$ uniformly a.e., so by the integral derivative formula the gain times $`q^{-m}`$ is bounded below by
$`(1-o_w(1))\beta W\operatorname{tr}(A_0^{-1}R)`$.
Omit the two positive terms containing $`l^2,Z_1\otimes Z_1`$ after this estimate. By (13),(14) the resulting lower bound for the integrated gain divided by $`t^2`$ has limit
$$
        \int W\,[bN+\beta\operatorname{tr}(A_0^{-1}
           (u\nabla^2 w+\nabla w\otimes\nabla u+\nabla u\otimes\nabla w))].
$$
The term $`bN`$ cancels (18) **pointwise in the reference weight**. Replacing $`p_0`$ in (17) by a constant would generally lose both the negligible height correction and this cancellation. The remaining terms combine by the product rule. Feasibility and $`\delta=o(t^2)`$ give
$$
                       0\ge -C+J'(p_0)[wu].                               \tag{19}
$$
The subsequence was fixed before choosing $`w`$. Using arbitrary multiples of either sign and (4) gives $`T\psi=0`$ a.e. for $`\psi=-h(u/p_0)\circ z`$.

We still have the ordinary midpoint comparison. On the common good sets Taylor expand $`G(A_+,A_-)`$ and use (14) and weak lower semicontinuity of the positive quadratic form $`-F''(A_0)`$. Drop $`G\ge0`$ elsewhere. This gives
$$
 \liminf\frac{\int p^{-m}G(A_+,A_-)}{t^2}
       \ge-\tfrac12\int p_0^{-m} F''(A_0)[H(u),H(u)] .
$$
Expanding only the two weights in $`\bar\Omega-\int p^{-m}\bar f`$ gives the terms
$`-mp^{-m-1}a\widehat f+\tfrac12m(m+1)p^{-m-2}a^2\bar f`$
up to integrated $`o(t^2)`$. After division by $`t^2`$ the limits use (13) strongly against (16) weakly in the first product and (13) in the second. Hence
$$
       0\ge\liminf [J(p)-\bar\Omega]/t^2
                      \ge-\tfrac12 J''(p_0)[u,u]=-\tfrac12{\cal Q}(\psi).
$$
But $`\int f_0u^2=1`$ and (1) contradict this. That proves (7). No normalization by translating just one competitor was used. In particular at zero deficit $`f_+>0`$ a.e. and continuity force equality of gauges.

## 6. Cap estimate and a nonellipsoidal test

Here is a short conversion of (7) to (2), following the quadratic cap comparison in Notes Corners and Sections. Put $`\eta=d_H(L,M)>0`$ and choose a support direction realizing it. Let $`N_1`$ be the protruding body, either one. With small deficit the two bodies have common fixed inner and outer ball bounds and $`\eta`$ is small, by compactness at $`K_0`$. Use this direction as last axis and let $`H_1`$ be the top height of $`N_1`$. Its upper cap above $`H_1-\eta/2`$ is parametrized by
$$
        E=\{\phi<\min\phi+\sigma\},\quad
        \sigma=(H_1-\eta/2)^{-1}-H_1^{-1}\asymp\eta .
$$
These charts stay uniformly bounded. Bounded slopes give $`|E|\ge c\eta^m`$. With $`y_*`$ a minimizer of $`\phi`$, take a matrix $`R_1`$ with columns in $`\overline E-y_*`$ maximizing absolute determinant. Thus $`|\det R_1|\le m!|E|`$ and $`|R_1^{-1}(y-y_*)|_\infty\le1`$ on $`E`$. Replace the gauge on the patch by the maximum of $`\phi`$ and
$$
       \min\phi+\sigma(1/4+|R_1^{-1}(y-y_*)|^2/(8m)).
$$
It is unchanged near the patch edge, convex by the homogeneous perspective, and feasible inward. On the contraction of $`E`$ about $`y_*`$ by $`1/8`$ it equals the quadratic. Therefore the original cap mass plus $`\delta`$ is at least $`c|E|(\sigma^m/|E|^2)^\beta\ge c'\eta^k`$. Throughout this cap the two radial distances differ by at least $`\eta/2`$ because the second body lies below the lower support plane. Thus the gauge difference has absolute value at least $`c\eta`$. Multiply the preceding cap bound by $`\eta^2`$ and apply (7) to obtain (2). For larger deficits enlarge the constant in the reverse estimate using bounded diameter.

As a test with an open zero-pressure set take $`0<a_0<a_1<1`$ and a smooth probability density $`\rho`$ positive on $`(a_0,a_1)`$, zero outside. Set
$$
             s(n)=\int\max(r,|n_d|)\rho(r)\,dr .
$$
This is a smooth positive support, since each integrand extends as the maximum of $`r|x|`$ and $`|x_d|`$. It is linear on the two caps $`|n_d|\ge a_1`$, in the sense of the corresponding homogeneous extension. On $`|n_d|<a_1`$ one has $`S>0`$, since for $`x=n_d`$ its transverse term $`s-xs'`$ is positive and $`s''\ge0`$. A smooth strictly curved reference with area density $`D(x)=s(x)^{-(m+2)}`$ is given directly by
$$
 r_*(x)^m=m(1-x^2)^{-m/2}\int_x^1 t(1-t^2)^{m/2-1}D(t)\,dt,\quad
 h(0)=r_*(0),\quad h'(0)=0,\quad h''(x)=-r_*'(x)/x .
$$
Use even extension from $`x\ge0`$. Smoothness at $`x=1`$ follows by substituting $`1-t^2=(1-x^2)v`$ in the integral. The expression is even and smooth at zero, so the quotient defining $`h''`$ is smooth. Then $`h-xh'=r_*`$, $`r_*+(1-x^2)h''=D/r_*^{m-1}>0`$ by differentiation. Since $`D`$ is nonincreasing on $`[0,1]`$, $`r_*^m\le D`$ there, so $`h''\ge0`$, $`h>0`$. The two displayed radii give the asserted area density. The body cannot be an ellipsoid because its $`s`$ has open linear pieces whereas that of an ellipsoid is strictly curved. With $`K_0=M_0`$, Schneider's Theorem 1 for elliptic type gives the initial global uniqueness. Both pressure-free caps have $`S=0`$, so (1) applies despite the absence of a trace margin. Nearby walls may be arbitrary and asymmetric. With $`s(x)=(1+x^4)^{1/4}`$ instead, $`s-xs'>0,\ s''\ge0`$ throughout, giving a nonellipsoid with strictly positive trace and the same direct construction. Nonellipsoidality in the latter case follows since $`s^2`$ is not the restriction of a quadratic form.

The conclusion also applies when $`K_0`$ strictly contains $`M_0`$ but their supports agree wherever $`T>0`$ in the elliptic-type case. To see global uniqueness in this example, let $`C`$ have support $`s`$. By mixed volume symmetry, $`dV(C,L,M_0[m-1])=\int h_L DT/m\le \int hDT/m=dV(C,M_0[m])`$. Here $`dV`$ denotes dimension times mixed volume, and $`L\subseteq K_0`$. Alexandrov–Fenchel log concavity of $`V(C,L[j],M_0[m-j])`$ now gives $`\int s\,dS_L\le\int sD`$, for the full area measure $`S_L`$. For $`f_L^{\rm nor}`$ its a.c. density, the normal formula and the tangent bound for $`x^\alpha`$ at $`D`$ imply $`\Omega(L)\le\Omega(M_0)`$, with equality only if $`S_L=D\,d\omega`$ including the singular part since $`s>0`$. By Minkowski uniqueness $`L`$ then differs by a translation. The positive-pressure normals span and balance, since $`DT`$ is positive on a nonempty open set and $`\int nDT=0`$ by (4). Containment excludes a nonzero translation. For example take the convex hull of $`M_0`$ and an additional point just beyond the boundary at a normal in the interior of a linear cap. Strict support slack on the compact closure of $`\{T>0\}`$ at that boundary point allows the enlargement.

## 7. Scope and provenance

The comparison proves openness and stability around globally unique smooth references satisfying (1). Failure of the force test alone is visible on the two caps, where nonzero test functions annihilate it. Their sign needs the second variation. Neither positive a.e. curvature nor $`C^1`$ of an unknown optimizer was assumed sufficient for the reference hypothesis. Disconnected global competitors in other containers, sign in non-graph free regions with indefinite $`S`$, and pressure measures singular on the sphere remain outside this proof.

Classical background consists of Alexandrov differentiability of convex functions, the area formula, compactness and upper semicontinuity for generalized affine area, mixed volumes, Alexandrov–Fenchel and Minkowski uniqueness. [Schneider, Theorem 1 and equation (3)](https://home.mathematik.uni-freiburg.de/rschnei/Aff.surf.ell.type.pdf) gives the elliptic-type criterion in the self-contained-wall case and the normal formula. [Sheng, Trudinger and Wang, equations (1.1)–(1.4)](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf) give the graph convention and the regularity setting. Theorem 1.1 there assumes $`m=2`$. [Giladi, Huang, Schütt and Werner, v2, Lemma 3.2 and Theorem 3.5](https://arxiv.org/pdf/1908.07897v2) give existence and size estimates in their $`L_p`$ problem. No higher-dimensional uniqueness premise is taken from those results.

The shear estimate follows Rigidity H1–4, the opposite-order translations and line restrictions follow Origins O8–12 and Lines I1–4, and the smooth mixing construction extends Variable V3–14. FourWall gives the round negative-Hessian comparison. Hessian and Projection motivate the singular-mass checks, Elliptic gives the smooth trace variation, Criterion gives the global mixed-volume example, and Sections supplies the cap scaling. The needed steps are included above. The new comparison uses the full reference Hessian in (17), tests only the force kernel in (1), and retains the graph or mixed-determinant sign there.

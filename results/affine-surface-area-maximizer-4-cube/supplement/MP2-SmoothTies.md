# Note MP2. Reducing arbitrary ties to smooth volume perturbations with a common source

## 1. Statements

Put $`m=d-1\ge2,\ \beta=1/(m+2),\ \alpha=1-\beta,\ b=m\beta,\ k=db`$. Use generalized affine area $`\Omega(L)=\int_{\partial L}\kappa_L^\beta\,dS`$ with a.e. generalized curvature and zero value on thin compact convex sets. Let $`K`$ be a compact convex body with interior, $`A=\max_{L\subseteq K}\Omega(L)>0`$, and fix a larger closed ball $`B_*`$ with $`K\subset\operatorname{int}B_*`$. Use nonempty compact convex competitors. Stationarity means the first-order Hausdorff condition (1) of [MP1](MP1-MountainPass.md).

Fix **any** smooth convex function $`a\ge0`$ on $`\mathbb R^d`$ vanishing precisely on $`K`$. For example take a summable positive weighted sum of $`\chi(n_i\cdot x-h_K(n_i))`$ for dense unit directions $`n_i`$, with $`\chi=0`$ on the negative half-line and $`\chi''(t)=e^{-1/t}`$ for $`t>0`$. All derivatives converge locally uniformly.

For a unit vector $`n`$, numbers $`b_0<s`$ and fixed $`T_*>0`$ use the smooth functions
$$
  g_-(x)=\chi(n\cdot x-b_0),\qquad
  g_+(x)=\chi(n\cdot x-s),\qquad g_\theta=\theta g_+-g_-
                        \quad(0\le\theta\le T_*).
$$
Consider
$$
      J_j(L)=\Omega(L)+\int_L f_j,\qquad
      f_j=-j a+\epsilon_j g_{\theta_j},\qquad \epsilon_j>0,\quad\epsilon_j\to0,
                                                                            \tag{1}
$$
maximized over subsets of $`B_*`$ with $`j\to\infty`$. All limits are Hausdorff unless otherwise indicated.

**M4.** There are distinct global maximizers of $`\Omega`$ in $`K`$ if and only if for some such choice of $`n,b_0,s,T_*`$ and parameters, the functionals (1) have two global maximizers $`M_j^-,M_j^+`$ separated by a fixed positive Hausdorff distance along a sequence tending to infinity. In the forward implication one may use all sufficiently large integers $`j`$, with
$$
             h_{M_j^-}(n)\le s-\delta<s+\delta\le h_{M_j^+}(n)
$$
for some $`\delta>0`$. For sufficiently large indices both bodies are smooth with positive curvature, solving the same equation
$$
      \alpha T_j(w)=-f_j(X_j(w)),\quad
      T_j=\operatorname{tr}\big(B_j^{-1}H((\det B_j)^{-\beta})\big),\quad
      H(h)=\nabla_S^2 h+hI,\quad B_j=H(h_j),                                \tag{2}
$$
where $`h_j`$ is the corresponding support and $`X_j(w)`$ its support point at unit normal $`w`$.

**M5.** In this forward construction there is a third smooth positively curved solution $`L_j`$ of (2) for the *same* $`f_j`$, stationary for $`J_j`$ and not a local maximum. Its value $`c_j`$ obeys
$$
                2^{1-k}A+c_* \le c_j\le A-c_*\epsilon_j                       \tag{3}
$$
with some $`c_*>0`$ for all large $`j`$. Along any subsequence with $`M_j^\pm\to M^\pm`$, the two limits are distinct global maximizers in $`K`$, and $`c_j`$ tends to the path value $`c_\Omega(M^-,M^+)`$ of MP1 in the original wall $`K`$. This limit is allowed to equal $`A`$.

More generally for (1), every sequence of stationary bodies for $`J_j`$ in $`B_*`$ with $`J_j`$ bounded below by a fixed positive number consists eventually of interior smooth solutions of (2). Any limit $`L`$ is stationary for $`\Omega`$ in $`K`$. Along this convergence both $`J_j`$ and the affine areas tend to $`\Omega(L)`$, and the signed pressures $`\alpha(\det B_j)T_j\,d\omega`$ converge weakly to the nonnegative pressure $`\lambda_L`$ of [AF3, F7](AF3-FlowStationarity.md).

**M6.** On a subsequence $`L_j\to L`$ of the third solutions choose an interior origin $`o`$ of $`L`$. Take any $`\delta_j>0`$ tending to zero with $`L_j\subseteq o+(1+\delta_j)(K-o)`$. Use gauges $`p_j`$ of $`L_j-o`$ on the unit sphere, $`A_j=H(p_j)`$, and put
$$
 d\nu_j=p_j^{-m}(\det A_j)^\beta\,d\omega,\quad
 X=o+z/p_j(z),\qquad P_j(z)=j a(X).
$$
There exist $`u_j\in H^2(\mathbb S^m)`$ with $`\|u_j\|_{L^2(d\omega)}=1`$ and $`{\cal Q}_{J_j,p_j}(u_j)\ge0`$ as in MP1 (4). With $`v_j=u_j/p_j`$, we have
$$
 \int\!\left[\|A_j^{-1/2}H(u_j)A_j^{-1/2}\|_{\rm F}^2
             +\langle A_j^{-1}\nabla v_j,\nabla v_j\rangle\right]\,d\nu_j
         +\delta_j^{-1}\int P_j u_j^2\,d\omega
      \ \le C\left(\int u_j^2\,d\nu_j+\epsilon_j\right)\le C'.               \tag{4}
$$
Here $`{\rm F}`$ denotes Frobenius norm. Constants may depend on the fixed data and limiting inball, independently of $`j`$. No uniform lower eigenvalue bound on $`A_j`$, or nonvanishing limit of the directions, is asserted.

Thus smooth stability for these perturbations could rule out ties even within connected families. Existence of an unstable direction by itself does not imply a tie. These results are a reduction, without a general uniqueness conclusion.

## 2. Selecting a separated pair

Write $`A_j^0=\max_{L\subseteq B_*}[\Omega(L)-j\int_L a]`$. Upper semicontinuity and compactness give existence. We have $`A_j^0\downarrow A`$. Indeed any sequence with values at least a fixed positive constant has $`\int_L a\to0`$ by the area bound. Every limit has interior by upper semicontinuity, hence lies in $`K`$ by continuity of the integral and the zero set of $`a`$. Apply this to maximizing bodies and compare with $`A`$. The same compactness argument for (1) shows every limit of maximizing bodies is a global maximizer in $`K`$, uniformly for bounded $`\theta_j`$, by comparison with an optimizer in $`K`$. Thus the existence of separated pairs implies distinct maximizers in $`K`$.

Conversely, start with two distinct maximizers $`X^-,X^+`$. Pick $`n`$ with $`b_0=h_{X^-}(n)<h_{X^+}(n)`$, and $`s`$ strictly between. Choose $`T_*>0`$ with $`\int_{X^+}g_{T_*}>0`$. Choose $`\epsilon_j\downarrow0`$ with $`A_j^0-A=o(\epsilon_j)`$, for instance $`\sqrt{A_j^0-A}+1/j`$.

Now vary $`\theta`$ in $`[0,T_*]`$ and take the two maxima of (1) in the closed classes $`h_L(n)\le s`$ and $`h_L(n)\ge s`$. Both depend continuously on $`\theta`$ since all slopes are uniformly bounded. The first is between $`A`$ and $`A_j^0`$, since $`X^-`$ incurs no penalty and $`g_+`$ vanishes on the whole class. On the compact family with $`\Omega(L)\ge A/2`$ and $`h_L(n)\ge s`$, the integral of $`g_-`$ has a positive minimum. Each member has interior meeting $`n\cdot x>b_0`$. Thus at $`\theta=0`$ the second maximum is below $`A`$ for large $`j`$, while at $`\theta=T_*`$ it exceeds $`A_j^0`$ by comparison with $`X^+`$. Choose $`\theta_j`$ giving equal maxima. These are then both global. Uniformly on the separating set $`h_L(n)=s`$, the value is at most $`A-c\epsilon_j`$ for some $`c>0`$. The same holds for $`|h_L(n)-s|\le\delta`$ with sufficiently small fixed $`\delta>0`$, by compactness, continuity of both volume integrals and vanishing of the positive one on the separating set. Bodies of area below $`A/2`$ obey the bound directly. This proves the claimed support separation.

## 3. Convergence of stationary bodies and their pressures

Use (1) with arbitrary allowed parameters, and suppose $`Y_j`$ is stationary for $`J_j`$ in $`B_*`$, with $`J_j(Y_j)\ge c_0>0`$. The compactness argument of §2 gives interior limits in $`K`$, so eventually $`Y_j\subset\operatorname{int}B_*`$. By MP1 M3 these bodies are smooth positively curved and satisfy (2). In particular this proves the remaining assertion of M4, since a global maximizer with positive value is stationary.

Pass to any subsequence $`Y_j\to Y`$. Choose $`o\in\operatorname{int}Y`$ and translate the origin to $`o`$ in support and gauge calculations, retaining the original physical coordinates in $`a,f_j,g_\theta`$. We have fixed ball bounds on $`Y_j-o`$. By (2), $`T_j\ge-C\epsilon_j`$, so $`Y\in{\cal S}`$ by [AF1, F2](AF1-AffineFlow.md). Here $`{\cal S}`$ denotes the class with concave arrival time under inward affine normal flow. Put
$$
           d\lambda_j=\alpha(\det B_j)T_j\,d\omega .
$$
The negative part has mass $`O(\epsilon_j)`$ by the ordinary area bound. The identity $`\int h_{Y_j-o}\,d\lambda_j=k\Omega(Y_j)`$ by smooth support variation under scaling, together with the common inball, bounds the positive part. Lift $`\lambda_j`$ to $`\gamma_j`$ at its unique incident pairs $`(w,x)`$ with $`x`$ relative to $`o`$. Any weak subsequential limit $`\gamma`$ is nonnegative, has marginal the corresponding limit $`\lambda`$, and is carried by incident pairs for $`Y-o`$. It is also carried by $`o+x\in\partial K`$: on compact subsets of $`\operatorname{int}K`$ the density in (2) relative to ordinary area is $`O(\epsilon_j)`$, and $`Y\subseteq K`$.

For every gauge $`Q`$ at this origin the smooth gauge inequality gives
$$
           {\cal I}_{Y_j-o}(Q)\le
                      -\int h_{Y_j-o}(w)(Q(x)-1)\,d\gamma_j(w,x) .          \tag{5}
$$
Here $`{\cal I}`$ is AF3 (3). The proof in [AF2, §2](AF2-FlowPressure.md) uses no pressure sign for this step: the matrix tangent coefficient at the positive gauge Hessian is positive definite, and the smooth first variation converts the integrated linear term including the full test Hessian to the right side. Applying (5) at the midpoint and using the first estimate in AF3 (6), with absorption of the area-density gap as there, gives
$$
         \Omega(Y)-\Omega(Y_j)\le
                  -\int h_{Y_j-o}(w)(Q(x)-1)\,d\gamma_j+C d_H(Y_j,Y)^2
$$
for $`Q`$ the gauge of $`Y-o`$. The weight error is bounded by the squared distance times a bounded mass as in AF3 §2. The signed integral tends to zero by the mass bound and uniform gauge convergence. This and upper semicontinuity prove convergence of areas.

The radial measures now converge weakly by [RD1, §2](RD1-RadialDeterminant.md), so (5) passes to the limit for every $`Q`$. Applying the midpoint bound again with this nonnegative limit lift gives
$$
                \Omega(V)-\Omega(Y)\le
                    \lambda(h_V-h_Y)+C d_H(V,Y)^2
$$
for all nearby $`V`$, since $`h_{V-o}(w)\ge h_{Y-o}(w)/Q(x)`$ for its gauge $`Q`$ and incident pairs. Taking $`V=W(h_Y+t\phi)`$ for both signs of small $`t`$, using $`h_V\le h_Y+t\phi`$, positivity and AF3 (1), proves $`\lambda=\lambda_Y`$. Thus $`\gamma`$ is an admissible lift for AF3 (4). By [AF4, F10](AF4-RegularContacts.md), at almost every such pair $`o+x`$ is regular for $`Y`$, using $`Y`$ itself as wall. Since $`o+x\in\partial K`$, any supporting normal of $`K`$ there must equal $`w`$. This proves $`h_Y=h_K`$ at $`\lambda_Y`$-almost every normal, which gives stationarity in $`K`$ by AF3. Uniqueness of the marginal identifies the pressure limit on the original convergent subsequence.

Choose $`\delta_j\downarrow0`$ or any positive $`\delta_j\to0`$ with $`Y_j\subseteq o+(1+\delta_j)(K-o)`$. Such choices exist by convergence and the inball. On $`Y_j`$, convexity and vanishing of $`a`$ at $`o+(x-o)/(1+\delta_j)`$ give
$$
         \nabla a(x)\cdot(x-o)\ge\frac{1+\delta_j}{\delta_j}a(x).           \tag{6}
$$
The divergence theorem applied to $`j a(x)(x-o)`$ gives $`j\int_{Y_j} a\le C\delta_j`$, since $`\int_{\partial Y_j} j a\,h_{Y_j-o}(w)\,dS`$ is bounded by (2), the pressure bound and the ordinary area bound. Hence $`J_j(Y_j)\to\Omega(Y)`$.

## 4. Obtaining the third solution

Take the separated maximizing pair of §2. Let $`c_j=c_{J_j}(M_j^-,M_j^+)`$ as in MP1. Every path crosses the separating set, so $`c_j\le A-c\epsilon_j`$. We claim that along any subsequence $`M_j^\pm\to M^\pm`$,
$$
                         c_j\to c_\Omega(M^-,M^+).
$$
Here the limit on the right is formed inside $`K`$.

To see the lower bound, contract each endpoint about a fixed interior point of its own limit by a factor tending to one so that the contracted body lies inside $`K`$. For example use containment in small dilations of the limit about that point. During each contraction the body stays in the initial body for large $`j`$, so its nonnegative penalty integral cannot increase. The area loss tends uniformly to zero by homogeneity and the remaining perturbation is uniformly $`O(\epsilon_j)`$. Join each contracted endpoint to its own limit by MP1 (5) for unperturbed area inside $`K`$. These extra paths keep $`J_j\ge A-o(1)`$ since endpoint areas converge to $`A`$. Between the limits use paths in $`K`$ approaching the original path value, where $`J_j`$ differs from area by $`O(\epsilon_j)`$. This proves the lower limit claim.

For the upper bound pass to a subsequence realizing the upper limit. It is positive by MP1 (7) and the lower bound. Take images of paths joining the two endpoints with infima within $`1/j`$ of $`c_j`$. These are compact connected sets in the compact metric space of convex subsets of $`B_*`$. By compactness of the hyperspace take a Hausdorff limit of these images as sets. It is connected, contains $`M^\pm`$, and each member is a body in $`K`$ with area at least the upper limit, by the positive-level compactness argument of §2 and upper semicontinuity. The connected-set comparison in MP1 §3 now gives the upper bound.

Both limits are optimizing bodies of the original wall. The strict improvement of MP1 (7) gives $`c_\Omega(M^-,M^+)>2^{1-k}A`$, independently of whether it is below $`A`$. By subsequence compactness this gives the lower bound of (3) for some uniform $`c_*>0`$ after also reducing the upper-bound constant. MP1 M1 yields a stationary $`L_j`$ at this positive level which is not a local maximum. Section 3 applies and proves M5.

## 5. The unstable directions

Work along the subsequence of M6. For each large $`j`$ use the nonzero $`H^2`$ direction in MP1 M3, normalizing in ordinary $`L^2`$. The ball bounds at the chosen origin give uniform upper and positive lower bounds for $`p_j`$. The measures $`\nu_j`$ have uniformly bounded densities. To see this, run affine normal flow from $`L_j`$. At time zero $`T_j\ge-C\epsilon_j`$, and the minimum of $`T`$ does not decrease by AF1 (2). Thus $`e^{C\beta\epsilon_j t}`$ times the speed is nondecreasing. Integrating the support displacement on a common positive time interval, available by the common inball, bounds the speed $`\kappa^\beta`$ uniformly at time zero. Multiply by the bounded ordinary radial area Jacobian as in AF3 §3. These bounds require no uniform lower bound on $`\kappa`$.

Write $`p=p_j,\ A_p=H(p),\ u=u_j,\ v=u/p,\ C_u=A_p^{-1/2}H(u)A_p^{-1/2}`$. In MP1 (4) the negative matrix terms control a positive multiple of $`\|C_u\|_{\rm F}^2`$, since $`(\operatorname{tr}C_u)^2\le m\|C_u\|_{\rm F}^2`$ and $`m\beta<1`$. Absorb the mixed term by Young's inequality. In the volume term use (6) and the uniform smooth bounds on $`g_{\theta_j}`$. Nonnegativity of the second variation yields
$$
     \int\|C_u\|_{\rm F}^2\,d\nu_j
            +\frac1{\delta_j}\int P_j u^2\,d\omega
                  \le C\left(\int u^2\,d\nu_j+\epsilon_j\right).
$$
To see the gradient contribution, test the vanishing first variation with $`p v^2`$. For smooth $`u`$,
$$
 H(pv^2)=2v H(u)-v^2 A_p+2p\,\nabla v\otimes\nabla v .
$$
Thus
$$
  2\beta\int p\langle A_p^{-1}\nabla v,\nabla v\rangle\,d\nu_j
    +\int p^{-d}(P_j-\epsilon_j g_{\theta_j}(X))v^2\,d\omega
    =\int[(m+b)v^2-2\beta v\operatorname{tr}C_u]\,d\nu_j .
$$
This passes to $`H^2`$ by smooth approximation at each fixed $`j`$, since every term is quadratic with smooth bounded coefficients for that $`j`$. Use Cauchy-Schwarz, the matrix estimate and $`P_j\ge0`$. This proves (4).

## 6. Checks and limits

A positive volume reward only above the intermediate height would not alone force a loss on the separating set. The negative term in $`g_\theta`$ already acts below that height, and compactness supplies a uniform volume cost for all bodies of sufficiently high area there. This uses no noncontainment hypothesis on the initial optimizers. The scale of $`\epsilon_j`$ must dominate the excess of the unperturbed penalized maximum for the forward construction as written. The equality of the maximum values for (1) is exact for each sufficiently large $`j`$, whereas their limits concern $`\Omega`$ in $`K`$. The third body can have a limit at the top level, and the smooth functions $`f_j`$ can be very steep outside $`K`$. No unconditional presence of a tie is asserted.

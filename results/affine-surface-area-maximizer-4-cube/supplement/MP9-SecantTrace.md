# Note MP9. Pressure traces of near-tangent competitors and local stability at rough bodies

## 1. Statements

Put $`m=d-1\ge2,\ \beta=1/(d+1)`$. Use ordinary spherical area $`d\omega`$, generalized affine area $`\Omega(M)=\int_{\partial M}\kappa_M^\beta\,dS`$, zero for thin compact convex sets, and compact convex bodies with interior for all walls. As in [AF3, F7–9](AF3-FlowStationarity.md), $`\mathcal S`$ consists of bodies with interior stationary in themselves, equivalently those with concave arrival time under inward affine normal flow. Let $`h_M`$ be the support function and $`\lambda_M`$ the nonnegative support pressure of $`\Omega`$, with normalization $`\lambda_M(h_M)=\frac{d(d-1)}{d+1}\Omega(M)`$. Stationarity in $`K`$ means $`M\in\mathcal S,\ M\subseteq K`$ and $`h_M=h_K`$ on $`\operatorname{supp}\lambda_M`$. All global optimizers in $`K`$ are stationary therein.

Use $`r\mathbb B\subseteq M,N\subseteq R\mathbb B,\ 0<r<R`$, with $`M\in\mathcal S`$, $`N`$ arbitrary. The origin may be chosen by a common translation. Write
$$
 \begin{split}
 \Delta&=|M\triangle N|,\quad a=d_H(M,N),\quad
 E(M,N)=\Omega(N)-\Omega(M)-\lambda_M(h_N-h_M),\\
 H(p)&=\nabla_S^2p+pI,\quad A=H(p)_{\rm ac},\quad F=(\det A)^\beta,\quad
 w=p^{-m},\quad d\nu=wF\,d\omega,\quad y=\nabla_{\mathbb R^d}P .
 \end{split}
$$
Here $`P,Q`$ are the homogeneous gauges of $`M,N`$ and $`p,q`$ their spherical restrictions. Use $`\Theta_m(a)=a^m`$ for $`m>2,\ \Theta_2(a)=a^2/(1+\log^+(1/a))^2`$ for $`a>0,\ \Theta_m(0)=0`$, and the usual spherical difference seminorm $`[\,\cdot\,]_s`$ in [MP3 (4)](MP3-CompactDirections.md), $`0<s<\beta`$.

**M25.** With constants depending only on $`m,r,R,s`$,
$$
 E(M,N)\le C\Delta^2-c\left[
        \Theta_m(a)+\|q-p\|_2^2+[q-p]_s^2+
                    \int |h_N-h_M|^2\,d\lambda_M\right].                    \tag{1}
$$
Consider sequences of such pairs $`M_i,N_i`$ with $`M_i\to M`$, and $`t_i>0,\ t_i\to0`$, satisfying
$$
                 \Delta_i=O(t_i),\qquad E(M_i,N_i)\ge-O(t_i^2).              \tag{2}
$$
Then $`u_i=(q_i-p_i)/t_i`$ are precompact in ordinary $`L^2(d\omega)`$. On every subsequence on which $`u_i\to u`$ in this space,
$$
               \frac{h_{N_i}-h_{M_i}}{t_i}\,\lambda_{M_i}
                           \rightharpoonup T_u\,\lambda_M                    \tag{3}
$$
weakly against continuous functions, for a uniquely determined $`T_u\in L^2(\lambda_M)`$ depending only on $`M,u`$ and the given origin. No choice of a pointwise representative of $`u`$ on a set charged by pressure is needed.

Specifically $`u`$ admits the fields $`V,C`$ with (3), (6), (7) of [MP4, §2](MP4-LimitDirection.md), omitting its unit norm requirement. Let $`\mathcal T_M(u,\Psi)`$ be the right side of MP4 (4) after the equality sign, for smooth ambient $`\Psi`$. Let $`\mathcal Q_M(u)`$ be the integral on the left of MP4 (5). Then
$$
 \int \Psi(n/h_M(n))T_u(n)\,d\lambda_M(n)=\mathcal T_M(u,\Psi),\qquad
 \limsup_i\frac{E(M_i,N_i)}{t_i^2}
       \le \tfrac12\mathcal Q_M(u)-\int \frac{|T_u|^2}{h_M}\,d\lambda_M.        \tag{4}
$$
The limsup applies on the specified subsequence.

**M26.** For smooth positively curved $`L_i\in\mathcal S`$ tending to $`M`$ with interior, write $`x_i(n)`$ for their support points. The vector measures $`x_i(n)\,d\lambda_{L_i}(n)`$ converge weakly to a common $`\bar x_M(n)\,d\lambda_M(n)`$ independent of the approximating sequence. Thus all weak limits of the incident measures of these smooth approximants have the same conditional barycenter. This does not claim uniqueness of the incident measure itself.

In M25 take two competitor sequences $`N_i,N_i'`$ at the same $`M_i,t_i`$, both satisfying (2), and suppose
$$
                   u_i-u_i'\longrightarrow
           -\nabla P(z)\cdot(L z+p(z)c)\quad\text{in }L^2(d\omega)             \tag{5}
$$
for a fixed matrix $`L`$ and vector $`c`$. Then
$$
           \frac{h_{N_i}-h_{N_i'}}{t_i}\lambda_{M_i}
                     \rightharpoonup \big(n\cdot(L\bar x_M(n)+c)\big)
                                             \lambda_M .                    \tag{6}
$$
For strictly convex $`M`$ use the unique support point for $`\bar x_M`$.

**M27.** Suppose $`M\in\mathcal S`$ fails the nonzero direction test in MP4 §2 at some interior origin, now placed at zero. Then for some $`c,\epsilon>0`$, if $`M'\in\mathcal S`$ and $`N`$ are both within $`\epsilon`$ of $`M`$ and
$$
                 h_N\le h_{M'}\quad\text{on }\operatorname{supp}\lambda_{M'},
$$
then with all pair notation taken for $`M',N`$,
$$
 \Omega(M')-\Omega(N)\ge c\left[\Delta^2+\Theta_m(a)+\|q-p\|_2^2+[q-p]_s^2
                                +\lambda_{M'}(h_{M'}-h_N)\right].             \tag{7}
$$
The constants may depend on $`M`$, the origin and $`s`$. This gives local stability against every enclosed rival when $`M'`$ is stationary in its wall. If $`M`$ is the unique optimizer in a given wall, the same test failure implies uniqueness throughout a Hausdorff neighborhood of that wall, with (7) for sufficiently near rivals. We do not assume failure of the test for all rough optimizers.

## 2. Estimates before passage to a limit

First take smooth positively curved $`M,N`$, with $`M\in\mathcal S`$. In this section $`v=q-p,\ C_v=A^{-1/2}H(v)A^{-1/2}`$ and
$$
                   I(v)=\int F\min(|C_v|^2,|C_v|)\,d\omega ,
$$
using the Frobenius norm. Set $`F_q=(\det H(q))^\beta`$. The smooth first variation $`\mathscr L_p`$ in the gauge is given by [MP3 (6)](MP3-CompactDirections.md) and [WD2 (3)](WD2-PressureMoments.md),
$$
 \mathscr L_p(v)=\int(\beta\operatorname{tr}C_v-mv/p)\,d\nu
       =-\int\tau p^{-d-1}v\,d\omega=-\int h_M(n)v(x(n))\,d\lambda_M(n),
                                                                            \tag{8}
$$
where the evaluation at a support point uses the degree-one extension, and $`\tau\ge0`$ is the support pressure density relative to ordinary surface area at the radial point. Indeed in normal coordinates it is $`\alpha\operatorname{tr}(B^{-1}H((\det B)^{-\beta}))`$, $`\alpha=1-\beta,\ B=H(h_M)`$. Since $`x/Q(x)\in N`$, the nonnegative function
$$
         e(n)=h_N(n)-h_M(n)+h_M(n)v(x(n))
                        \ge h_M(n)\,v(x(n))^2/Q(x(n))                         \tag{9}
$$
has integral $`\lambda_M(h_N-h_M)-\mathscr L_p(v)`$.

Write $`\mathcal R=F(1+\beta\operatorname{tr}C_v)-F_q`$. The exact expansion and the tangent bounds of [MP5, §3](MP5-VolumeMoments.md) give
$$
\begin{split}
 E(M,N)+\int e\,d\lambda_M
     &=\int\left[-w\mathcal R+(q^{-m}-w+m p^{-m-1}v)F+
                                      (q^{-m}-w)(F_q-F)\right]\,d\omega\\
     &\le C\|v\|_2^2-c\int\mathcal R\,d\omega ,\\
 \int\mathcal R\,d\omega&\ge c\left[I(v)+
                           \int(\sqrt{F_q}-\sqrt F)^2\,d\omega\right].        \tag{10}
\end{split}
$$
Here $`a`$ is sufficiently small, hence so is $`\|v\|_\infty`$, and the inequality uses $`F\le C`$ from MP3. The second line of (10) retains the loss before bounding the first derivative in WD2 (4). In particular no common wall or contact sign is needed. By MP5 (10), [RD2 (14)](RD2-InverseDensity.md) and WD2 §2,
$$
 [v]_s^2+\Theta_m(a)+
 \int\left[F\big(\langle A^{-1}\nabla v,\nabla v\rangle+
                   v^2\operatorname{tr}A^{-1}\big)+\tau v^2\right]\,d\omega
      \le C_s\left(\|v\|_2^2+I(v)\right).                                    \tag{11}
$$
Indeed the gradient and inverse terms come from MP3 (7) with shifted denominators, keeping the nonnegative $`\tau`$ term as well. The matrix cost there is bounded using
$`\int F|v||C_v|\le C\|v\|_2\sqrt{I(v)}+\|v\|_\infty I(v)`$
by splitting at $`|C_v|=1`$. These are precisely the finite-change estimates in MP5 §3, and RD2 uses also the uniform Lipschitz bound on $`v/p`$.

By (9) and the uniform boundedness of $`e`$ one has $`|h_N-h_M|^2\le C e`$. Use (11) in (10), retaining fixed small multiples of the losses in (10). For any $`\eta>0`$, MP5 (11) gives
$$
           \|v\|_2^2\le\eta[v]_s^2+C_\eta\Delta^2 ,
$$
using $`\|v\|_1\asymp\Delta`$ by radial integration. Choosing $`\eta`$ small proves (1), with extra negative multiples of $`\int\mathcal R,\ \int e\,d\lambda_M`$ and of the integral in (11) still available in this smooth nearby case. For distant pairs use compactness, since $`\Delta`$ then has a positive lower bound and all terms in (1) are uniformly bounded, including the fractional term by the Lipschitz bound.

For general $`M`$, approximate by its inward affine normal flow at times decreasing to zero, with smooth positive curvature, still in $`\mathcal S`$, using [AF1, F2](AF1-AffineFlow.md) and AF3. Areas converge and pressures converge weakly. For $`N`$ use the smooth positive-curvature gauge approximation of MP5 §3, with convergence of areas. Uniform convergence of supports, gauges and lower semicontinuity of the fractional seminorm give (1), allowing slightly relaxed fixed ball bounds on the approximants.

For sequences satisfying (2) we may now work with smooth positively curved pairs. For each index make the preceding approximation with errors $`o(t_i^2)`$ in Hausdorff distance, areas, gauges, volumes of symmetric differences from the originals and pressure in the bounded-Lipschitz dual norm. This is possible by weak convergence on the compact sphere with bounded mass, using compactness of the bounded Lipschitz test ball in the uniform norm. The supports are uniformly bounded and Lipschitz. Thus the change in $`E`$ is $`o(t_i^2)`$, and in $`u_i`$ it is $`o(t_i)`$ uniformly. Testing (3) on Lipschitz functions gives the same limits, hence also for continuous functions by the total variation bound from (1)–(2).

## 3. Compactness and the pressure trace

By (1) the functions $`u_i`$ are bounded in $`L^2`$ and in fractional order $`s`$ for each fixed $`0<s<\beta`$. The cell estimate MP5 (11) gives precompactness in $`L^2`$ by approximation by the finite-dimensional projections. Write $`v_i=t_i u_i`$, $`h_i=h_{M_i}`$, $`\lambda_i=\lambda_{M_i}`$, $`x_i=x_{M_i}`$, and use indices $`i`$ for (8)–(11). We have $`a_i\to0`$ by (1). From the retained losses,
$$
   \int\mathcal R_i\,d\omega+\int e_i\,d\lambda_i\le C t_i^2,\qquad
   \int F_i\big(\langle A_i^{-1}\nabla u_i,\nabla u_i\rangle+
                   u_i^2\operatorname{tr} A_i^{-1}\big)\,d\omega\le C .      \tag{12}
$$
Take any subsequence with $`u_i\to u`$ strongly in $`L^2`$. The measures in (3) have bounded total variation. On passing further take a weak limit, also the limit of $`b_i\,d\lambda_i`$ where $`b_i=-h_i u_i(x_i)`$, by (9) and (12). This limit has the form $`T\,d\lambda_M`$ with
$$
   \liminf_i \int e_i/t_i^2\,d\lambda_i
   \ \ge\ \liminf_i\int\frac{b_i^2}{h_i Q_i(x_i)}\,d\lambda_i
   \ \ge\ \int T^2/h_M\,d\lambda_M .                                         \tag{13}
$$
Indeed $`Q_i(x_i)\to1`$ uniformly. For any continuous $`\phi`$, bound the middle integral below by
$`\int(2\phi b_i-\phi^2 h_i Q_i(x_i))\,d\lambda_i`$.
Take the supremum in the limit to get the claimed $`L^2`$ representation and bound, by density of continuous functions and Hilbert space duality.

The limit $`M`$ lies in $`\mathcal S`$ and $`\Omega(M_i)\to\Omega(M)`$ by AF3. Use MP4 §4 for the smooth $`M_i`$, with nonnegative $`\tau_i`$. After further extraction,
$$
 A_i\to A,\quad y_i\to y\quad\text{a.e.},\qquad
 \sqrt{F_i}\,A_i\rightharpoonup\sqrt F\,A\quad\text{in }L^2,\qquad
 \sqrt{F_i}\rightharpoonup\sqrt F,\quad\chi_j(A_i)\rightharpoonup\chi_j(A)
                                                  \quad\text{in }H^1 .
$$
Here $`\chi_j`$ are the matrix cutoffs of MP4, $`F_i\le C`$, and $`A>0`$ a.e. Put
$$
 C_i=A_i^{-1/2}H(u_i)A_i^{-1/2},\qquad C_i^0=C_i{\bf1}_{|C_i|\le t_i^{-1/2}} .
$$
The bound $`I(v_i)\le C t_i^2`$ gives
$$
 \int_{\{|C_i|\le 1/t_i\}} F_i|C_i|^2\,d\omega\le C,\qquad
 \int_{\{|C_i|>1/t_i\}} F_i|C_i|\,d\omega\le C t_i .
$$
Thus
$$
   \sqrt{F_i} C_i^0\rightharpoonup\sqrt F C\quad\text{in }L^2,\qquad
            \int F_i|C_i-C_i^0|\,d\omega=O(\sqrt{t_i})                       \tag{14}
$$
on a subsequence, for some measurable $`C`$.

We detail the change needed for MP4 §5. On the support of $`\chi_j(A_i)`$ and its derivative, $`A_i,A_i^{-1},1/F_i`$ are bounded depending on $`j`$. There $`\nabla u_i`$ is bounded in $`L^2`$ by (12), and the covariant Hessian is a bounded $`L^2`$ part plus a term tending to zero in $`L^1`$, by (14). Thus on buffered coordinate patches $`\chi_j(A_i)\partial_a u_i`$ is bounded in $`W^{1,1}`$, using Cauchy–Schwarz for the derivative of the cutoff times the gradient. Extracting a.e. convergence for these products by local $`L^1`$ compactness, then using that the limiting cutoffs eventually equal one a.e., gives $`\nabla u_i\to V`$ a.e. Further, as in MP4,
$$
   \int_D F_i|\nabla u_i|\,d\omega
         \le C\left(\int_D F_i\operatorname{tr}A_i\,d\omega\right)^{1/2}
         \le C\omega(D)^{1/4},
$$
so $`F_i\nabla u_i\to FV`$ in $`L^1`$. This gives MP4 (6) by passing to the limit in the product derivative, using strong $`L^2`$ convergence of $`u_i`$ against weak convergence of $`\nabla F_i`$. Differentiating $`\chi_j(A_i)b_R(\partial_a u_i)`$ for the scalar truncations of MP4, all terms pass as in MP4 (7), with the part containing $`C_i-C_i^0`$ tending to zero in local $`L^1`$ by (14). In particular the matrix coefficient multiplying $`\sqrt{F_i}C_i^0`$ is bounded and converges a.e. on each fixed cutoff. This proves MP4 (7) for the limit. The integrability in MP4 (3) follows by Fatou and weak lower semicontinuity. By MP4 §2 the fields $`V,C`$ are determined by $`M,u`$.

Now take $`\psi_i(z)=\Psi(y_i(z))`$ for smooth ambient $`\Psi`$. By (8) and the product calculation MP4 (11) and §6,
$$
      \int \Psi(n/h_i(n))\, b_i\,d\lambda_i
       =\mathscr L_{p_i}(u_i\psi_i)
       =\mathcal T_{M_i}(u_i,\Psi).
$$
Here $`u_i\psi_i`$ is extended homogeneously of degree one, using $`\psi_i`$ of degree zero. The right side converges to $`\mathcal T_M(u,\Psi)`$ by the convergences just proved. In detail the matrix term uses (14), the gradient term uses strong $`L^1`$ convergence of $`F_i\nabla u_i`$, and the remaining products use strong convergence of $`u_i`$ in $`L^2`$ and bounded a.e. convergent multipliers against the weak $`L^2`$ limits of $`\sqrt{F_i}A_i,\nabla\sqrt{F_i}`$. This proves the trace formula in (4). Since $`n\mapsto n/h_M(n)`$ is a continuous embedding, even polynomial tests in $`\Psi`$ distinguish all finite measures here. Hence $`T=T_u`$ is uniquely determined and (3) holds along the whole specified subsequence.

We record a linearity observation for use below. For several smooth fields $`u_i`$ over the same $`M_i`$, the compactness and product argument also applies if (12) is replaced by its gradient and inverse part and (14) uses **any** splitting into a bounded weighted square part and a remainder tending to zero in weighted $`L^1`$, assuming strong $`L^2`$ convergence of the fields and bounded fractional norms. In particular it applies to finite linear combinations by combining the splittings. If the combination tends to zero in $`L^2`$, both limiting derivative fields vanish by MP4 (6)–(7), so its tested first variations converge to zero.

## 4. Quadratic upper bound and affine velocities

Use (10) divided by $`t_i^2`$. The weight-only remainder converges to
$`\frac12 m(m+1)\int(u/p)^2\,d\nu`$
by Taylor expansion and strong $`L^2`$ convergence. In the mixed term, write
$`F_{q_i}-F_i=\beta t_i F_i\operatorname{tr}C_i-\mathcal R_i`$.
The term with $`\mathcal R_i`$ is negligible by (12) since $`\|v_i\|_\infty\to0`$. Also
$$
             \int F_i |u_i|\,|C_i-C_i^0|\,d\omega\longrightarrow0 .
$$
On $`|C_i|>1/t_i`$ this follows by bounding with $`C\|v_i\|_\infty`$. On the intervening band use Cauchy–Schwarz with the first bound before (14). The band has $`F_i\,d\omega`$-measure $`O(t_i)`$, so the integral of $`F_i u_i^2`$ there tends to zero by the strong $`L^2`$ convergence and $`F_i\le C`$, first truncating $`u_i^2`$ by a constant. Thus the mixed term tends to
$`-m\beta\int(u/p)\operatorname{tr}C\,d\nu`$
by (14) and uniform Taylor control of the weight difference quotient.

Finally discard the nonpositive determinant contribution on the tail. On $`|C_i|\le t_i^{-1/2}`$ expand at the identity to obtain, globally,
$$
  -\mathcal R_i/t_i^2
   \le \tfrac12 F_i\left[\beta^2(\operatorname{tr}C_i^0)^2-
                           \beta|C_i^0|^2\right]+C\sqrt{t_i}\, F_i|C_i^0|^2 .
$$
The main quadratic form is negative definite by $`m\beta<1`$. Its integral with weight $`w_i`$ is weakly upper semicontinuous in $`\sqrt{F_i}C_i^0`$, using uniform convergence $`w_i\to w`$. Together with (13) this proves (4), starting with any subsequence realizing the limsup.

For M26 take any smooth approximating sequence as there, denoted again $`M_i`$, and set
$$
                  a_i(z)=-\nabla P_i(z)\cdot(Lz+p_i(z)c).
$$
This is the gauge velocity of $`(I+tL)M_i+t c`$. It is uniformly bounded and converges in $`L^2`$ to the right side of (5). The second gauge derivative $`\ddot p_i`$ is bounded below uniformly. Indeed differentiate twice the equation
$$
             p_{i,t}(z)=P_i\big((I+tL)^{-1}(z-t p_{i,t}(z)c)\big).
$$
The Hessian term is nonnegative by convexity, and the argument's second derivative at zero is uniformly bounded by the bounds on $`p_i,a_i,L,c`$. Hence $`\mathscr L_{p_i}(\ddot p_i)\le C`$ by nonnegativity and bounded mass of $`\tau_i\,d\omega`$ in (8). Since the area of this path is $`\det(I+tL)^{m\beta}\Omega(M_i)`$ for small signed $`t`$, its second derivative is bounded. Subtracting the first variation at $`\ddot p_i`$ gives $`\mathcal Q_{M_i}(a_i)\ge-C`$. By the same negative definite matrix term as above, absorbing the mixed term, this implies
$$
                     \int F_i|C_{a_i}|^2\,d\omega\le C .
$$
MP3 M7–8 now give all the other bounds needed for the product argument of §3, here with no matrix remainder.

The exact derivative of the support gives
$$
    \int \Psi(n/h_i(n))\,n\cdot(L x_i(n)+c)\,d\lambda_i
                         =\mathscr L_{p_i}(a_i\psi_i).
$$
The limit is determined only by $`M,L,c,\Psi`$ by §3. Since $`L`$ is arbitrary, this identifies all weak limits of $`n_j(x_i)_k\,d\lambda_i`$. Multiplying by $`n_j`$ and summing in $`j`$ identifies the asserted vector measure. Existence of weak subsequential limits and their representation by a bounded density relative to $`\lambda_M`$ follow from boundedness of $`x_i`$ and weak convergence of $`\lambda_i`$. All limiting incident measures are carried by the closed limiting incidence relation by uniform support convergence. In particular the barycenter is the support point at every singleton face, up to a $`\lambda_M`$-null set.

For (6) approximate both pairs simultaneously with the same smooth reference at each index, as in §2. Use the linearity observation of §3 for $`u_i-u_i'-a_i`$, whose strong $`L^2`$ limit is zero. The two errors from (9) divided by $`t_i`$ tend to zero in $`L^1(\lambda_i)`$. Thus testing the support difference as in §3 gives exactly the affine trace above, proving (6) by subsequential compactness.

## 5. Local gap and checks

Suppose first that $`\Omega(M')-\Omega(N)\ge c\Delta^2`$ cannot be obtained for the nearby pairs in M27. Then there are $`M_i,N_i\to M`$ satisfying its sign condition, $`t_i=\Delta_i>0`$, and $`\Omega(N_i)-\Omega(M_i)\ge-o(t_i^2)`$. By (1),
$$
          -o(t_i^2)\le E(M_i,N_i)\le C t_i^2,\qquad
           0\le\lambda_i(h_i-h_{N_i})\le C' t_i^2 .
$$
Apply M25. The limit $`u`$ on a converging subsequence is nonzero by $`\|u_i\|_1\asymp\Delta_i/t_i=1`$. The trace vanishes by the contact sign and the last bound. Thus (4) gives the zero identity MP4 (4) for all tests and $`\mathcal Q_M(u)\ge0`$. Normalizing the fields yields the forbidden MP4 direction. This proves the claimed $`\Delta^2`$ bound. Taking its convex combination with the estimate from (1), with sufficiently small weight on (1), proves (7). For the wall assertion, the optimal value is continuous by inner and outer homothetic sandwiches at an interior origin. By compactness and upper semicontinuity, all optimizers of approaching walls therefore converge to the unique optimizer of the given wall. Any two would satisfy (7) by stationary contact, proving uniqueness in a neighborhood.

As checks, for $`N_i=M_i+t_i c`$ the trace in (3) is exactly $`n\cdot c`$, and $`E=0`$ by translation invariance and centering. With $`M_i=M,\ N_i=(1+t_i)M`$, the trace is $`h_M`$ and (9) is equality before the limit, because the two support points are on the same ray. In (4) the gauge direction is $`-p`$, so with $`k=d(d-1)/(d+1)`$ the upper bound equals
$`(k(k+1)/2-k)\Omega(M)`$, the actual quadratic coefficient. Dropping the trace correction would lose this equality. These examples also illustrate that M25–26 require no contact sign. M27 uses it essentially. The arguments give no global exclusion of distinct remote maximizers, no sign theorem for all the directions of MP4, and no global $`H^2`$ assertion at a rough reference. Internal analytic argument only.

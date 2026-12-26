# TRANSFER T39 · Differentiation of local information under a missing-volume charge

26 December 2026. We compute both the conditional force and the boundary term for a local projective motion of a charged grand hull. After contraction the angular projection still has the same height coefficient. The estimates here concern the derivative on the list, before pairing against a terminal observation.

## 1. Setting and identities

Take the solid unit ball \(\mathbb B\) in dimension three. Write \(v=4\pi/3,\ \rho=1/(4\pi),\ w=e/(v\,12\pi c_3)\) in the labelled convention, \(d\Lambda=w t^2\,dy\) against ordinary volume, \(d\Lambda_\partial=w t^2\,dS\) against ordinary area on the sphere and \(z=w v t^2\). Use the successful grand law at intensity \(\Lambda\) with count factorials, vertex hull K, weight \(\exp(-at(1-|K|/v))\) and log normalizer F. Complete by an independent Poisson filling of intensity \({\bf1}_K\Lambda\) given the vertices and mark all positions by independent uniforms on \([0,1]\). Denote the lift by X and its marked counting measure by N. Put
\[
           \beta=at/z,\qquad \gamma=1-\beta,\qquad c=w\gamma .
\]
For the exact identities fix \(t>0\) and take \(\gamma>0\). For all asymptotic statements take t real large and \(-1+(\log t)^{-B}\le a\le A\) for fixed \(B,A>0\). A tilde permits fixed logarithmic powers. Negligible means smaller than any inverse power.

Given the strict past of marks before s, use the minus completion by the remaining tilted Poisson series and the plus completion including the extra trial \((y,s)\) with the corresponding tilt. Red sites are the past sites, also the trial in the plus completion. Let
\[
 \begin{split}
 H_y&=\exp[-\gamma\Lambda(\operatorname{conv}(K,y)\setminus K)],\qquad
 \lambda_s(y)=E^- H_y,\quad d\mathcal M=\lambda_s(y)dP\,d\Lambda(y)\,ds,\\
 \mathscr D T=J_s^y T&=E^+T-E^-T
         = E^-[H_y T(X+\delta_{(y,s)})]/\lambda_s(y)-E^-T .
 \end{split}
\]
Use the same ratio also for a boundary trial. Here P in \(\mathcal M\) is the lifted probability. In expressions with external arguments hold those fixed across the difference. For polynomially bounded terminal statistics T, U without external arguments, and predictable G with the requisite absolute integrability,
\[
 \boxed{
 \begin{split}
 \operatorname{Cov}(T,U)&=\int JT\,JU\,d\mathcal M,\\
 E\left[T\int G(dN-\lambda_s\,d\Lambda\,ds)\right]
        &=\int G JT\,d\mathcal M .
 \end{split}}                                                            \tag{1}
\]
J372 (3)–(5) and (7) hold with these definitions including the deterministic-time insertion rule of its §3. In particular J372 (4) requires both versions of the exceptional bound there and is integrated over time.

For a real \(C^1\) velocity V near the ball, write \(D_V\) for simultaneous differentiation of positions holding marks fixed, \(V_\partial(y)=y\cdot V(y)\) on the sphere. On each triangular facet T let \(\mathcal L_K V\) interpolate the vertex velocities affinely and use the outer unit normal \(n_T\). For a subset H of the positions and scalar q let
\[
 \begin{split}
 Q_V^H&=wt^2\sum_T (|T|/3)\sum_{x\ {\rm vertex\ of}\ T,\ x\in H}
                                      n_T\cdot V(x),\\
 C_V(q)&=wt^2\sum_T\int_T q(y)\, n_T\cdot(V(y)-\mathcal L_K V(y))\,dS(y),\\
 S_V&=\sum_{y\in X}\operatorname{div} V(y)-\gamma Q_V^X .
 \end{split}
\]
Use zero facet sums below four sites or on the remaining null degeneracies. Define
\[
          D_V^{\rm jump}=J S_V,\qquad B_V^{\rm red}=\gamma\mathscr D Q_V^{\rm red}.
\]
Then, with the trajectory and trace hypotheses for T of F434 (3),
\[
 \boxed{
 \begin{split}
 E S_V&=E\int V_\partial H_u\,d\Lambda_\partial(u),\\
 D_V^{\rm jump}
    &=\operatorname{div}V(y)-B_V^{\rm red}
        +(1-s)\mathscr D\int V_\partial(u)H_u\,d\Lambda_\partial(u),\\
 E D_V T
    &=E\int_0^1\!\!\int V_\partial(u)H_u
         [T(X+\delta_{(u,s)})-ET]\,d\Lambda_\partial(u)\,ds
                           -\int D_V^{\rm jump}\,JT\,d\mathcal M .
 \end{split}}                                                            \tag{2}
\]
In computing \(D_V^{\rm jump}\) one can subtract a translation plus a rotation selected measurably from the trial and history and held fixed across the difference. This does not imply the separate vanishing of \(B_V^{\rm red}\) for such fields.

Use the signed measure of T7,
\[
 \begin{split}
        \delta_s(y)&=\lambda_s(y)-{\bf1}_K(y)-\beta{\bf1}_{\mathbb B\setminus K}(y),\\
        d\mathfrak I(y)&=\int_0^1\delta_s(y)\,ds\,d\Lambda(y)
                     -\int_0^1\log\lambda_s(y)\,dN(y,s).
 \end{split}
\]
For \(I(q)=\int q\,d\mathfrak I\), q real \(C^1\) near the ball,
\[
 \boxed{
 \begin{split}
 D_V I(q)={}&\int V\cdot\nabla q\,d\mathfrak I
       +\int q\,\operatorname{div}V\,\delta_s\,d\Lambda\,ds+\gamma C_V(q)\\
       &+\int q(y) B_V^{\rm red}(dN-\lambda_s\,d\Lambda\,ds)
           -\int q(u)V_\partial(u)(\lambda_s(u)-\beta)\,d\Lambda_\partial(u)\,ds .
 \end{split}}                                                            \tag{3}
\]
This holds also for \(q(\theta_y)\) with smooth angular q, \(\theta_y=y/|y|\), if V vanishes near the origin. Null zero sites are ignored. In particular the deterministic shift in the last boundary integral has the same sign of subtraction as in \(\delta_s\). In (1)–(3) equalities of conditional expressions use the indicated versions almost everywhere.

Inputs are T5 (1)–(4) with §2, T6 (1)–(3), T7 (1)–(2) with §§2–4 including (5)–(6), T16 (2)–(4), T17 (1) and §2, CELL H196 (1)–(2), J372 (1)–(7) including its fixed-time argument, E378 (2) and §4, P406 (6), F434 (1)–(6) with its trajectory requirements and §§2–3, G435 (1)–(2) with §§2–3, K436 (1)–(8), R437 (1)–(7) with §§2–3.
## 2. Proof of the identities

By the splitting in H196 (1) and T5 (4), the density of X against the marked reference of intensity \(d\Lambda\,ds\) is
\(\exp(\gamma\Lambda(\mathbb B\setminus K)-F)\).
This is an exact factorial series calculation at fixed parameters. Thus \(e^{-\gamma z}\le\lambda_s(y)\le1\), and every insertion ratio is at most one. Iterating H196 (2) bounds the factorial moments of the total count by the corresponding powers of z. Distinguishing one site in the Poisson series gives
\[
  \int E[H_y T_{s,y}(X+\delta_{(y,s)})]\,d\Lambda(y)\,ds
                       =E\sum_{(y,s)\in X}T_{s,y}(X).
\]
Since the terminal density ignores all marks, one may also fix s and on the right reset each distinguished mark to s for that summand. In particular integration against \(\mathcal M\) of the plus expectation gives the observed sum and the compensation formula of (1). For conditional expectations along a time interval with no arrival, the derivative equals \(-\int\lambda_s(y) J_s^y T\,d\Lambda(y)\) almost everywhere by the completion-series argument J372 §2. The density is bounded above and below at fixed parameters so the factorial series with a distinguished point and the polynomial majorants in that proof still apply. The product rule on each such interval and at arrivals proves the covariance formula.

Conditional Jensen with cancellation against the factor \(\lambda_s\) proves the polynomial jump moment rules even on fixed time slices. Negligible expected excesses in the two completions used for J372 (4) follow respectively from the deterministic-argument hypotheses and the hypotheses at all actual marked points, by the insertion formula. Markov at the stated polynomial lower threshold gives (4) there. For J372 (5) take the predictor \(h_s^*\) of T7 (5) for the radial clock \(h(x)=t(1-r_K(x)^3)/3\), zero for h off half-ball inclusion. Put \(R=t^{1/3}\), \(m_s=\min(R,s^{-1/3})\) with \(m_0=R\), \(u(y)=t(1-|y|^3)/3\). On the shallower side of
\[
                 \mathcal N=\{|u-h_s^*(\theta_y)|\le 2 l m_s\}
\]
for a sufficiently large logarithmic power l, use the fixed-time insertion formula. Resetting the mark of a vertex leaves the hidden Poisson proof of the predictor unchanged. For a hidden site, conditioning on the vertices and applying ordinary Poisson insertion leaves the earlier history and h unchanged at its own mark. Thus no actual point is on that side except at negligible cost by T7 §4 and T17 §2. On the deeper side use \(1-\lambda_s(y)\le\Pr(y\notin K\mid\mathcal W_s)\), with \(\mathcal W_s\) the strict past. The depth coordinate has intensity \(w\,dA\,du\) where \(dA\) is scaled area on the sphere of radius \(\sqrt t\). These arguments prove the stated extension, including uniformity for deterministic times.

For (2), when the future positions alone are moved, the differential of the log density is \(-\gamma Q_V^{\rm blue}\) by the facet normal velocities, where blue means future. Integrating their coordinate divergences gives the conditional mean of
\(\sum_{\rm blue}\operatorname{div} V-\gamma Q_V^{\rm blue}\)
as \((1-s)\) times the conditional mean of \(\int V_\partial H_u\,d\Lambda_\partial(u)\). This holds in either completion because one blue site is distinguished in the surface term. Adding the red contribution and subtracting the two identities gives the jump formula. Use the empty past for the unconditional mean. A rigid velocity has zero divergence and preserves the volume to first order, so its score vanishes on the list. Use a finite basis for the simultaneous jump identity before making a measurable selection.

For clarity the trajectory conditions in F434 require local absolute continuity along almost every simultaneous trajectory on each count for almost every choice of marks, including internal exceptional crossings, with almost everywhere derivative, inward traces equal to the displayed inserted values at almost every transverse boundary crossing, and bounds on values and derivatives by a polynomial in the count at fixed parameters. The integrated identity of F434 §2 applies with the modified log density derivative. Indeed that density is Lipschitz at fixed parameters in simultaneous displacement, by hull volume continuity with a linear displacement bound. Local changes of variables against compact tests give the distributional divergence. In a product of radial boundary cutoffs the multiple-face errors are bounded by the vanishing cutoff width times a count-dependent constant at each fixed count. On the single faces use the transverse flow traces, leaving an error tending to zero with the admissible normal speed on the near-tangent parts, as in that proof. Summing the resulting identities by the factorial weights and using (1) on the covariance gives the last line of (2).

To verify (3), first write the density part of I as \(\lambda_s-\gamma{\bf1}_K-\beta\). The derivative of the logarithm of the conditional ratio with all red sites and y moving is \(-\gamma\mathscr D Q_V^{\rm red}\), by the two completion integrals. The observed-log sum therefore contributes the observed part of the transport and the positive dN term in (3). Moving the trial in the integral of \(\lambda_s\) gives the other transport and divergence terms for this density, the negative compensator, and boundary \(-\int q V_\partial\lambda_s\,d\Lambda_\partial\,ds\). The moving K term contributes the interpolated normal derivative with coefficient \(-\gamma\). Adding and subtracting the integral of \(\operatorname{div}(qV)\) in K with coefficient \(\gamma\) gives \(\gamma C_V(q)\). The corresponding full-ball operation with coefficient \(\beta\) supplies the remaining transport and divergence and the positive \(\beta\) boundary term. This gives (3). The volume Lipschitz bound, fixed positive lower bound for \(\lambda_s\) and fixed-mark series justify the flow derivatives and traces as in F434 §3. For angular q first remove a small neighborhood of zero in the scalar test. The omitted facet area tends to zero, V vanishes there, and the composed scalar on unmoved sites is constant along their trajectories. This proves the angular version and the same trajectory requirements for I.
## 3. Radial and angular estimates

Use scaled chord distance \(d(x,x')=\sqrt t|x-x'|\), area \(dA\), gradient \(\nabla\) and Laplacian \(\Delta\) in the metric of radius \(\sqrt t\). Use a subscript 1 for the operators on the unit sphere. Denote by \(\mathcal L\) the positive measure
\[
        d\mathcal L=(|\lambda_s-{\bf1}_K|+|\beta|{\bf1}_{\mathbb B\setminus K})
                     d\Lambda\,ds-\log\lambda_s\,dN .
\]
It dominates the variation in I after integrating out time. Except on negligible probability, simultaneously for all disks D of scaled radius \(1\le L\le C R\) and \(M\ge1\),
\[
 \begin{split}
 \int_{\theta_y\in D,\ |u-h(\theta_y)|>M}d\mathcal L
                                   &\le\widetilde O(1+L^2/M^2),\\
 \int_{\theta_y\in D}(1+\min\{L(\log t)^b,|u-h(\theta_y)|\})d\mathcal L
                                   &\le\widetilde O(L^2)
 \end{split}                                                             \tag{4}
\]
for any fixed positive b. For \(t^\alpha\le L\le C R\) with fixed \(\alpha>0\), use smooth deterministic angular g supported in D with scaled derivatives of orders zero through three bounded by \(C_j L^{-j}\). With the same probability precision,
\[
 \begin{split}
 \big|I(g)-2\rho\textstyle\int g\,dA\big|&\le\widetilde O(L),\\
 \big|I((h-d_0)g)-2\rho\textstyle\int(h-d_0)g\,dA\big|&\le L^2 t^{o(1)}
       \qquad \big(\sup_D|h-d_0|\le L(\log t)^b\big).
 \end{split}                                                             \tag{5}
\]
Here \(d_0\) is any real scalar, possibly selected from the data. The event in (5) can serve polynomially many deterministic tests and supports. Subpower errors permit arbitrarily small fixed power losses with corresponding negligible exceptions.

To prove (4), first omit the explicit \(|\beta|\) term. Apply G435 §2 to \(\mathcal N\) of §2 here. Its far-region bounds use the J372 estimates just established, \(-\lambda\log\lambda\le 1-\lambda\) on the deeper side and \(|\log\lambda|\le\gamma z\) on the shallower side. Actual log increments are bounded by \((\log t)^2\) except with negligible probability by the observation rule. The predictor estimates used at actual observations and at fixed s allow removal of \(|u-h|>3lm_s\) within \(\mathcal N\) up to negligible expected mass. In each dyadic band \(r\le m_s<2r\) with \(r\ge1\), including the top interval, the reference mass on D within \(\mathcal N\) is at most \(C l L^2/r^2\) by the time length at most \(r^{-3}\). This also bounds the ordered count moments of order k in the form \((C l L^2/r^2)^k/k!\), by using \(\lambda\le1\) and the predictable observation identity on successive last sites with the preceding tuple count as multiplier. The instantaneous bound used at each step is deterministic, \(C l L^2 r\) times the band time indicator. The counts are consequently \(\widetilde O(1+L^2/r^2)\) off negligible errors, simultaneously on net disks and dyadic enlargements. Summing the upper bands or inserting the truncated weight as in G435 gives (4). The explicit \(|\beta|\) term has mass on D at most \(\widetilde O(L^2 R/t)=\widetilde O(1)\) since all missed clocks are below \(\widetilde O(R)\) on T5 and T16 geometry. The truncated first moment is therefore also admissible.

Use \(B=I+C_1+C_2\) for the corrected pressure of T7 (1) in this and the next section, distinct from the fixed gap exponent. In particular with angular weights \(\lambda_i\) at incident directions \(x_i\) as in T5 and tensor mean \(\tau I_2\),
\[
 C_1(g)=c\int\sum_i\lambda_i (g(x_i)-g(x))(h(x_i)-h(x))\,dA,\qquad
 C_2(g)=c\tau\int h\Delta g\,dA ,
\]
using zero off half-ball inclusion. T7 (2) and T17 §2 give \(B(g)=2\rho\int g\,dA+\widetilde O(1)\) off negligible exceptions, including the normalization replacement costing \(\widetilde O(L^2R/t)\). The corrections cost \(\widetilde O(L)\), using logarithmic face diameter and scaled Lipschitz bound on h for the first, and subtracting a constant height in the second. This proves the first line of (5). For the second, apply the partition proof G435 §3 through side \(t^\delta\) for any sufficiently small fixed \(\delta>0\). At successive dyadic sides r use smooth bounded-overlap partitions with derivatives \(O_j(r^{-j})\), representing h by the interpolated center values. Each parent and child product times g costs \(\widetilde O(r)\) against the signed difference of the first line. The coefficient difference is \(\widetilde O(r)\) and there are \(O((L/r)^2)\) such pairs. At the initial scale use the assumed bound after subtracting \(d_0\). The remainder costs \(t^\delta\widetilde O(L^2)\) by (4). This proves (5).
## 4. Local trace

Take \(t^\alpha\le L\le C R\) as in §3, a deterministic pole o and smooth angular f supported in \(d(o,x)\le C_7 L\), with scaled derivatives of orders zero through five bounded by \(C_j L^{-j}\). Let \(0\le d_0\le\widetilde O(R)\) be the reference clock, \(r_0=(1-3d_0/t)^{1/3}\). Use a common cutoff \(\chi\) as in K436 (1) and R437 (1), equal to one for
\[
             d(o,\theta_y)\le(C_7+2)L,\qquad
                   |u(y)-d_0|\le L(\log t)^{B_0},
\]
supported with \(C_7+3,B_0+1\) instead, with derivatives in scaled angle and clock bounded by a fixed multiple of \(L^{-1}\), \(B_0\) large enough for the geometry below. On a basis \((e_i,A_i)\) of the real vector and skew-matrix pairs set
\[
 \begin{split}
 V_i(y)&=\chi(y)\,[e_i-(e_i\cdot y)y/r_0^2+A_i y/r_0],\\
 (p(x),A(x))&=(xf(x)+\nabla_1 f(x),J_x(\nabla_1 f(x)))
                        =\sum_i q_i(x)(e_i,A_i),\qquad
 J_x(b)=x b^\top-b x^\top .
 \end{split}
\]
Use zero velocity near zero and write \(D_i=D_{V_i}\). Hold the reference clock and fields fixed for differentiation. Put \(\mathcal H_f=\int h\Delta f\,dA\). Then off negligible probability for every such reference with \(|d_0-h(o)|\le2L\),
\[
 \boxed{
 \begin{split}
 \mathcal T&=\int\sum_i V_i\cdot\nabla_y(q_i\circ\theta)\,d\mathfrak I
                      +\sum_i D_i(C_1+C_2)(q_i)
                         =2B(f)+\rho\,\mathcal H_f+O(t^{o(1)}),\\
 \mathcal D&=\int\sum_i q_i(\theta_y)\operatorname{div} V_i(y)
                       \,\delta_s(y)\,d\Lambda\,ds
        =-4\int f(\theta_y)(\lambda_s(y)-{\bf1}_K(y))\,d\Lambda\,ds
                                                            +\widetilde O(1),\\
 C_{V_i}(q_i\circ\theta)&=0 .
 \end{split}}                                                            \tag{8}
\]
The term from \(\beta\) in the last boundary integral of (3) after contraction is bounded deterministically by
\[
        \left|\beta\int\sum_i q_i(u)(V_i)_\partial(u)\,d\Lambda_\partial(u)\right|
                      \le\widetilde O(L^3/t).                            \tag{9}
\]
These estimates permit a polynomial number of prescribed tests after fixing the geometry powers. They do not give a pathwise bound of this order on the whole boundary or compensated integral.

Here is the verification. Apply K436 with its coefficient norm at \(o,L\) and its (8). The contracted radial speed on the unit sphere is \(\widetilde O(L/t)\) supported on \(\Lambda_\partial\)-mass \(O(tL^2)\). Since \(|\beta|=O(1/t)\), this proves (9). On the good geometry T5, T6 and T16, all facets contributing in the last line of (8) or the correction derivatives are completely in the region of uncut projective motion, by the logarithmic diameter and Lipschitz bounds for h. A projective field has affine normal component there, proving the last line. At these lists incidence is stable for local differentiation by general position. The moving triangle and fixed-ray computations of R437 apply.

In detail put \(S_f=f I_2+\nabla_1^2 f,\ s_f=2f+\Delta_1 f\). The uncut angular contraction at \(y=r'x\) is \(2f/r_0+(1/r'-1/r_0)s_f\) by E378 (2), rescaling the rotation coefficient. Thus on the cutoff support it equals
\[
       2f+(u-d_0)\Delta f+
                  \widetilde O(R/t+R/(Lt)+L/t)
\]
where the angular test is active. The error costs \(\widetilde O(1)\) by (4). In the second term replace u by h using its truncated moment in (4), then remove the cutoff since the remaining portion has \(|u-h|>L\) on this angular support. Its mass is logarithmic by (4). By (5) with \(g=L^2\Delta f\), the integrated contraction is therefore
\[
                       2 I(f)+2\rho\mathcal H_f+O(t^{o(1)}).
\]
Before cutoff the divergence contracts to \(-4r'f(x)/r_0^2\). The replacement by \(-4 f\) costs \(\widetilde O(1)\), and terms with the derivative of the cutoff are bounded by logarithmic powers by K436 (2),(8), supported where \(|u-h|>L\) on the relevant angular disk. In the unrestricted resulting divergence integral the cost of dropping \(-\beta{\bf1}_{\mathbb B\setminus K}\) is \(\widetilde O(L^2 R/t)\) by the missed clock range. This proves the second line of (8).

For the remaining derivatives in the first line the deterministic R437 §3 calculation (5)–(7) uses the geometric coefficient c instead of w everywhere. We spell out the dependence. Parametrize the surface by moving \(r x\) where r is its original radius. Its clock velocity is \(-d_r e_i\cdot x\), \(d_r=t r^2(1-r^2/r_0^2)=2(h-d_0)+\widetilde O(LR/t)\). The area and angular weight derivatives from E378 §4 are unchanged since the common rotational motion preserves them and the radial projective term affects only lengths. For an incident direction \(x'\), \(v'=\sqrt t P_x x'\), the expansion
\[
 p(x')-p(x)=S_f v'/\sqrt t+\widetilde O(\sqrt t/L^3),\qquad
              |x\cdot(p(x')-p(x))|\le\widetilde O(L^{-2})
\]
uses the tangent identity \(dp=S_f\). As in R437, the area and weight terms then cost \(\widetilde O(L^{-2})\) per unit area and the difference of the transported angular tests gives \(2(f(x')-f(x))+\widetilde O(L^{-2})\). The contracted clock difference times the test difference contributes
\(-2(h-d_0)\langle S_f v',v'\rangle/t+\widetilde O(L^{-2})\).
Thus
\[
 \sum_i D_i C_1(q_i)=2C_1(f)-4c\tau\mathcal H_f+\widetilde O(1).
\]
Here the \(f I_2/t\) contribution costs \(\widetilde O(L^3/t)\). To replace the angular tensor by \(\tau I_2\) use the dyadic argument T7 §3 from T5 (3), also valid by T16. At side j the sum of absolute tested tensor integrals against the Hessian is \(\widetilde O(1/j)\) and the successive oscillations cost \(\widetilde O(j)\). At the initial scale use the bound for \(h-d_0\).

At a fixed ray the angular transport term in the height derivative gives, by the last identity of E378 (2) scaled as in R437 (7),
\[
 \begin{split}
  \sum_i D_i C_2(q_i)&=\frac{c\tau}t\int
      \left[d_r s_f-\nabla_1h\cdot
                 (2\nabla_1 f/r_0+(1/r-1/r_0)P_x\Delta_1p)\right]dA\\
               &=4c\tau\mathcal H_f+\widetilde O(1).
 \end{split}
\]
The term with \(\Delta_1 p\) after division by t is \(\widetilde O(L^{-2})\), the first term uses the expansion of \(d_r\), and the main transport uses integration by parts. Recall \(|\mathcal H_f|\le\widetilde O(L)\) by subtracting \(d_0\). The two large tensor terms cancel. Since \(C_2(f)=c\tau\mathcal H_f\) and \(2c\tau=\rho+\widetilde O(t^{-2/3})\) by T6 (3), T16 and T17 (1), this gives the first line of (8).

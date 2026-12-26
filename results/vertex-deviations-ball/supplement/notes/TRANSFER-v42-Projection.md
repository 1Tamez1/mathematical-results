# TRANSFER T42 · A conditional cubic bound for the projected vertex count

26 December 2026. We give an exterior-event estimate at a scalar missing-volume charge. Its error has a radius factor that can be summed over a partition. Even at zero charge it gives the third conditional moment of a tested projection at the critical radius. We use only an unmarked exterior separated from the test, and the moment is taken after conditional expectation.

## 1. Statement

Use the solid unit ball, \(v=4\pi/3,\ \rho=1/(4\pi),\ w=e/(v\,12\pi c_3)\) in the labelled convention, \(t\to\infty\) real, \(R=t^{1/3}\). Use the successful grand law with count factorials at intensity \(d\Lambda=w t^2\,dy\) against ordinary volume, hull K and additional weight
\[
           e^{-at(1-|K|/v)},\qquad -1+(\log t)^{-B}\le a\le A_0 ,
\]
where B and \(A_0\) are fixed positive. Given the vertices include independent Poisson points of intensity \({\bf1}_K\Lambda\) to obtain the lift X. For directions use \(d(x,x')=\sqrt t|x-x'|\), area \(dA\), gradient \(\nabla\) and Laplacian \(\Delta=\operatorname{div}\nabla\) at radius \(\sqrt t\). Use a subscript 1 for the unit sphere. Write \(\theta_y=y/|y|\) omitting null origins, \(Y=t(G_K-1)\) on directions with \(G_K\) the gauge, \(f_{\rm cl}=t(1-r_K^3)/3\) for the radial value \(r_K\), and set both functions to zero off half-ball inclusion. Put
\[
           \mathcal J(f)=\sum_{y\ {\rm vertex}} f(\theta_y)
                -\rho\int f\,dA-\frac{\rho}{4}\int Y\Delta f\,dA .
\]

Fix \(0<\alpha<1/6,\ C,C_7\ge1\). Take a deterministic scale \(t^\alpha\le L\le C R\), pole b, and smooth real angular test f supported on \(d(x,b)\le C_7 L\), with \(\|\nabla^j f\|_\infty\le C_j L^{-j}\) through order five including zero. Let O be the restriction of the unmarked lift to directions \(d(x,b)>C_8L\) at all radii, with \(C_8\) sufficiently large depending on \(C_7\), **without** vertex or global count labels. Take any real measurable \(U(h,O)\), \(|U|\le1\), satisfying on continuous profiles
\[
             |U(h,O)-U(h',O)|\le \int|h-h'|\,d\mu                     \tag{1}
\]
with a deterministic positive measure of mass at most one on the sphere. For every event A in O put \(p=\Pr(A)\). Then
\[
 \boxed{
 \begin{split}
 \left|E[{\bf1}_A\mathcal J(f)U(Y/L,O)]\right|
       &\le t^{o(1)}\big(p+(L/R)p^{2/3}\big)+{\rm negl},\\
 \|E[\mathcal J(f)U(Y/L,O)\mid O]\|_3&\le t^{o(1)} .
 \end{split}}                                                          \tag{2}
\]
The term \(t^{o(1)}\) permits every fixed positive power loss with corresponding onset. All bounds are uniform at the stated constants. The absolute bound on U, mass in (1) and test derivative constants can be common subpowers by rescaling. Tildes permit fixed logarithmic powers. Negligible means smaller than every inverse polynomial. These bounds apply to each test, allowing dependence of U and A on O as stated. They do not bound an arbitrary realized conditional law.

For instance, on a family of \(n\le (R/L)^2 t^{o(1)}\) patches with possibly different centers, observations and exterior events, if \(\sum_i\Pr(A_i)\le t^{o(1)}\), the sum of the **absolute expectations** in the first line is \(t^{o(1)}\). Indeed \(\sum_i p_i^{2/3}\le n^{1/3}(\sum_i p_i)^{2/3}\). No minimum height is required in this consequence.

Use T5 (1)–(4) with §2, T6 (1)–(2), T7 (1)–(2),(5), T8 (1), T9 §§2–3, T16 (2)–(4), T17 (1) with §2, T39 (1)–(5),(8)–(9) with §§2–4 and T41 (1)–(4),(10) with §§2–4. The proof follows the structure of CELL J560 §§2–5 with P557 §3, R558 §3, E559 §§1–4, B369 (1)–(3), J377 §2, J389 §3, J405 §§2,4, K436 (1)–(8), P440 §§1–4, A441 §§2–5, P446 §§2–3 and E470 §2. The changes from J560 concern the charge, wall and score, and the probability dependence. For the unweighted case J560 (2) has \(1\le p_{\rm norm}<3/2\).

## 2. Two wall bounds

Add independent uniform marks. Use the strict past without vertex flags, insertion ratios \(H_y\), predictable rates \(\lambda_s(y)\), \(E^\pm,J,\mathcal M_s,\mathcal N,o,\beta,\gamma\) of T41, with \(d\mathcal M=d\mathcal M_s\,ds\). Thus \(\beta=at/(wvt^2)\), \(H_y=\exp[-(1-\beta)\Lambda(\operatorname{conv}(K,y)\setminus K)]\). For any sufficiently large fixed \(C_9\) depending on \(C_7\), chosen before \(C_8\), take the surface cap \(\mathcal C=\{z:d(b,z)\le C_9L\}\). Then with \(d\Lambda_\partial=w t^2\,dS\) using ordinary area,
\[
 \frac L t E\left[{\bf1}_A \int_{\mathcal C}
           \left(H_z+\int_0^1\lambda_s(z)\,ds\right)d\Lambda_\partial(z)\right]
                                    \le t^{o(1)}p+{\rm negl}.          \tag{3}
\]
For \(H_z\) use the motion of T41 §2 at size \(C_9L\) centered at b, with its fourth-power plateau. The exterior is unchanged on its trajectories and active transverse insertions, by taking \(C_8>10C_9\) with slack. Apply the divergence identity T39 §2 with multiplier \({\bf1}_A\). The expectation against this multiplier of the score equals that of the wall integral with speed \(V_\partial\). Conditional on the vertices and O the hidden points contributing to the divergence still have their original Poisson mean. Hence in this expectation the score reduces to
\[
    \textstyle\sum_{\rm vertices}\operatorname{div} V
      -\gamma B_V^0+\beta\int_K\operatorname{div} V\,d\Lambda,
          \qquad B_V^0=Q_V^X-\int_K\operatorname{div}V\,d\Lambda .
\]
This is logarithmically bounded off negligible exceptions by T41 (4) and \(|\beta|L^3=O(1)\). The normal speed is at least \(C_9 L/t\) on the cap. Its negative part integrated against \(H_z\,d\Lambda_\partial\) costs \(O(1)\) on every list by T41 §2. This gives the first term of (3).

For the second take arbitrarily small fixed \(0<\epsilon<\alpha\). Times at most \(t^{3\epsilon}/L^3\) cost \(O(t^{3\epsilon})p\) by the cap mass and \(\lambda\le1\). Later \(m_s t^\epsilon\le L\) for \(m_s=\min(R,s^{-1/3})\). Use the \(L/4\) approximation of \(H_z\) by T9 §2 at each z in the cap. T8 (1) with T17 §2 at radius L gives negligible first norm for its conditional covariance with \({\bf1}_A\) given the strict past, as O lies outside distance L from z. Thus the mean of \(\lambda_s(z)\) against the indicator can be replaced by that of \(H_z\) with negligible error. Integrate and use the first term.
## 3. Pairing with the corrected pressure

Use \(B(q)\) of T7 (1) with coefficient \(w\gamma\) on both geometric terms, and \(\bar B(q)=B(q)-E B(q)\). Thus \(\bar B(1)=0\), and \(\bar B\) on deterministic disk tests at their scale costs logarithmic powers off negligible exceptions by T7 (2) and T17 §2. Use scaled derivatives through order three for this bound. With \(J_x(e)=xe^\top-e x^\top\), set
\[
 q(x)=(xf(x)+\nabla_1 f(x),J_x(\nabla_1 f(x))).
\]
Use six scalar coordinates \(q_i\) in a basis at \(b,L\) with bounded pair norms and coordinate functionals in K436 (1), given by the scaled components there. For each c take the corresponding T39 §4 fields \(V_i\) with a common cutoff, choosing its support inside directions of \(\mathcal C\), and put \(D_i=J S_{V_i}\), \(B_i^{\rm red}=\gamma J Q_{V_i}^{\rm red}\), as in T41. The clock grid is \(c\in L\mathbb Z\cap[0,R(\log t)^{C_{10}}]\).

Put \(W={\bf1}_A U(Y/L,O)\), \(T_c=b_c W\). Here \(b_c=\xi((\overline f_{\rm cl}-c)/L)\) with a smooth nonnegative partition of one by integer translates of \(\xi\) supported in \([-1,1]\), and the bar averages uniformly on the disk of radius \(L/(\log t)^{C_{11}}\) at b. Take large powers so \(\sum_c b_c=1\) and \(|f_{\rm cl}(b)-c|\le2L\) on active terms on good geometry, also on the relaxed geometry in §4 by choosing \(C_{10},C_{11}\) after those bounds. Retain all indices including zero. We prove
\[
 \sum_c\int\left(\left|\sum_i D_i J(T_c\bar B(q_i))\right|
            +|J T_c|\sum_i |q_i(o)|(1+|B_i^{\rm red}|)\right)d\mathcal M
        \le t^{o(1)}\big(p+(L/R)p^{2/3}\big)+{\rm negl}.                \tag{4}
\]
The contraction precedes the absolute value in the first term.

### Trial restrictions and approximation

Use dyadic \(m t^\zeta\le r\le 2m t^\zeta\), \(m=m_s\), for arbitrarily small fixed \(0<\zeta<\min(\alpha,1/24)\). Terms off \(\mathcal N\) cost negligibly. The shallower region has negligible trial mass by T39 §2. In the deeper region the probability in the reference trial integration of \(y\notin K\) is negligible by the predictor. Thus the conditional covariance in T9 (5) costs negligibly by subtracting one from \(H_y\). For trial directions observed by O, deep direct insertion on \(y\in K\) leaves the score unchanged and \(q_i(o)=0\), even though O may change, as in E470 §2. Otherwise \(T_c\) is unchanged on such an insertion. We give details of the pressure change in the latter case.

Static terms agree when \(y\in K\). For the direct log term use \(-\lambda_s(y)\log\lambda_s(y)\le1-\lambda_s(y)\). For times \(u>s\), write \(b'=\lambda_u^+(z)\) for the predictable rate after this extra insertion with other history unchanged, \(c'=\lambda_u(z)\). With \(\mathcal W_u\) the strict past,
\[
 \lambda_u(y)b'=E[H_{y,z}\mid\mathcal W_u],\qquad
 \lambda_u(y)|b'-c'|\le 2\Pr(y\notin K\mid\mathcal W_u).
\]
Indeed \(H_{y,z}=H_z,\ H_y=1\) on \(y\in K\). Use that the deep indicator is \(\mathcal W_u\)-measurable, as in J389 §3. Also for any rates \(b',c'\in[e^{-\gamma\Lambda(\mathbb B)},1]\),
\[
     b'|\log b'-\log c'|
                 \le 2(1+\gamma\Lambda(\mathbb B))|b'-c'|
\]
by splitting at \(c'=b'/2\). The later observed logs use the inserted intensity \(b'\) with history weight \(\lambda_u(y)\) by the completion series, as in J377 (5). This bounds the absolute pressure change integrated with insertion weight by negligible error. All polynomial products on such discarded sets are allowed by the fixed moment bounds of T39 §2. On \(\mathcal N\) restrict to \(d(o,b)\le C_{12}(L+r)\) for a sufficiently large fixed \(C_{12}\) by T41 §4 and the angular support of \(q_i\). Choose \(C_8\) sufficiently large for this restriction when \(r\le L\).

For \(r<c_0 L\), \(c_0\) a sufficiently small fixed positive constant, use the repaired test \(T_F\) of P446 §2 with the exterior O unchanged. Recover Y outside distance r from o using sites at distances at least \(r/2\) and adjoining the half ball. This is exact there off negligible exceptions by the diameter bound. Inside use the predictor in clock units, smoothed with a probability kernel of scaled radius one and clipped to \([0,t/4]\) before converting to the gauge height. Join continuously with a cutoff between r and \(2r\). The error in Y is \(\widetilde O(m)\) within \(2r\) on good lists in either completion by T39 §2 and the clock Lipschitz bound. Recompute both factors in \(T_c\) from this height, including the clock in the average, with the same O. Set the result to zero when \(|u(y)-c|>L(\log t)^{C_{13}}\), for a sufficiently large fixed power before choosing the larger plateau power in T39 §4. In the restricted region on good lists such c have \(T_c=0\) by the predictor and clock oscillation. Consequently on both completions up to negligible integrated errors,
\[
 \begin{split}
 |T_F|&\le{\bf1}_A,\\
 |T_c-T_F|&\le t^{o(1)}{\bf1}_A
       \left((r/L)^2+\int{\bf1}_{d(o,x)\le 2r}\,d\mu(x)\right).
 \end{split}                                                            \tag{5}
\]
For the average in the first factor use the changed area fraction \(\widetilde O((r/L)^2)\), and for the second use (1) and \(m/L\le1\). There are at most logarithmically many relevant c in this case.

Let \(\chi\) be a smooth radial cutoff in direction one through r at o and zero from \(2r\), with scaled derivatives \(O_j(r^{-j})\). Put \(q_N=\chi(q-q(o))\), \(q_F=(1-\chi)(q-q(o))\), so \(\bar B(q_i)=\bar B(q_{N,i})+\bar B(q_{F,i})\). We have
\[
                J T_F,\qquad J(T_F\bar B(q_{F,i}))
                   \quad\text{negligible in integrated first norm}.   \tag{6}
\]
To see this use J405 §2. The repaired observation uses only the trial, strict past and terminal exterior outside \(r/2\) of o, and is invariant under inserting the trial. For the static parts of the far pressure use the same local recovery at distances beyond \(3r/4\), vanishing integrands closer in on good lists by the support and diameter bounds. This includes the explicit \(\beta\) term of T7 (1). Leave the centering fixed. Choose \(s_*<s\) among zero and \(O(\log t)\) dyadic times with \(m_{s_*}\le2m_s\), taking zero up to \(2/t\). Keep the pressure prediction terms through \(s_*\) unchanged. For \(u>s_*\) replace \(\lambda_u(z)\) by its conditional mean using the entire past through \(s_*\) and later observations before u in the \(r/4\) disk about \(\theta_z\). This only uses the permitted data when the coefficient is nonzero. The error is negligible in first norm by T9 §2 with T17 §2 at exponent \(\zeta/2\). This includes observed logs by the rate inequality above with \(b'\) the true rate, and the predictable identity.

For uniformity at actual trials, take the polynomial supremum bound on the angular test out of these errors, integrate or sum in z over the entire ball and sum over all eligible pairs \((s_*,r)\). This gives a single negligible first norm majorant on the terminal list. It has polynomial bounds in t and the count, so also has negligible higher fixed norms. Thus the insertion formula in T39 §2 transfers the errors to plus after integration over time. The resulting approximate products are invariant under trial insertion. Use T8 (1) and T9 §2 with T17 §2, approximating \(H_y\) inside \(r/4\), on the conditional covariance of each product with \(H_y\). This proves (6). No assertion for each observed history or at every fixed time in (6) is required.
### The angular contraction

Restore the two terms in (4). For \(r\ge c_0 L\), by T7 (2) and K436 (8) the centered pressure factors are logarithmically bounded on ordinary good lists, which suffice in the two completions by T39. Use the bound by \({\bf1}_A\) in each completion. For terms with no jump of a score or red sum, sum \(b_c\) in c first. T41 (1) with \(P_0=C_{14}r\) large enough for the localization bounds the cost at this time by
\[
           t^{6\zeta+o(1)}m r^2\big(p+(L/R)p^{2/3}\big)
                                  +{\rm negl}.                         \tag{7}
\]
Apply it to each basis field family, with the respective constant uniform in the six choices. When a restricted disk is smaller than the localization its full mass gives an upper bound.

For \(r<c_0L\), use (6) and
\[
 T_c\bar B(q_i)-T_F\bar B(q_{F,i})
       =(T_c-T_F)\bar B(q_i)+T_F\bar B(q_{N,i}).
\]
The error term with \(T_c-T_F\), and its counterpart without the pressure, use (5) with \(P_0=C_{15}L\) on the first part and \(P_0=2r\) at each fixed x on the second part before integrating in \(\mu\). This gives (7).

For the remaining term use the expansion in P440 §4. With a fixed measurable orthonormal tangent frame \(v_j\) at o put
\[
  w_j(x)=\chi(x)\sqrt t\, v_j\cdot x/r,\quad q^{(j)}=L\nabla_{v_j}q(o),\qquad
  q_N=\sum_{j=1}^2(r/L) q^{(j)}w_j+q_{\rm err}.
\]
The remainder has scaled derivatives bounded by \(C'(r/L)^2r^{-i}\) at orders \(0\le i\le3\), by Taylor expansion and K436 (8). Each coordinate in \(\bar B(q_{\rm err})\) is therefore \(\widetilde O((r/L)^2)\) and \(\bar B(w_j)=\widetilde O(1)\) off negligible exceptions by T7 (2). For validity at actual trials use dyadic r and a polynomial net of sufficiently small inverse-power mesh for o and the frame. The functional has a bound polynomial in t and in the count times the suprema of its scalar input and Laplacian, by T7 (1) and the rate lower bound. On counts at most \(t^4\) this suffices for extension from the net since the coefficients and cutoffs through the requisite orders vary with polynomial bounds. Larger counts are negligible by the factorial moment bounds. Thus the remainder uses (7) with \(P_0=C_{15}L\) and its factor \((r/L)^2\).

The two linear terms contract with the score jumps to give
\[
                 (r/L)\, J S_{V^{(j)}}\,J(T_F\bar B(w_j)),\qquad
                       V^{(j)}=\sum_i q_i^{(j)}V_i .
\]
When nonzero the derivative pair has bounded norm and vector part perpendicular to o by K436 (8), and o lies in the support of f. By the cutoff on \(T_F\), on retained indices the velocity plateau contains the required angular and clock neighborhood of the trial for the selected estimate in T41 (1). Indeed \(2r\le 2L\) and the plateau clock power is larger than \(C_{13}\) and the fixed losses in T41. This estimate gives the second \(r/L\), again with \(P_0=C_{15}L\), using \(|T_F|\le{\bf1}_A\) in each completion. We have obtained (7) for all remaining terms after the time-integrated negligible discards. Since \(\int_0^1 m_s^3\,ds=1+\log t\), integration costs \(t^{8\zeta+o(1)}\) in (4). Taking arbitrarily small \(\zeta\) proves (4).

## 4. Differentiating and identifying the statistic

Write \(\partial_i\) for the actual flow derivative by \(V_i\). We show
\[
 \sum_c\left| E\sum_i \zeta_K T_c\,\partial_i B(q_i)\right|
                  \le t^{o(1)}(p+(L/R)p^{2/3})+{\rm negl},             \tag{8}
\]
with a geometric cutoff \(\zeta_K=1\) on good lists. For this use T39 (2) on
\(\zeta_K T_c\,\sigma(\bar B(q_i))\), where \(\sigma\) clips smoothly, agreeing with the identity through \((\log t)^H\) and constant on both tails beyond twice that size, with bounded derivative. Choose H sufficiently large for all six ordinary tests in T7 (2). We need only the deterministic clipping bound on boundary-inserted lists.

For completeness use the cutoff of A441 §3, P446 §3. It is zero on empty lists and supported on
\[
  \min s_K\ge1-l_1 R/t,\qquad
  t|s_K(x)-s_K(x')|\le l_1 d(x,x')+2 \quad\text{for all directions},
\]
with support function \(s_K\) and sufficiently large logarithmic power \(l_1\), tapering linearly from half the deficit allowance and error one respectively. It is Lipschitz with polynomial bounds, and one with slack on good geometry by the uniform distance from incident directions to normals. Conversely testing \(s_K\) at angle \(1/\sqrt t\) from a contact normal towards the tangent component of the contact point bounds that component by \(O((1+l_1)/\sqrt t)\). Thus throughout this cutoff the same type of Lipschitz and diameter bounds hold, choosing powers before the partition and velocity powers.

On \(\zeta_K b_c>0\) the active facets in the geometric pressure, including those touching a test at a vertex, see a common projective flow through a neighborhood of each time, by the velocity plateau with \(|f_{\rm cl}(b)-c|\le 2L\). The uncut velocity generates a projective motion as it is a constant plus a linear vector field minus a scalar linear form times position. A contributing coplanar quadruple there would persist to a rational flow time, excluded almost everywhere by the fixed-time smooth flow. The same holds for collinear triples. Remote degeneracies do not enter the active integrals, for which we use only the local triangles. By the moving-area and angular calculations of T39 §4 the geometric derivatives on these regions have polynomial bounds independent of aspect ratios, and the information term has the trajectory property by T39 §2. The profile is Lipschitz along the motion by inner ball inclusion, and O is unchanged. Hence (1) gives Lipschitz dependence for its test on these trajectories. The products extend by zero through zeros of the cutoff product with absolute continuity by summing length bounds over the component intervals. At almost every transverse boundary insertion the other positions have densities, with no relevant degeneracy, the rates have the position traces of T39 and O is unchanged. This gives the required inward traces. These arguments verify the hypotheses for T39 (2), including polynomial bounds on the list and derivative at fixed parameters. They do not use differentiability of U on the ambient space.

On good lists, the physical normal speed at each incident face is \(\widetilde O(L/t)\) by K436 (2) and the normal estimate. Interpolation gives the same order of radial speed by dividing by the ray-normal dot product bounded below. Thus scaled clock and Y speeds are \(\widetilde O(L)\) on all rays, also as local Lipschitz bounds at incident changes. The derivative of \(\zeta_K T_c\) in the product costs \(\widetilde O(1){\bf1}_A\) by (1), with boundedly many active clocks. The ordinary clipping and geometry exceptions can be removed in the covariance and the differentiated pressure on the active region with negligible cost by T7 (2), T39 §2 and the polynomial derivative bounds. Use the first term of (4) on the covariance, keeping the six-component sum together. In the surface term of T39 (2) the absolute speed costs \(\widetilde O(L/t)\) with logarithmically many active clocks. The inserted product costs \(\widetilde O(1){\bf1}_A\) and its ordinary mean costs \(\widetilde O(p)\). Apply (3), also at the sure event for the mean part. This proves (8).

Expand (8) using T39 (3),(8),(9). The facet errors vanish on active good lists. The predictable surface term uses (3), \(|q_i|\le C'\) and the same speed estimate. The deterministic shift costs \(\widetilde O(|\beta|L^3)p=\widetilde O(p)\) after inserting the multiplier, as in T39 (9). In the compensated term remove the geometric cutoff using the polynomial moment bounds of T39 §2 also at actual marks. Use T39 (1) with the terminal factor \(T_c\), and the second term of (4). All other trace errors are bounded by \(t^{o(1)}{\bf1}_A\) on good lists after summing the active clocks. Thus
\[
 \left| E W\left[
        2B(f)+\rho\int f_{\rm cl}\Delta f\,dA
          -4\int f(\theta_y)(\lambda_s(y)-{\bf1}_K(y))\,d\Lambda(y)\,ds
                         \right]\right|
            \le t^{o(1)}(p+(L/R)p^{2/3})+{\rm negl}.                    \tag{9}
\]
Use the partition once more to replace the predictable integral in (9) by the marked count in expectation against W, at the same cost by T39 (1) and (4), since \(|f(o)|\le C'\sum_i|q_i(o)|\) by K436. Given the vertices and O the hidden points contributing to this count retain mean measure \({\bf1}_K\Lambda\) in the test directions. Also \(B(f)=2\rho\int f\,dA+\widetilde O(1)\) off negligible probability by T7 (2), T17 (1) and \(L^2R/t=O(1)\). On the same lists \(\|Y-f_{\rm cl}\|_\infty=\widetilde O(1/R)\) and \(\int|\Delta f|\,dA=O(1)\). This yields the first line of (2) by dividing by four.

For the second let \(Z=E[\mathcal J(f)U(Y/L,O)\mid O]\). For each fixed \(\epsilon>0\) and \(v_0\ge t^{2\epsilon}\), use the first line on the positive and negative tails above \(v_0\), taking the subpower cost at most \(t^\epsilon\) for large t. After absorption and splitting the two remaining terms this gives
\[
     \Pr(|Z|>v_0)\le C t^{3\epsilon}(L/R)^3 v_0^{-3}+{\rm negl}/v_0 .
\]
Integrate the cubic moment to \(t^H\) for a sufficiently large fixed H. The logarithm from the exponent three is admissible. Beyond that point conditional Jensen with the factorial count moments and the polynomial bound on Y gives negligible cost, taking higher fixed moment orders as needed. Indeed the moment of order j is \(O_j(t^{2j})\) by the count bound and \(\int|\Delta f|\,dA=O(1)\). Letting \(\epsilon\) decrease proves (2).

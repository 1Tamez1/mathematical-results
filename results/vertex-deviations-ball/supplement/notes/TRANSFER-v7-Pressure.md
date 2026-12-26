# TRANSFER T7 · A characteristic equation for the pressure with a volume weight

26 December 2026. Use TRANSFER T5–T6 on the solid unit ball in dimension three. The grand parameter n is real and large. Put \(v=4\pi/3,\ \rho=1/(4\pi),\ w=e/(v\,12\pi c_3)\) in the labelled convention, \(z=wvn^2,\ d\Lambda=w n^2\,dy\) against ordinary volume, \(R=n^{1/3}\). Use the successful vertex list with count factorials, site intensity \(\Lambda\), hull K and additional scalar weight \(e^{-bD_K}\), \(D_K=1-\mu(K)\) the volume fraction missing, \(0\le b\le An\) with A fixed. Write
\[
  F=F(n,b),\quad x=E M,\quad a=E\sum_{\rm vertices}(1-|y|),\quad
  H=\tfrac n3 E D_K,\quad \beta=b/z,\quad c=w(1-\beta).
\]
Here F is the log normalizer and M the vertex count. Give the lifted list X, including the independent Poisson filling of intensity \({\bf1}_K\Lambda\), independent uniform marks. Write \(dA\) for spherical area in the metric of radius \(\sqrt n\), \(\sigma=\rho\,dA/n\), \(\nabla,\Delta=\operatorname{div}\nabla\) in that metric. A tilde allows fixed logarithmic factors. Negligible means smaller than every inverse polynomial in n.

## 1. Statements

Put \(\theta_y=y/|y|\) with null zero sites ignored, \(u(y)=n(1-|y|^3)/3\). On \(K\supset\mathbb B/2\) take the radial value \(r(o)\) at direction o and \(f(o)=n(1-r(o)^3)/3\), and use zero for f otherwise. Use the incident triangle directions \(o_i\), vertex clocks \(u_i\) and angular weights \(\lambda_i\) of T5 §1 at almost every ray o when this inclusion holds, and \(\tau I_2=E T\) with its event convention. For the past \(\mathcal W_s=X_{<s}\) of marks below s use the predictable ratio
\[
  R_y=\exp(-(1-\beta)\Lambda(\operatorname{conv}(K\cup\{y\})\setminus K)),
        \qquad \lambda_s(y)=E[R_y\mid\mathcal W_s].
\]
Here \(\mathbb B\) is the solid unit ball. Define
\[
 \begin{split}
 \mathfrak I(dy)&=\int_0^1\big(\lambda_s(y)-{\bf1}_K(y)
                       -\beta{\bf1}_{\mathbb B\setminus K}(y)\big)\,ds\,d\Lambda(y)
                -\sum_{(q,s)\in X}\log\lambda_s(q)\,\delta_q(dy),\\
 I(p)&=\mathfrak I[p\circ\theta],\qquad \Pi=E\mathfrak I,\\
 C_1(p)&=c\int\sum_i\lambda_i(p(o_i)-p(o))(u_i-f(o))\,dA(o),\\
 C_2(p)&=c\tau\int f\Delta p\,dA,\qquad B(p)=I(p)+C_1(p)+C_2(p),\\
 \Xi&=\sum_{y\in X}y-(1-\beta)\int_K y\,d\Lambda(y),\qquad
                   P(n,b)=E[\Xi\cdot B(\theta)] .
 \end{split}                                                           \tag{1}
\]
Use zero for both geometric terms off the inclusion, and componentwise tests for the identity direction \(\theta(o)=o\). The radial measure \(\Pi\) is allowed to be signed.

Uniformly in b, \(B(1)=F\) almost surely, \(EB(p)=F\int p\,d\sigma\), and
\[
 \begin{split}
 |B(p)-F\textstyle\int p\,d\sigma|&\le\widetilde O(1)
                                  \quad\text{off negligible probability},\\
                 \int |y|^{-1}\,d\Pi(y)&=F+2H+\widetilde O(1).          \tag{2}
 \end{split}
\]
The first bound is for each deterministic smooth test supported on a scaled geodesic disk of radius \(\ell\) between a sufficiently large fixed logarithmic power and \(\sqrt n/200\), with \(|\nabla^j p|\le C_j\ell^{-j}\) for \(0\le j\le3\), allowing polynomially many specified tests by union. It also holds for a global test whose corresponding derivatives are at most \(C_j n^{-j/2}\).

The characteristic equation and its integrated form are
\[
 \boxed{
 \begin{split}
 F-nF_n-(n+2b)F_b&=2P(n,b)+\widetilde O(1),\\
 F(n,b)&=\frac n{n_0}F(n_0,0)
           -2n\int_{n_0}^{n} P(t,t^2/n_0-t)\,\frac{dt}{t^2}
                   +\widetilde O(b/n),\qquad n_0=\frac{n^2}{n+b}.
 \end{split}}                                                          \tag{3}
\]
The subscripts are partial derivatives in the indicated grand variables. With zero interval the error vanishes. A uniform bound \(P(n,b)=o(n^{1/3})\) would identify the leading proportional logarithm. Such a bound is not assumed or concluded in (2)–(3).

Use TRANSFER T3 (1) with its geometry, T5 (1)–(4) and its §3 fourth-point estimates, T6 (1)–(3), CELL H196 §3 including (8), R207 (1)–(2), I226 (7) for a cutoff, P254 §§1–5, A346 §§2–5, B369 §§1–3 and Q370 §§2–4. The following proof gives the modifications to the comparisons and to the boost for a scalar weight. In particular neither the sign of the original radial measure nor transfer of an exceptional probability by an exponential normalization is needed.

## 2. Pressure on a deterministic order of angular cells

Put \(f_{\rm miss}(o)=n\int_0^1{\bf1}_{\{r o\notin K\}}r^2 dr\). Against the Poisson law \(\mathsf P_\Lambda\), the log density of X is \(c\int f_{\rm miss}\,dA-F\) by T5 (4), while the reference rate in the clock u is w per scaled area. At each fixed n it is bounded with positive lower density and diminishes weakly under insertion. The factorial moment bounds of T5 apply. The ratio \(\lambda_s\) has the completion-series version of A346 §2 with the new density. By the same series, for any bounded predictable test the mean sum over observations equals the mean integral against \(\lambda_s(y)d\Lambda(y)\,ds\). Also
\[
 e^{-z}\le\lambda_s(y)\le1,\qquad
                 \lambda_s(y)\ge\Pr(y\in K\mid\mathcal W_s).
\]
Differentiating the log density of the observed past between arrivals gives \(\int(1-\lambda_s)d\Lambda\); at an arrival it jumps by \(\log\lambda_s\). Comparing the terminal expression to the full density gives \(I(1)=F\) exactly. Rotation invariance and linearity then give the mean statement, since \(C_i(1)=0\).

Partition directions into ordered cells of scaled diameter at most \(n^{-10}\), with fixed representatives \(q_j\). Write \(l_j\) for the conditional log density of the lifted contents of cell j given earlier cells against its Poisson reference. For a scaled disk of radius \(\ell\le\sqrt n/100\) use the integer
\[
 d_0=\left\lfloor\inf_{D(o,10\ell)} f\right\rfloor
     \quad\text{if }\ell\le R,\ K\supset\mathbb B/2,\qquad
 d_0=0\quad\text{otherwise}.
\]
Define
\[
 \begin{split}
 L_{d_0}(p)&=c\int\sum_i\lambda_i(p(o_i)-p(o))(u_i-d_0)\,dA(o),\\
 \mathcal B_{d_0}(p)&=c\int p f_{\rm miss}\,dA
                         +L_{d_0}(p)-\sum_j p(q_j)l_j ,
 \end{split}                                                           \tag{4}
\]
with the same zero convention on the geometric correction. The variable o inside integrals denotes the ray. We claim the centered bound P254 (3) for (4), using any fixed failure power \(d>1\), logarithmic minimum radius sufficiently large, and tests through order two there.

Indeed take \(\nu\) the marked-list law with marks forgotten, and use inputs \(\nu\) and \(\nu(\cdot\mid A')\) in either order for an event with \(\nu(A')\ge\exp(-(\log n)^d)\). The geometric hypotheses of P254 §2 hold with exceptions of probability \(\exp(-(\log n)^{d+4})\) by T3 and T5, including the area estimate for short altitudes and fourth sites in T5 §3 at larger initial failure power. Each input retains these properties with negligible exceptions. In particular \(f,Y\) have logarithmic scaled Lipschitz bounds, \(\sup f\le\widetilde O(R)\) and on the fivefold disk \(|f-d_0|\le\widetilde O(\ell)\). Use first a mixing test \(p_1=p,\ p_2=1-p\) obeying P254 (6), and write \(d_1,d_2\) for the input records of the integer \(d_0\).

In the refined columns of P254 §3 the output first clock is \(p U_1+(1-p)U_2+p(d_2-d_1)\). Both input clocks in any contributing column are above their records for fine enough mesh. The entropy comparison in its (8) holds **with w** in the translation cost. To verify applicability, conditional on the records mix a small positive amount of the reference conditioned on the corresponding voids as there. This gives the two-sided density bounds for the conditional increasing quantiles on the same half-lines. The translation changes the exponential log reference by w times the column area times \(p(d_2-d_1)\), without changing the derivative of the quantile average in H196 (8). The record entropy costs \(O(\log n)\). The relative entropy against the reference before recording is at most \(z+(\log n)^d\) since the log density of \(\nu\) is at most z (the empty term gives \(F\ge-b\)). The cost of comparing the input log densities to the \(l_j\) is bounded by the relative entropy against \(\nu\), at most \((\log n)^d\). Thus the weighted chain rule, coarse cell replacement and removal of the small reference mixtures in P254 §3 have exactly the stated error budget for any fixed order.

The support comparison P254 (10)–(14) instead holds **with c** multiplying every integral on the reward side, including the translation. Its geometric content after dividing out the common coefficient is unchanged. The sufficient plane test R207 (2) uses the same W clock \(n(1-r^3)/3\). The term \(p(d_2-d_1)\) in the intercept costs a margin \(\widetilde O(n^{-2/3})\) only in the fourfold disk for \(\ell\le R\), of integrated size \(\widetilde O(1)\). The angular interpolation errors at the triangle and the fourth-site loss at threshold a logarithmic power divided by \(\ell\) use just the geometry already checked. The comparison uses the common output coefficient c by the variational lower bound \(F\ge c E_Q\int f_{\rm miss}\,dA-D(Q\Vert\mathsf P_\Lambda)\) for any output law Q.

Consequently the translation terms leave the residual
\[
                    (c-w)E\int p(d_2-d_1)\,dA .
\]
It is \(\widetilde O(1)\) since \(|c-w|=O_A(1/n)\), each record is \(\widetilde O(R)\) off negligible exceptions and zero when \(\ell>R\), and the area costs \(O(\ell^2)\). The full comparison therefore gives the one-sided inequality of P254 §5 up to logarithmic errors. Swapping the inputs proves both directions. The cutoff of I226 (7) used in P254 §2 allows signed tests by differencing two mixing tests, since the record is common for the disk. Applying the estimate to each deviation event proves the claimed tail bound centered at the mean for each order.

## 3. From deterministic order to marked information

Randomize the cell order by independent uniform priorities. At fixed n take a refinement with diameters tending to zero. A346 §4 at (8) gives the convergence
\[
       c\int p f_{\rm miss}\,dA-\sum_j p(q_j)l_j\ \longrightarrow\ I(p)
\]
in law and first two moments, also jointly for two independent lists given the same order, with independent limits. In that proof the reference is unchanged and the new density still depends continuously on hull volume for finite lists. The marked references converge weakly in probability under the coupling of occupied-cell priorities to actual marks. Completion ratios therefore converge by truncating the Poisson series at fixed n. Occupied log increments limit to \(\log\lambda_s(y)\), and the empty increments sum to \(\int p(\theta_y)(1-\lambda_s(y))\,d\Lambda\,ds\). Subtracting these from the new reward gives precisely the \(-\beta{\bf1}_{\mathbb B\setminus K}\) in (1). Bounds by a fixed polynomial in n and \(\#X\) hold uniformly over fine meshes, since each occupied log increment is bounded by z in magnitude and empty increments lie between zero and the cell mass. The correction \(L_{d_0}\) depends only on the unmarked lists. As in B369 §2 the two-copy statement makes the conditional mean given the order converge in second moment to the common mean. The tail bound therefore passes to \(I(p)+L_{d_0}(p)\), allowing an increase of the logarithmic threshold.

On good geometry, \(L_{d_0}(p)-C_1(p)-C_2(p)\) equals
\[
 c\int(f-d_0)\left(\sum_i\lambda_i(p(o_i)-p(o))-\tau\Delta p\right)dA .
\]
As in B369 §3 the parenthesis is \((T-\tau I_2):\nabla^2p+\widetilde O(\ell^{-3})\) on the participating doubled disk. The remainder integrates to a logarithmic error since \(|f-d_0|\le\widetilde O(\ell)\). For the main term subdivide the containing chart square dyadically down to side of order one. At side h, T5 (3) on indicator multiples of the deterministic Hessian gives absolute sum of the cell integrals of the tensor pairing at most \(\widetilde O(1/h)\), by Cauchy–Schwarz. The coefficients of the successive averages of \(f-d_0\) are \(\widetilde O(h)\). The same bound for the initial term and the pointwise Lipschitz bound for the finest remainder give total cost \(\widetilde O(1)\) off negligible exceptions and in expectation. This proves the first assertion of (2). A fixed smooth partition of unity handles global tests.
## 4. The radial correction

The predictor of A346 §3 still works. For each fixed s put \(m_s=\min(R,s^{-1/3})\) with \(m_0=R\). There is a past-measurable \(f_s^*\) with
\[
  \sup_o|f_s^*(o)-f(o)|\le L_s=(\log n)^C m_s                           \tag{5}
\]
off negligible probability uniformly in s. Use zero for \(s\le1/n\), and otherwise take nearest-center minima of earlier clocks over disks of radius \(m_s\) for a mesh \(m_s/2\), with ceiling default. On good geometry the earlier hidden intensity above the radial surface in a band of width \(m_s(\log n)^3\) on such a disk has mass at least \(c' s m_s^3(\log n)^3\). Use the void bound and T5 (2). This also works simultaneously for the marks of actual vertices by conditioning on the vertices and their marks. For hidden observations the Poisson formula conditional on the vertex list allows insertion at its own mark without changing the earlier history or f.

In particular
\[
 E\int(1+|u(y)-f(\theta_y)|)\,d|\mathfrak I|(y)
                                                 \le\widetilde O(n).   \tag{6}
\]
For the part of (1) without the explicit \(-\beta\) term, apply the proof of A346 (6). In the band \(|u-f_s^*|\le2L_s\) one integrates \(O(n(1+L_s)^2)\) with logarithmic losses since jumps with \(\lambda_s<\exp(-(\log n)^2)\) cost negligibly by predictability. Here \(\int_0^1 m_s^2\,ds\) is bounded. Below that band observations are negligible by (5) at actual marks, and so is the mean predictable mass. Above the band one uses \(-\lambda_s\log\lambda_s\le1-\lambda_s\le\Pr(y\notin K\mid\mathcal W_s)\). All omitted contributions can absorb polynomial weights. For the extra density term in (1) the cost is bounded by \(\widetilde O(\beta n R^2)=\widetilde O(R^2)\), since the missed clocks on good geometry lie below \(\widetilde O(R)\) and \(\Lambda=w\,dA\,du\). This proves (6).

Put \(\mathcal M=I-F\sigma\) for the angular signed difference. For smooth tests of radius \(\ell\) as in (2) through \(\ell\le R\), \(E|\mathcal M[p]|\le\widetilde O(\ell)\). Indeed the pressure fluctuation costs a logarithmic factor and \(L_{d_0}\) is \(\widetilde O(\ell)\) on good geometry by cancellation of the weighted linear angular term and the logarithmic oscillation of f on a face, as in A346 §4. Polynomial bounds handle the exceptions. Thus
\[
 E\sup_{\|g\|_\infty\le R,\ \operatorname{Lip}g\le1}|\mathcal M[g]|
                                                  \le\widetilde O(n)   \tag{7}
\]
in the scaled metric. To recall the argument of A346 (9), use symmetric rotational smooth averaging kernels \(K_\ell\) of radius \(\ell\), mass one in \(dA\), with \(\ell^2 K_\ell\) satisfying the test bounds. Then \(E\|K_\ell\mathcal M\|_{L^1(dA)}\le\widetilde O(n/\ell)\). Start with \(K_R\) and telescope to logarithmic size. Commutation gives \(K_{\ell/2}g-K_\ell g=K_{\ell/2}(g-K_\ell g)-K_\ell(g-K_{\ell/2}g)\), with inner differences bounded by \(\ell\). Each step costs \(\widetilde O(n)\). Use full variation from (6) at the last scale. These estimates apply simultaneously to the scaled Lipschitz ball.

Let \(D_0(o)=n(1-r(o))\), zero without half-ball inclusion. On good geometry
\[
     |n(1-|y|)-D_0(\theta_y)|\le C|u(y)-f(\theta_y)| ,
\]
using a bounded derivative through \(u\le n/4\) and the trivial bound for larger u. Also \(D_0\) has supremum \(\widetilde O(R)\), scaled Lipschitz constant \(\widetilde O(1)\), and \(D_0-f=\widetilde O(n^{-1/3})\). By (6),(7),
\[
 \int (1-|y|)\,d\Pi
  =n^{-1} E I[D_0]+\widetilde O(1)
  =n^{-1} F E\sigma[D_0]+\widetilde O(1)
  =2H+\widetilde O(1),
\]
using (1) of T5. To pass to the reciprocal radius, the expected signed measure \(\Pi\) has density \((1-\beta)\Pr(y\notin K)-\int_0^1 E[1-\lambda_s+\lambda_s\log\lambda_s]\,ds\) against \(\Lambda\) by predictability. Its absolute value is bounded by \(\Pr(y\notin K)\) since \(0\le1-\lambda+\lambda\log\lambda\le1-\lambda\) on \([0,1]\). This is negligible for \(1-|y|>\widetilde O(n^{-2/3})\) with a large enough logarithmic power by T5 (2), and \(|y|^{-1}\) is integrable. In the shell the quadratic Taylor error integrated against \(|\Pi|\) is \(\widetilde O(n^{-1/3})\) by (6). This proves the radial assertion in (2).

## 5. The first angular harmonic

Use the projective boost of A346 (2) along each orthonormal e, with parameter h and generator \(V_e(y)=e-(e\cdot y)y\). It preserves the ball and takes convex hulls to convex hulls. The log derivative of the pulled-back reference intensity is \(-4e\cdot y\), and the pulled-back list law has score \(-4e\cdot\Xi\) at zero, with \(\Xi\) in (1), by differentiating (4) of T5 and using \(\int_{\mathbb B} y\,d\Lambda=0\). The factor \(1-\beta\) stays fixed under this pullback. Both the marked probabilities and their predictable ratios are carried by the boost, as are the signed allocations when defined with the changed reference and the same \(\beta\).

Differentiate the expected I with test \(e\cdot\theta\) at zero, using the changed list law, reference and predictable ratios. The derivative of the ratio in its predictable integral cancels in expectation against the derivative of its log at observations, by predictability. Summing over the three e gives from the score and reference derivatives
\[
 -4E[\Xi\cdot I(\theta)]
 -4E\int_0^1\int |y|(\lambda_s(y)-{\bf1}_K(y)
                          -\beta{\bf1}_{\mathbb B\setminus K}(y))\,d\Lambda\,ds .
\]
Equivalently this derivative is the trace for \(T_{-h}y/|T_{-h}y|\) acting on \(\Pi\), namely \(-2\int |y|^{-1}\,d\Pi(y)\). Indeed the angular velocity is \(-({\rm Id}-\theta_y\theta_y^\top)e/|y|\). Differentiation is legitimate by the fixed-parameter bounds of Q370 §2. Explicitly after pullback the intensity log derivatives are bounded, the log density derivative uses these integrated over a fixed hull plus a linear bound in the count from the reference, and the conditional completion series and the series with one distinguished point differentiate absolutely at each fixed n. The ratios stay between positive bounds at fixed n. The angular difference quotient is bounded by \(C/|y|\), integrable by the preceding density bound.

By predictability and conditional Poisson filling, the part of the second integral without \(-\beta\) has expectation \(x-a\). The additional term is
\[
       -\beta E\int_{\mathbb B\setminus K}|y|\,d\Lambda
                     =-3(b/n)H+\widetilde O(n^{-1/3}),
\]
by the shell in T5 (2). Hence by (2) and T6 (3),
\[
              E[\Xi\cdot I(\theta)]
                     =F/2-x+(2+3b/n)H+\widetilde O(1).                \tag{8}
\]

For each \(C_j\) use the forward score, which has opposite sign. Thus \(4E[\Xi\cdot C_j(\theta)]\) is the expected trace of the forward derivative of the correction, with c and \(\tau\) fixed. Use the minimum-support cutoff of Q370 §3, zero through \(2/3\), one above \(3/4\), before differentiating. It costs negligibly in this identity by T5. Its Lipschitz and moving-triangle bounds apply since on that support the hull contains a fixed ball and the motions preserve incidence. Polynomial domination is sufficient on the omitted lists. Here are the leading terms with the altered coefficients.

For \(y=r o\) on the radial surface the velocities of \(o,f\), the logarithmic area derivative and the weight derivatives are Q370 (6)–(7), namely
\[
 \begin{split}
 \dot o&=(I-oo^\top)e/r,\quad \dot f=-d(r)(o\cdot e),\quad d(r)=n r^2(1-r^2),\\
 j_e&=-2(o\cdot e)/r+e\cdot\nabla_1(1/r),\\
 \dot\lambda_i&=\lambda_i e\cdot
                 \left(o_i/r_i-\sum_j\lambda_j o_j/r_j\right).
 \end{split}
\]
Here \(\nabla_1\) is the unit gradient and \(r_i=|y_i|\). T5 ensures \(|o_i-o|,|\nabla_1(1/r)|\le\widetilde O(n^{-1/2})\), \(|r_i-r|\le\widetilde O(1/n)\), \(u_i-f=\widetilde O(1)\), \(d(r)=2 f+\widetilde O(n^{-1/3})\) and the corresponding vertex bound. As in Q370 §4 all derivatives of the first integrand other than the clock derivative cost \(\widetilde O(1/n)\) per scaled area in trace. In particular the angular difference has derivative trace \(2/r_i-2/r\), and pairing it with the area derivative uses \(1-o_i\cdot o=|o_i-o|^2/2\). The clock derivative contributes \(-(d(r_i)+d(r))(1-o_i\cdot o)=-2 f|v_i|^2/n+\widetilde O(1/n)\), with \(v_i=\sqrt n\,\operatorname{proj}_{o^\perp}o_i\). Also
\[
              E\int f\operatorname{tr} T\,dA
                        =2\tau E\int f\,dA+\widetilde O(n).
\]
Indeed on dyadically subdivided cube faces at scaled side h the absolute sum of integrals of \(\operatorname{tr}T-2\tau\) is \(\widetilde O(n/h)\) by T5 (3) and Cauchy–Schwarz. Average differences of f cost \(\widetilde O(h)\) through unit side, with the same bound at the initial fixed subdivision by T5 (2). This proves the estimate as in Q370 (8).

For \(C_2(\theta)=-(2c\tau/n)\int f o\,dA\) the angular and area traces cancel. The remaining integrand inside this prefactor has derivative trace \(-d(r)\). Therefore
\[
 \begin{split}
 4E[\Xi\cdot C_1(\theta)]&=-\frac{4c}{n} E\int f\operatorname{tr}T\,dA
                                      +\widetilde O(1)=-4H+\widetilde O(1),\\
 4E[\Xi\cdot C_2(\theta)]&=\frac{4c\tau}{n}E\int f\,dA
                                      +\widetilde O(1)=2H+\widetilde O(1).
 \end{split}
\]
Here \(2c\tau=\rho+O(n^{-1/3})\) by T6 (3), sufficient since \(H=\widetilde O(R)\). All terms are grand expectations. In particular (8) gives
\[
                    F-2x=-3(1+2b/n)H+2P(n,b)+\widetilde O(1).         \tag{9}
\]

## 6. Integration

The absolutely convergent list series gives \(nF_n=2x,\ F_b=-3H/n\). Substituting in (9) yields the first line of (3). On \(b(t)=t^2/n_0-t\) one has \(t b'(t)=t+2b(t)\) and \(0\le b(t)/t\le A\) from \(n_0\) through n. Thus the derivative of \(F(t,b(t))/t\) equals \((-2P(t,b(t))+\widetilde O(1))/t^2\). Integrate to get (3), using \(n(1/n_0-1/n)=b/n\). For integration one may keep common fixed logarithmic exponents in all good events along the compact band of parameters, so that all terms, including the tensor means, are measurable by their finite-list formulas. The characteristic ends at the unweighted activity of parameter \(n^2/(n+b)\), which at \(b=n\) is \(n/2\). The covariance term in (3) is the remaining estimate.

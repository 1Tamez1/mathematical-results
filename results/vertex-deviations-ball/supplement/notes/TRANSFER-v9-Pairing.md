# TRANSFER T9 · Boundary flux and conditional jumps with a scalar volume charge

26 December 2026. Use TRANSFER T7 (1)–(3) with the scalar grand law in the solid three-ball. In particular use the grand parameter n, intensity \(d\Lambda=w n^2\,dy\) against ordinary volume, \(w=e/((4\pi/3)12\pi c_3)\) in the labelled convention, \(z=\Lambda(\mathbb B)\), \(0\le b\le An\) with A fixed and \(\beta=b/z\). The successful list Y has count factorials and charge \(e^{-bD_K}\), with \(D_K\) the missing volume fraction of its hull K. The marked lift X uses the hidden intensity \({\bf1}_K\Lambda\) and independent uniform marks. Write \(\theta_y=y/|y|\) with null zero sites ignored, \(d(x,x')=\sqrt n|x-x'|\) on directions, \(dA\) for area at radius \(\sqrt n\). Use
\[
 R=n^{1/3},\quad m=m_s=\min(R,s^{-1/3}),\quad m_0=R,\quad
          \Xi=\sum_{y\in X}y-(1-\beta)\int_K y\,d\Lambda.
\]
Use the entire observed past \(\mathcal W_s=X_{<s}\) with marks and without vertex labels. The corrected B, pressure F and pairing \(P(n,b)=E[\Xi\cdot B(\theta)]\) are those of T7. Tildes allow fixed logarithmic factors. Negligible means smaller than every inverse polynomial in n.

## 1. Statement

For each \(\epsilon>0\), uniformly at these charges,
\[
 \boxed{
 \begin{split}
             |P(n,b)| &\le O_{A,\epsilon}(n^\epsilon),\\
 F(n,b)-\frac n{n_0}F(n_0,0)&=O_{A,\epsilon}((b/n)n^\epsilon),
                \qquad n_0=\frac{n^2}{n+b},\\
             E\#Y&= n+O_A(R).
 \end{split}}                                                         \tag{1}
\]
The last estimate centers at n only within its stated error. No logarithmic or constant correction for proportional charge is identified.

Use T1 (2) at one extra point, T5 (1)–(4) including support and moment bounds, T6 (1)–(2), T7 (1)–(5) and T8 (1) with its proof. We extend the two-time prediction, covariance and jump proofs in CELL L371 §§2–4, J372 (1)–(7), J373 §§2–4, S374 §§2–5, A375 §2 and W395 §§2–5. The recentering principle is W395. Here conditional integration of a constant translation gives the shifted motion directly, with a different wall mass for nonzero charge.

## 2. Two observation regions and times

Let \(R_y=\exp(-(1-\beta)\Lambda(\operatorname{conv}(K,y)\setminus K))\), \(R_{y,z}\) the analogous two-site ratio and \(\lambda_s(y)=E[R_y\mid\mathcal W_s]\). Use the same definitions for sites on the boundary. The following consequences of L371 apply at this charge.

* \(R_y\) can be computed to negligible first moment error from a fixed logarithmic neighborhood of \(\theta_y\), uniformly for deterministic y. For two sites at scaled directional distance at least \(n^\delta\), fixed \(\delta>0\), \(E|R_{y,z}-R_yR_z|\) is negligible.
* For \(0\le s\le u\le1,\ m_s n^\delta\le l\le\sqrt n/100\), replace \(\lambda_u(y)\) by the conditional mean of \(R_y\) given \(\mathcal W_s\) and the observations through u inside the disk of radius l about \(\theta_y\). The first moment error is negligible uniformly.

Indeed on T5 geometry the support h at o and radius there differ by at most \(L^2/n\), with h Lipschitz of constant \(L/n\) in scaled distance for a fixed logarithmic power L. Use the proof of L371 (5) or T8 §4. If \(|y|>h(o)+Q/n\) at \(o=\theta_y\) for a sufficiently large logarithmic power \(Q\gg L^2\), the added volume is at least \(c' Q/n^2\) by the cone over the disk of radius \(c''/\sqrt n\) at axial height \(h(o)-Q/(4n)\) in K as in L371 §4. This still gives negligible ratio since \(1-\beta\ge1/2\). Otherwise y cannot improve a support farther than a logarithmic distance, by the quadratic loss in the dot product compared with the support Lipschitz bound. The new supporting maximizers are still logarithmically close to their normals. The radial minima argument of T8 §4 thus localizes the change, unchanged elsewhere, also for the simultaneous pair of separated insertions. This proves the first assertion and applies to incident faces and vertex membership away from the insertion.

For the second assertion use T8 with the shared observation changed to the indicated two times as in L371 §§2–3. To verify that use, take inner radius \(l/4\) and outer radius \(3l/4\) and all intervening gaps within the disk. When \(1-u\ge(\log n)^{-B}\) the gap has constant free probability \(1-u\). The changed coloring outside the disk does not alter any free gap transition or the entropy proof conditioned on the coloring and observed data. The prefix comparison, available area and permutation estimates in T8 §3 need the lower bound on the free fraction only inside the gap. The common predictor can use just the time-s observation everywhere, giving the same \(m_s\) bound in that proof. Mark subdivisions within observed intervals are independent before bias, and full marginal estimates survive the polynomial biases. The replica argument uses independent color decisions at the finitely many distinct reference sites, with probability depending on the side of the disk, whose circle has zero measure. Thus T8 (4) and its nested iteration hold for this observation, conditioning also on all data beyond \(3l/4\) in the extended prediction.

When \(1-u<(\log n)^{-B}\) take the two free completions given the changed observation as in L371 §3. Only in the annulus from \(l/3\) to \(2l/3\) use the revealed hull with the quarter ball adjoined. Its level there differs logarithmically in clock units from either full hull by retained hidden sites about that annulus. Active points outside it lie in the logarithmic strip there except with negligible probability. The same simple-path bound as T8 §3 uses only \(2(1-u)\Lambda\) for the union factorial bound in the annulus. Exchange free labels through \(l/2\), moving each active component meeting that region as a whole. Use the exchange only if the product density is unchanged, an involution since the proposal depends only on the unlabeled data and the past. This test passes on good geometry with no long paths. On each support neighborhood near the cut only one active component can occur, and inactive sites interior to the augmented observed hull cannot be needed as maximizers since both completions contain the half ball. Thus the original nearby maximizers for the two local supports are available after a common permutation on each such neighborhood. The local support and radial tests of T8 §4 imply pointwise equality of the unordered pair of radii, preserving the exponent with coefficient \(1-\beta\). Away from the cut all data locally are exchanged or retained. This proves integrated conditional independence to negligible error in the required prediction. Projection from the extended exterior prediction onto \(\mathcal W_u\), and the first assertion, prove the second assertion in both cases.

## 3. Pressure jumps

Let \(E^-\) denote expectation given \(\mathcal W_s\). In \(E^+\) weight the completion by \(R_y/\lambda_s(y)\) and insert y at time s. Write \(J_s^y=E^+-E^-\) and use the measure \(d\mathcal M_s\) integrating against \(\lambda_s(y)d\Lambda(y)\) with expectation over the past, \(d\mathcal M=d\mathcal M_s\,ds\). For any terminal statistics of polynomial growth in n and count,
\[
         \operatorname{Cov}(H,G)=\int J_s^y H\,J_s^y G\,d\mathcal M .    \tag{2}
\]
The proof of J372 applies since the density is positive and bounded above and below at fixed n, with the displayed insertion ratio, independent of marks. Between jumps the derivative of the conditional expectation from its completion series is \(-\int\lambda_s(y)J_s^y H\,d\Lambda(y)\). Taking the product and using T7 predictability leaves just (2). All fixed positive jump moments have polynomial integrals even on a single slice by Jensen and cancellation of the \(\lambda_s\) denominator. The identity
\[
 \int E[R_y G(s,y,X+\delta_{(y,s)})]\,d\Lambda(y)\,ds
                         =E\sum_{(y,s)\in X}G(s,y,X)                   \tag{3}
\]
follows by distinguishing one site. At fixed s the right side instead resets the distinguished mark to s while keeping others. In particular J372 (3)–(4) holds with the same requirement of a terminal bound both for deterministic indices and simultaneously at actual sites when using integrated jump estimates.

Fix \(0<\eta<1/24\), take r the first dyadic power at least \(m n^\eta\), and use \(u(y)=n(1-|y|^3)/3\) for the clock. With \(l_0\) a sufficiently large logarithmic power define
\[
     \mathcal N=\{|u(y)-f_s^*(\theta_y)|\le 2l_0m\},\quad
     o=\theta_y,\quad P_o=I-oo^{\mathsf T}.
\]
This set has \(\mathcal M_s\)-mass \(O(n l_0 m)\) since \(d\Lambda=w\,dA\,du\). The shallower complementary part has negligible mass uniformly by (3) and T7 (5). Indeed a distinguished vertex with reset mark keeps the conditional hidden net estimate, and for a hidden site insertion at s affects neither the earlier past nor the hull. The same reasoning gives the predictor bound for the inserted expectation under \(\mathcal M_s\). On the deeper complementary part the expectation of \(1-\lambda_s(y)\) with that indicator is negligible uniformly, by T7 (5) and \(R_y=1\) on \(y\in K\).

Write \(J=J_s^y B(\theta)\). Then
\[
 \int_{\mathcal N^c}|J|\,d\mathcal M=\mathrm{negl},\qquad
 |o\cdot J|\le\widetilde O(r^2/n),\qquad
 |P_o J|\le\widetilde O(r/\sqrt n)
               \quad\text{off negligible }\mathcal M\text{-measure}.   \tag{4}
\]
For the proof first test B on a deterministic smooth p vanishing within r of o, with \(\sup(|p|+|\Delta p|)\) polynomial. The static terms now include
\[
  -\int({\bf1}_K+\beta{\bf1}_{\mathbb B\setminus K})p\,d\Lambda
                        +C_1(p)+C_2(p).
\]
Here p in a volume integral is evaluated on directions. On good geometry these terms are recovered beyond \(r/2\) by local faces and radii at anchors beyond \(3r/4\), using the recovery of §2. For any such statistic H,
\[
 \lambda_s(y)J_s^y H
   =\operatorname{Cov}(R_y,H\mid\mathcal W_s)
                  +E^-[R_y(H(X+\delta_{(y,s)})-H(X))].                \tag{5}
\]
The first term is negligible in first norm by T8 (1) with \(\delta=\eta/2\) and local versions. The second is negligible by §2. On failures use polynomial moments, available also for local versions with bounded defaults.

The earlier predictable terms are fixed and the direct jump is zero. For the future predictable integral and signed jumps, use \(\phi(a)=a(1-\log a)\) with \(\phi(0)=0\). At time \(v'>s\) and site z, the pre-insertion integrand in conditional expectation, apart from p and the reference, is \(E^-\phi(\lambda_{v'}(z))\) by predictability. With the insertion the later intensity ratio on the original histories is \(\lambda_{v'}^+(z)=E[R_{y,z}\mid\mathcal W_{v'}]/\lambda_{v'}(y)\) by the completion series. The difference multiplied by \(\lambda_s(y)\) is
\[
 \operatorname{Cov}(R_y,\phi(\lambda_{v'}(z))\mid\mathcal W_s)
   + E^-[\lambda_{v'}(y)
               (\phi(\lambda_{v'}^+(z))-\phi(\lambda_{v'}(z)))] .
\]
For the first term use §2 at z with radius \(r/4\), then T8 at time s. For the second use the separated pair estimate of §2 and T8 at time \(v'\) since \(m_{v'}\le m\). The function \(\phi\) is \(1/2\)-Hölder, and the factor \(\lambda_{v'}(y)\) cancels any denominator before applying the square-root bound. This proves negligible first norm in both terms. It proves negligible integrated absolute jump for remote p. On the deep side the same argument works for coordinate tests without separation by subtracting one from \(R_y\) in the covariances and using \(R_{y,z}=R_z\) on \(y\in K\). The direct jump costs negligibly by \(-\lambda_s\log\lambda_s\le1-\lambda_s\). The shallow side follows by the moment bounds.

Finally \(B(1)=F\) identically. Subtract the constant vector o and localize with a smooth cutoff \(\chi\) of \(d(o,\cdot)^2/r^2\), one through r and zero beyond \(2r\). The remaining tests \(\chi\,o\cdot(\theta-o)\) and \(\chi P_o(\theta-o)\) satisfy T7 (2) at radius \(3r\) with respective factors \(C r^2/n,\ C r/\sqrt n\) by the chord identity. The centered terminal bounds hold simultaneously for every o and all dyadic radii used, by a sufficiently fine polynomial net as in J373 §4. Indeed the tests with their Laplacians have polynomial derivatives in o, and B has polynomial norm against \(\sup(|p|+|\Delta p|)\) on \(\#X\le n^4\) since \(e^{-z}\le\lambda_s\le1\). This count exception is negligible by T5. Thus (3) and the J372 actual-site bound apply, proving (4) integrated over time.

## 4. A translated motion

We prove at each deterministic s that
\[
 \int_{\mathcal N}\!
    \left(|o\cdot J_s^y\Xi|+\frac{\sqrt n}{r}|P_o J_s^y\Xi|\right)
                          d\mathcal M_s\le\widetilde O(n m n^{3\eta}). \tag{6}
\]
Call observed sites red, including y under \(E^+\), and future sites blue. For a velocity V put
\[
  Q_V=w n^2\sum_T\frac{|T|}{3}\sum_{q\in T,\ {\rm red}} N_T\cdot V(q)
\]
over triangular facets with outward normal \(N_T\), using zero below four points. For a fixed unit e and skew matrix A' write \(g(q)=e\cdot q,\ V(q)=e-g(q)q-A'q\). By the projective pullback in T7 and S374 §2,
\[
    4(e\cdot J_s^y\Xi-g(y))=(1-\beta)J_s^y Q_V .
\]
Indeed the log derivative of the conditional rate under that pullback is \(-4e\cdot J_s^y\Xi\) by the difference of the two conditional scores. Its reference contributes \(-4g(y)\). In the ratio of the two completion integrals move the red coordinates only, leaving the integration over the future in the original coordinates. The exponent derivative there is \(-(1-\beta)Q_V\). These identities hold jointly on a fixed basis so bounded choices may depend on the past and y.

Let \(d\Lambda_\partial(x)=w n^2\,dS(x)\) on the sphere with ordinary surface area. Write \(Q_e\) for the constant translation field. Then
\[
 \begin{split}
   (1-\beta)E^\pm Q_e
       &=(1-s)E^\pm\int (e\cdot x)R_x\,d\Lambda_\partial(x),\\
          E\int R_x\,d\Lambda_\partial(x)
       &=3E[\#X-(1-\beta)\Lambda(K)]
         =3(E\#Y+\beta E\Lambda(K))=O_A(n).                           \tag{7}
 \end{split}
\]
For the first identity translate all points together. The total volume derivative is zero. At fixed red data integrate the blue coordinate derivatives of the completion density, proportional to \(\exp(-(1-\beta)\Lambda(K))\), over the ball. The summed derivatives give precisely \((1-\beta)E^\pm Q_e\) by zero total derivative. Selecting each boundary coordinate and integrating its future mark gives the first line. Instead use the field \(q\mapsto q\) on all sites with no past for the second line. Its divergence is three and the total derivative of \(\Lambda(K)\) is \(3\Lambda(K)\). The final equality uses the unchanged hidden intensity and T5 (1). For these differentiations the volume is Lipschitz in site positions by the parallel enlargement bound on bounded sets. Its partial derivative is the interpolated normal velocity on actual facets almost everywhere by signed tetrahedral volumes. Coordinate integration with continuous boundary values and the absolutely convergent factorial series at fixed n justify the boundary terms, including lists with fewer than four sites.

Clip \(f_s^*(o)\) into \([0,LR]\) for a sufficiently large logarithmic power L and put \(a=(1-3\,\operatorname{clip}(f_s^*(o))/n)^{1/3}\). Take \(e=o\) with \(A'=0,\ d_e=1\), or either measurable unit tangent basis vector at o with
\[
         A'q=a((o\cdot q)e-(e\cdot q)o),\qquad d_e=r/\sqrt n .
\]
With \(V_a(q)=a^2e-g(q)q-A'q\), the exact recentering is
\[
  4(e\cdot J_s^y\Xi-g(y))=(1-\beta)J_s^y Q_{V_a}
        +(1-a^2)(1-s)J_s^y\int(e\cdot x)R_x\,d\Lambda_\partial(x).     \tag{8}
\]
Use the same cutoff \(\chi\) at the red sites and boundary directions. The discarded part of the red sum costs negligibly in integrated absolute value by (5), T8 and §2, because all remote incident facets are both locally recovered and unchanged by the allowed insertion. For the remote surface integral use
\[
      \lambda_s(y) J_s^y R_x
          = E^-[R_{y,x}]-\lambda_s(y)\lambda_s(x).
\]
This is negligible in first norm by the separated ratio estimate and T8. The bounded past-dependent coefficients may be taken outside the conditional differences on a fixed basis.

On the retained disk \(|e\cdot x|\le 2d_e\). The absolute cost of the surface contribution in (8) divided by \(d_e\) and integrated over \(\mathcal N\) is \(\widetilde O(nm r^2 R/n)\). Indeed the two positive expectations of \(\int\chi R_x\,d\Lambda_\partial\) after multiplication by \(\lambda_s(y)\) are bounded by \(E^-\int\chi R_x\,d\Lambda_\partial\) since \(R_{y,x}\le R_x\). Integrate y first at each x with the past fixed. Its scaled area is \(O(r^2)\) and clock length \(O(l_0 m)\). Use (7) and \(1-a^2\le\widetilde O(R/n)\). Since \(r\le 2m n^\eta\), this fits \(\widetilde O(nm n^{2\eta})\).

For each local vertex \(q=\ell\theta\) off negligible integrated exceptions, \(|\ell-a|\le\widetilde O(r/n)\) by the predictor, shell and scaled Lipschitz bounds, under both completions by (3). Thus
\[
         |\theta\cdot V_a(q)|=|a^2-\ell^2|\,|e\cdot\theta|
                              \le\widetilde O(d_e r/n).
\]
For radial e the tangent component is \(O(r/\sqrt n)\). For tangent e the field at \(a\theta\) is \(a^2[(1-o\cdot\theta)e+(e\cdot\theta)(o-\theta)]\), of norm \(O(r^2/n)\), with change \(\widetilde O(r/n)\) at q. Multiply the tangent bounds by \(|N_T-\theta|=\widetilde O(n^{-1/2})\). The local red sum thus costs \(\widetilde O(d_e r)\) per red vertex since the incident area per vertex is \(\widetilde O(1/n)\) by T5–T6. For their number \(N_{\rm r}\) within \(2r\),
\[
 \int_{\mathcal N}(E^++E^-)N_{\rm r}\,d\mathcal M_s
                   \le\widetilde O(nm(s r^2+1/m)).
\]
For \(E^-\) integrate y first and use \(E\#Y_{\rm red}=s E\#Y\). Under \(E^+\) use the fixed-time version of (3). A distinguished hidden point is integrated by its conditional Poisson intensity with no change to the hull or past. For a distinguished vertex count itself once and its other red neighbors in conditional mean with factor s using T6 (2). This proves the bound as in S374 (6). The resulting red cost divided by \(d_e\) is \(\widetilde O(nm n^{3\eta})\) since \(s m^3\le1\). Including \(|g(y)|\le d_e\) proves (6).

## 5. Conclusion

In (2) take \(\Xi\) and \(B(\theta)\) componentwise and sum. Isotropy centers \(\Xi\). By polynomial jump moments and (4), the complementary and exceptional sets cost negligibly. The retained cost is at most
\[
 \widetilde O\!\left(\int_0^1\frac{r^2}{n}\,n m n^{3\eta}\,ds\right)
    \le\widetilde O\!\left(n^{5\eta}\int_0^1 m^3 ds\right)
                           =\widetilde O(n^{5\eta}),
\]
using radial and tangential components separately. Arbitrarily small \(\eta\) gives the pairing bound. Integrate T7 (3) along its characteristic, where \(0\le(t^2/n_0-t)/t\le A\) and \(n\int_{n_0}^n dt/t^2=b/n\). Finally \(E D_K=O_A(n^{-2/3})\). At \(b=0\) and count j use T1 (2) with one extra point for the mean missing fraction \(O(j^{-2/3})\), and outside \(j\in[n/2,2n]\) use T5's negligible count tails. At fixed n the mean is nonincreasing in b by the variance identity. Thus \(nF_n=2E\#Y=2n+O_A(R)\) by T7 (3), T5 (1) and the pairing estimate with \(\epsilon<1/3\).

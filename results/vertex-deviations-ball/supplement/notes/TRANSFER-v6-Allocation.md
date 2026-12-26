# TRANSFER T6 · Angular allocation under a missing-volume charge

26 December 2026. Work in the scalar grand law of TRANSFER T5, before count conditioning. Thus \(d\Lambda=w n^2\,dy\) against ordinary volume, \(w=e/(v\,12\pi c_3)\) in the labelled convention, \(v=4\pi/3\), and the list weight on successful vertices is \(\exp(-b(1-\mu(K)))\), with \(\mu\) normalized volume, K the hull, n real large and \(0\le b\le An\). Let M be the vertex count, \(x=EM\), \(\rho=1/(4\pi)\), \(R=n^{1/3}\), \(\sigma\) area probability. Write \(\theta_y=y/|y|\) with null zero sites ignored, and \(N_\phi=\sum_y\phi(\theta_y)\) on the vertex list. Use T5 notation for \(Y=n(G_K-1)\) and the tensor of angular triangles T with \(E T=\tau I\). Put
\[
  f(o)=n(1-r_K(o)^3)/3,\qquad
  H=\tfrac n3 E(1-\mu(K)),\qquad a=E\sum_y(1-|y|),
\]
with \(r_K\) the radial value and \(f=0\) unless \(K\supset\mathbb B/2\). The tilde allows fixed logarithmic powers.

## 1. Statements

Uniformly at this scalar charge, for each fixed \(d>1\), outside probability at most \(\exp(-(\log n)^d)\) we have
\[
 \boxed{
 |M-x|\le\widetilde O(\sqrt n),\qquad
 \sigma(E_y)=1/M,\quad \sup_{o\in E_y}|o-\theta_y|
                          \le\widetilde O(1/\sqrt n)
 }                                                                      \tag{1}
\]
for a measurable partition \((E_y)\) of the sphere up to null sets. In particular for every unit-sphere chord disk of radius \(0<s\le2\) and each \(|\phi|\le1\) supported there with unit-chord Lipschitz bound \(1/s\), and also for the indicator of the disk, simultaneously
\[
             |N_\phi-x\textstyle\int\phi\,d\sigma|
                           \le\widetilde O(1+\sqrt n\,s).              \tag{2}
\]
One also has
\[
 \boxed{
  a=H+\widetilde O(1),\qquad
  2w\tau=\rho x/n+\widetilde O(n^{-2/3})=\rho+O(n^{-1/3}).
 }                                                                      \tag{3}
\]
The mean x in (1)–(2) is the actual weighted mean. Only \(x=n+O(n^{2/3})\) from T5 (1) is required. In (2) x may in particular be replaced by n for \(s\le n^{-1/6}\), since \(n^{2/3}s^2\le\sqrt n\,s\) there.

Use T3 (1) with its face and angular counts, T5 (1)–(4) including the event and moments, CELL A119 §2, L192 (6),(10) and the contact calculation, C236 §§3–4 including (5)–(8), C240 §§2–4 including (4)–(9) and the deterministic transport, and S311 §2 for the geometric calculation at (6).

## 2. Weighted radial flux

At a fixed count take a product field V tangent on the outer sphere in each argument. Use the regularity of A119 §2 or the sectorwise Lipschitz radial fields of C236 §3. Write \(\dot\mu_V(K)\) for the directional derivative of the volume fraction under the motion of the list. The extra negative divergence term after weighting is
\[
                              -b\dot\mu_V(K).                           \tag{4}
\]
This follows from the chain rule inside the successful region. The weight is Lipschitz at fixed parameters by the Hausdorff volume bound, so the coordinate integration of A119 applies. At ordinary boundary contact one extra site lies in the relative interior of a triangular facet of the other points. The weight is exactly that of the shorter hull by continuity. The boundary measure and normal interpolation are unchanged, and the extra factorial cancels the choices of contact label as in L192 (6),(10). Thus in the grand identity only (4) is added to the negative divergence, with the original contact multiplier \(w n^2\). The exceptional contacts and the angular interfaces of a radial field give zero contribution for the reasons in A119 §2 and C236 §3. For each fixed n, sums converge by polynomial bounds in the count and the factorial series.

Use in §3 the C236 radial field \(V(y)=y(q(y)-m_o)\phi(\theta_y)\), with \(q=|y|^{-1}-1\) near the sphere, smoothly extended to be nonnegative and constant near zero. The minimum \(m_o\) is taken over 1 and the q values in the fourfold cap on the list under consideration. It uses the longer list in a contact integral. Take a smooth test supported in a cap of radius \(100l\le s\le1/100\) with derivatives of orders \(j=0,1,2\) at most \(C_j s^{-j}\) in unit metric, where \(l=(\log n)^m/\sqrt n\) is the angular mesh in the good event of T5. On the good event, including T5 (2), we have the bound
\[
                     b|\dot\mu_V(K)|\le\widetilde O_A(\sqrt n\,s).      \tag{5}
\]
Indeed the displacement magnitude is at most \(\widetilde O(n^{-2/3})\). Only facets incident to a moving vertex contribute to the first variation of volume. They lie over the doubled cap by the face bound and have total physical area \(O(s^2)\) since \(h_F dS=|y|^3 d\omega\) there with \(h_F\ge1/2\) the support, and \(d\omega\) ordinary spherical area. On each facet the normal velocity is the physical barycentric interpolation of vertex velocities. This follows by differentiating its plane at a fixed barycentric combination, and integration gives the volume derivative, equivalently by the oriented tetrahedron formula and cancellation across edges. General position holds almost surely. Hence (4) costs at most \(\widetilde O_A(n^{1/3}s^2)\) as needed. On arbitrary lists the derivative is bounded almost everywhere by a constant times the maximum displacement speed, by the volume bound. Minimum ties in the constant continuation have zero derivative and other ties are null.

## 3. Angular counts and transport

Choose \(p=\lceil(\log n)^{d+2}\rceil\) and use exception powers above \(d+6\) in the premises, increasing the mesh power for these fixed choices. Polynomial losses raised to \(O(p)\) on removed events cost less than every inverse polynomial by T5 §2. Use \(U=N_\phi-E N_\phi\). By C236 (5) with (4) included the weighted negative divergence of the radial field is \(N_\phi+\mathcal E_1\) with \(|\mathcal E_1|\le\widetilde O_A(\sqrt n s)\). This includes the derivative of the minimum at the minimizing site. Let \(dJ\) and J be the signed contact measure and its integral, using the original intensity,
\[
 dJ(y)=w n^2 h_F\left(B(y)-\sum_{i\in F}\lambda_i^{\rm phys} B(y_i)\right)dS(y),
       \qquad B(y_i)=(q(y_i)-m_o)\phi(\theta_{y_i}),
\]
on each facet F with contact y, using the same scalar coefficient rule at y, the longer-list minimum, and physical barycentric weights. Use zero for lists having fewer than four sites. On the good event,
\[
          |J-EJ|\le\widetilde O(\sqrt n s),\qquad
                       \int|dJ|\le\widetilde O(n s^2).
\]
In fact the geometry of T3 and T5 implies (4) in C240 for the unit-metric gauge error, including its oscillation \(\widetilde O(s/\sqrt n)\). The contact does not change the local minimum on contributing triangles, since its norm is at most the maximum of the incident norms. Thus the deterministic interpolation estimate C236 (8) and the projection calculation there replace J by \(w n\int \phi\,\operatorname{tr} T\,d\omega\) at integrated absolute cost \(\widetilde O(\sqrt n s)\). This tensor integral has the same fluctuation bound from T5 (3) at radius \(2\sqrt n s\). Its absolute integrand has integral \(\widetilde O(n s^2)\), giving both assertions, since omitted expectations cost negligibly. Off the event all terms have polynomial bounds using the bounded field and surface area at most \(4\pi\).

Use the weighted divergence first on the field alone and then multiplied by \(U^{2p-1}\), which has zero radial derivative. Exactly as in C240 (7),
\[
 \begin{split}
 E N_\phi+E\mathcal E_1&=EJ,\\
 E U^{2p}
 &=E[U^{2p-1}(J-EJ-\mathcal E_1+E\mathcal E_1)]\\
 &\quad +E\int[(U+\phi(\theta_y))^{2p-1}-U^{2p-1}]\,dJ(y).
 \end{split}
\]
With \(X=\|U\|_{2p},\ H_0=\sqrt n s\ge1\) this implies
\[
 X^{2p}\le\widetilde O(H_0 X^{2p-1}+H_0^2(X+C)^{2p-2})+o(1).
\]
The increment uses the deterministic bound \(C p(|U|+C)^{2p-2}\). For \(X\ge p\) divide by \(X^{2p-2}\), using \((1+C/X)^{2p}\le e^{2C}\), and otherwise use \(X<p\). This gives \(X\le\widetilde O(\sqrt n s)\). A finite smooth partition gives \(\widetilde O(\sqrt n)\) for bounded smooth tests on the whole sphere with bounded first two derivatives, in particular the count.

Use the smoothing and tangent flux \(K_s,V_s\) of C240 §3 with \(100l\le s\le4\). By rotational invariance the kernel sum has expectation x and the flux sum zero. For small s their products by \(s^2\) are the just-treated tests. Thus on a deterministic \(n^{-10}\)-mesh in center and scale, Markov at enlarged logarithmic thresholds gives \(|M-x|\le\widetilde O(\sqrt n)\), and after dividing the sums by M,
\[
                     |\rho_s-1|+|j_s|\le\widetilde O(1/(\sqrt n s)).
\]
Here \(\rho_s,j_s\) denote the normalized density and flux of C240, and the same bounds hold between mesh values by the kernel derivative estimates of its §3. The lower bound \(M\ge n/2\) follows on the event from T5 (1). The budgets give the asserted probability after union over the polynomial mesh. No estimate of \(x-n\) by \(\widetilde O(\sqrt n)\) is needed. The deterministic flow of C240 (8)–(9) now applies from sufficiently large \(s_0=(\log n)^{C'}/\sqrt n\) to 4, with \(\rho_s\ge1/2\) and total displacement at most \(\widetilde O(1/\sqrt n)\). It sends the equal mass kernels to area probability. Splitting their common cap atoms by nonatomicity gives (1). The cap boundary and Lipschitz comparison in C240 §4 with \(|M-x|\) gives (2).

## 4. Mean depth and mean tensor

At each vertex direction the radius is that of the hull. The scaled Lipschitz norm of f is logarithmically bounded by T5 (2), so replacing the value at a vertex by its own cell average costs only \(\widetilde O(1)\). Also \(1-r=f/n+O((1-r)^2)\) at each such vertex. Consequently on the good event
\[
               \sum_y(1-|y|)=\frac Mn\int f\,d\sigma+\widetilde O(1)
                                 =\int f\,d\sigma+\widetilde O(1).
\]
The last step uses \(M/n=1+O(n^{-1/3})\) by (1) and T5 (1), and \(\sup f\le\widetilde O(R)\). Omitted terms cost negligibly in expectation. Radial integration proves \(a=H+\widetilde O(1)\).

Use instead the global field \(V(y)=y(1-|y|^2)\) in §2. By the same volume argument (4) costs at most \(\widetilde O_A(R)\) in expectation. Thus the surface identity at S311 (6) becomes
\[
  w n^2 E\sum_F h_F \int_F\sum_i\lambda_i^{\rm phys}|y_i-y|^2\,dS(y)
                                      =2x+\widetilde O_A(R).
\]
Indeed the ordinary negative divergence sum is \(\sum_y(5|y|^2-3)\). The left side is \(16\pi w n\tau+\widetilde O(R)\) by the geometric estimate there. Explicitly \(n\sum_i\lambda_i^{\rm phys}|y_i-y|^2=2\operatorname{tr}T+\widetilde O(n^{-2/3})\) because the angular weights are proportional to \(\lambda_i^{\rm phys}|y_i|\), the radii differ from one by \(\widetilde O(n^{-2/3})\), and normal components of the edges along the ray are \(\widetilde O(1/n)\) by the supporting covector and diameter bounds. Again \(h_F dS=|y|^3d\omega\). Taking expectations and using \(ET=\tau I\) proves the second assertion of (3).

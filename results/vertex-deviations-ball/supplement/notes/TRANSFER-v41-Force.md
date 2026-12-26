# TRANSFER T41 · A scale factor for conditional force jumps at a volume charge

26 December 2026. A force estimate in the solid three-ball gains a factor of the patch radius divided by the critical radius. We need the gain when many different exterior events are tested at one scale. In the trial average the unit term of a force bound is harmless for previously observed vertices. For the wall it is important to use the first moment on that part, retaining the small factor in the third moment of the remainder.

## 1. Data and result

Use the scalar grand law and strict past of T39, with \(v=4\pi/3,\ w=e/(v\,12\pi c_3)\) in the labelled convention, \(t\to\infty\) real, \(R=t^{1/3}\). Thus take lists of vertices with count factorials at intensity \(d\Lambda=w t^2\,dy\) against ordinary volume, weighted by \(\exp(-at(1-U))\) for the hull volume fraction U. Take
\[
 -1+(\log t)^{-B}\le a\le A_0,\qquad
       \beta=at/(wvt^2),\qquad \gamma=1-\beta
\]
with B and \(A_0\) fixed positive. Given the vertices fill their hull K with independent Poisson intensity \({\bf1}_K\Lambda\), obtaining X. Give all sites independent uniform marks. Write \(\theta_y=y/|y|\), ignoring null origins, \(d(x,x')=\sqrt t|x-x'|\) on directions, \(dA\) scaled area at radius \(\sqrt t\), \(u(y)=t(1-|y|^3)/3\), \(d\Lambda_\partial=w t^2dS\) against ordinary area on the unit sphere.

At deterministic \(0<s<1\) use the past X strictly before s with marks but without vertex flags, \(E^-\) its conditional completion, \(E^+\) completion with trial y at mark s included, \(E^\Sigma=E^-+E^+\), \(J=E^+-E^-\). The red positions are the past, also y in the plus completion. Let
\[
 \begin{split}
 H_z&=\exp(-\gamma\Lambda(\operatorname{conv}(K,z)\setminus K)),\qquad
 \lambda_s(y)=E^- H_y,\quad d\mathcal M_s=\lambda_s(y)dP\,d\Lambda(y),\\
 o&=\theta_y,\quad m=\min(R,s^{-1/3}),\qquad
 \mathcal N=\{|u(y)-f_s^*(o)|\le 2lm\}
 \end{split}
\]
with P the law of the past, \(f_s^*\) the surface clock predictor of T7 (5) with T17 §2, l a sufficiently large logarithmic power. Use T39 (2) with the score and red jump
\[
 \begin{split}
 Q_V^G&=w t^2\sum_F\frac{|F|}{3}\sum_{x\in F\cap G} n_F\cdot V(x),\\
 S_V&=\sum_{x\in X}\operatorname{div} V(x)-\gamma Q_V^X,\qquad
 D_V=J S_V,\qquad B_V=\gamma J Q_V^{\rm red}.
 \end{split}
\]
Here F are triangular facets with outward normal \(n_F\) and physical area \(|F|\), summing only over their vertices in G, with zero sums for degenerate cases. The notation \(D_V\) in this note is a jump.

Fix \(0<\alpha<1/6,\ 0<\zeta<1/24\), take deterministic
\[
        t^\alpha\le L\le C R,\qquad m t^\zeta\le r\le 2m t^\zeta
\]
at s, and one deterministic pole b. Use K436 (1) with its cutoff and pair norm bounds at b and clocks \(c\in L\mathbb Z\cap[0,R(\log t)^{C'}]\), for any fixed \(C'>0\). Specifically use
\[
 V_c(y')=\chi_c(y')\{e_c-(e_c\cdot y')y'/r_c^2+A_c y'/r_c\},
          \qquad r_c=(1-3c/t)^{1/3},
\]
with deterministic smooth cutoffs \(\chi_c\) valued in \([0,1]\), supported in \(d(\theta_{y'},b)\le C_0L,\ |u(y')-c|\le L(\log t)^{C''}\), first scaled angular and clock derivatives bounded by \(C_1/L\). Use zero near the origin. The pairs, with \(A_c\) skew, may be measurable in the trial and past, held fixed in each jump. Require \(\|(e_c,A_c)\|_{b,L}\le C_2\) as in K436 (1). For arbitrary subsets of the clocks put
\[
 Z=1+\sum_c(|D_{V_c}|+|B_{V_c}|).
\]
For \(r\le L\) allow \(Z'=\sum_{c\ {\rm retained}}|D_{V_c}|\) for any further selection satisfying J438 (3). Thus \(e_c\cdot o=0\), \(\chi_c=1\) near y and at every \(y'\) with \(d(\theta_{y'},o)\le 2r,\ |u(y')-u(y)|\le l'r\), for \(l'\) a sufficiently large fixed logarithmic power.

For any event A of the unmarked terminal lift without external trial arguments or distinguished position, write \(p=\Pr(A)\). Take any deterministic scaled chord disk \(\mathcal D\) of radius \(P_0\ge r\) at most a fixed power of t. Uniformly at each s,
\[
 \boxed{
 \int_{\mathcal N,\,o\in\mathcal D}
       E^\Sigma{\bf1}_A\, Z\,d\mathcal M_s
 \le t^{6\zeta+o(1)}mP_0^2\left(p+\frac LR p^{2/3}\right)
                  +{\rm negl}.
 }                                                               \tag{1}
\]
The same bound holds with \((L/r)Z'\) for \(r\le L\). In particular when \(p\ge L^3/t\) the event cost is linear. Tildes allow fixed logarithmic powers, subpower errors any fixed positive power loss with corresponding onset, and negligible errors are smaller than every inverse polynomial. This is an averaged statement, with no bound at arbitrary histories.

Use T5 (1)–(4) with §2, T6 (1)–(2), T7 (5), T8 (1), T9 §§2–3 at (3),(5), T16 (2)–(4), T17 (1) and §2, T35 (6), T39 (1)–(2) with §2, and T40 (3) upper bound for the grand law. The motion and restriction arguments below use CELL V310 (1), L371 §4, W395 (3) and §3, K436 (1)–(6), J438 §§1–4, P557 (1)–(4), R558 (1)–(4) with §§2–4 and E559 (1)–(4) with §§2–4. In the uncharged law E559 gives \(p^{1/3}\) in place of the parenthesis in (1). We give the changes under charge and the stronger dependence on scale and probability.
## 2. Integrating out the future

We record bounds for each sign. Fix deterministic \(1\le D\le C_3\min(R,m t^\zeta)\); fixed multiples are allowed by changing \(C_3\). Take a center b' deterministic or equal to o. Put
\[
 \begin{split}
 M_v&=\frac{t}{3}\sum_{F\ni v}|F|\quad\text{for vertices, zero otherwise},\\
 M_{\rm r}(b',D)&=\sum_{v\ {\rm red},\,d(\theta_v,b')\le D}M_v,\qquad
 H(b',D)=\int_{d(z,b')\le D}H_z\,d\Lambda_\partial(z),\\
 W_{\rm r}^\pm&=D E^\pm M_{\rm r}(b',D),\qquad
 W_{\rm b}^\pm=(1-s)(D/t)E^\pm H(b',D),\\
 X^\pm_D&=\max_{v\ {\rm red},\,d(\theta_v,b')\le 10D}\frac{D}{1+u(v)}
 \end{split}
\]
with empty maximum zero. We claim, outside negligible \(\mathcal M_s\)-measure on \(\mathcal N\),
\[
      W_{\rm r}^\pm+W_{\rm b}^\pm
                    \le \widetilde O(t^{5\zeta})(1+X^\pm_D).           \tag{2}
\]
All these quantities have polynomial moment bounds integrated against \(\mathcal M_s\), by T39 §2 and the polynomial surface and count bounds.

Here are the changes in the proof of P557 and R558. Write
\[
               B_V^0=Q_V^X-\int_K\operatorname{div} V\,d\Lambda
\]
for the facet error. For either sign, integrating out blue positions (all future sites) at fixed red data gives
\[
 \boxed{
 \gamma E^\pm Q_V^{\rm red}
   =E^\pm\left[\gamma B_V^0-\sum_{\rm blue\ vertices}\operatorname{div}V
       +(s-\beta)\int_K\operatorname{div}V\,d\Lambda
       +(1-s)\int V_\partial H_z\,d\Lambda_\partial(z)\right] .
 }                                                                     \tag{3}
\]
Indeed T39 §2 gives the expectation of the sum of blue divergences minus \(\gamma Q_V^{\rm blue}\) as the last wall term. Conditional on the fixed positions and blue vertices, the other blue positions are Poisson of intensity \((1-s){\bf1}_K\Lambda\), since their factorial series has constant hull tilt over their allowed region as in P557 §2. Thus the remaining volume coefficient is \(\gamma-(1-s)=s-\beta\). With a bounded Lipschitz hull test T inserted, multiply the three interior terms on the right and the left integrand by T, subtract the derivative of T under the simultaneous blue motion on the right, and use \(T(\operatorname{conv}(K,z))\) on the wall. This follows by the same coordinate divergence integration as T39 §2. These formulas hold for the Poisson versions of the completions on generic red lists, with every parameter chosen from red data and the trial held fixed.

For this paragraph let \(1\le d_0\le C_4R\). Use V310 as in P557 §3 centered at any direction a', in coordinates \(x=\sqrt t P_{a'} y',\ d'=t(1-a'\cdot y')\) with orthonormal horizontal projection. Take \(p_0(x)=-d_0\chi(x/d_0)\), with a nonnegative smooth plateau equal to one through radius two and zero from radius four. Use velocity
\(\xi(d'/t)(-\nabla p_0,2p_0-x\cdot\nabla p_0)\)
with smooth axial cutoff one through \(1/4\) and zero from \(1/2\). On the good geometry of T5, T6 and T16,
\[
 \begin{split}
  |B_V^0|+\big|\textstyle\sum_{\rm vertices}\operatorname{div}V\big|
     &\le\widetilde O(1),\qquad
  \left|\int_K\operatorname{div}V\,d\Lambda\right|\le\widetilde O(d_0^3),\\
 Q_V^{\rm red}&\ge w d_0 M_{\rm r}(a',d_0)
                          -\widetilde O(1+s d_0^2).
 \end{split}                                                            \tag{4}
\]
In the second line also use the mark count bound of P557 (3). To verify the first line, projected face diameters and differences of slope from x are logarithmically bounded there, using \(d_0^3/t=O(1)\). For slope A on the upper graph the interpolated expression is that for \(2p_0+(A-x)\cdot\nabla p_0\) whose Hessian uses \((A-x)\cdot D^3p_0\), so the error is \(\widetilde O(d_0^{-2})\) integrated on scaled area \(\widetilde O(d_0^2)\). The normal speed costs \(\widetilde O(d_0/t)\) there. Sum \(-\Delta p_0\) by the T6 angular discrepancy at radius \(O(d_0)\), paying \(\widetilde O(1)\) after scaling the test, \(\widetilde O(d_0 t^{-2/3})\) for the radial displacement and \(O(d_0^3/t)\) in the area integral by its zero flat mean. The angular discrepancy holds on these caps simultaneously by the allocation and the count upper bound. Each scaled incident area is logarithmically bounded. At incident vertices \(t n_F\cdot V\) is at least \(d_0\) in the cap and at least minus a logarithmic power outside by the same slope bound. There are \(\widetilde O(1+s d_0^2)\) red vertices in the enlarged cap, by independent marks on the original list, the vertex count bound on a unit net and dyadic radii, and the fixed-time rule of T39 for plus, resetting just one mark. Thus (4) holds, and the absolute blue vertex divergence sum is \(\widetilde O(1+s d_0)\). Here and below a common polynomial times the failure indicator has conditional expectation at most one outside negligible trial measure. This follows by Markov, using \(\lambda_s\le1\) for minus and T39 §2 for plus. The geometry and mark events are simultaneous in the centers and radii. In particular every extra term from the coefficient in (3) costs at most \(\widetilde O(|\beta|d_0^3)=\widetilde O(1)\).

For a red position v with \(u(v)>2Q\), Q a sufficiently large logarithmic power, center at \(\theta_v\) and take \(d_0=\min(D,u(v)/Q)\). As in R558 §2 use
\[
 T(K)=1-\max_{z\in K}
           \eta(d(\theta_z,\theta_v)/d_0)\eta(u(z)/d_0)
\]
for a smooth cutoff in \([0,1]\) equal to one through 10 and zero from 20, with zero product near the origin. This kills the wall in (3). At a vertex v on good geometry it equals one by the scaled Lipschitz bound on the radial surface clock with Q larger than twenty times that bound plus 20. The derivative under the blue motion is bounded absolutely by a constant. For every fixed convex combination in the maximum its horizontal and axial speeds are \(O(1/\sqrt t)\) and \(O(d_0/t)\) respectively. Wherever a cutoff matters, the scaled angular speed is therefore bounded and the clock speed is \(O(d_0)\). This yields the common Lipschitz estimate along the motion, also at ties. The test is Lipschitz in the positions at each fixed t. From (3)–(4) with T, and the trivial area bound for \(u(v)\le 2Q\),
\[
 D E^\pm M_v\le
        \widetilde O(1+sD^3)\left(1+\frac D{1+u(v)}\right).            \tag{5}
\]
The bound holds simultaneously for the red positions off negligible trial measure by the common conditional majorant.

On \(\mathcal N\) only sites within \(lm\) of the predictable surface clock can be vertices in the completion off negligible integrated exceptions, increasing l as needed. This is the predictor estimate in T39 §2, including at a reset mark. In the enlarged cap there are at most \(\widetilde O(1+s m D^2)\) such red sites. In fact they must be within \(2lm\) of the actual surface on a good list. The red vertices obey the preceding count bound and the number of earlier hidden sites there is conditionally Poisson with mean \(O(sl mD^2)\) on the original list. Use the same net and reset rule. The predictable count is known before completion and the omitted vertex contributions on failures are negligible in integrated moments. Sum (5) at radius \(10D\), obtaining the upper bound in (2) also for \(D E^\pm M_{\rm r}(b',10D)\), since \(s m^3\le1\).

Finally use the uncut identity (3) with \(d_0=D\) at b' and \(\chi\) a fourth power of such a plateau. Then \(tV_\partial\ge D\) in the cap and
\[
         t V_\partial\ge D\chi-C(D^3/t)\chi^{3/4}\ge -C'D^9/t^4
\]
on its larger support by the axial velocity formula, as in R558 §3. Since \(H_z\le1\), the integrated negative part of the actual speed is \(O(D^{11}/t^4)=O(1)\). The absolute red term is at most \(\widetilde O(D)E^\pm M_{\rm r}(b',10D)\) up to the allowed exceptions. Solving (3) for its wall term proves (2).
## 3. The extra scale gain

For \(P_0\ge1\) set
\[
             d\nu={\bf1}_{\mathcal N,o\in\mathcal D}\,
                                  d\mathcal M_s/(m P_0^2).
\]
Its mass is at most logarithmic by the predictable clock length and \(d\Lambda=w\,dA\,du\). As in E559 §2,
\[
 \int E^\Sigma{\bf1}_A\,d\nu\le \widetilde O(p)+{\rm negl},\qquad
 \int W_{\rm b}^\pm\,d\nu\le\widetilde O(D^3/t).                        \tag{6}
\]
For the first minus estimate drop \(\lambda_s\le1\) and integrate the band in the trial clock. For plus use the T39 fixed-time rule. The event A is unchanged by resetting the distinguished mark. Only positions in the disk within \(3lm\) of the terminal clock matter by the predictor estimate. There are \(\widetilde O(mP_0^2)\) of these off negligible exceptions by the vertex bound and conditional Poisson filling. For the wall mean use T39 (2) with the dilation \(V(y')=y'\), integrating out the hidden count,
\[
        E\int H_z\,d\Lambda_\partial(z)
                    =3E[M+atU]=O(t)
\]
for vertex count M, by T35 (6). Isotropy gives \(E H(b',D)\le C D^2\) at each fixed center, also at each fixed trial direction serving as center. For plus, \(\lambda_s(y)E^+H_z\) is the conditional mean of the joint insertion ratio, bounded by \(E^-H_z\) by hull inclusion and \(\gamma>0\). Integrate the band in both cases. This proves (6).

In the original unmarked law the expected number of positions with \(u\le h\) in any disk of radius \(d_1\ge1\), \(1\le h\le C_5R\), is bounded by
\[
                           \widetilde O(d_1^2 h^4/t).                  \tag{7}
\]
Indeed for hidden sites use the conditional intensity and the upper bound T40 (3) on the probability that a given ray has surface clock at most h. For vertices cover by \(O(d_1^2)\) unit disks. On good geometry each contains a logarithmic number at most, and a vertex forces the center clock to be at most h plus a fixed logarithmic power. Use T40 (3) again, increasing the range constant or using probability one close to R. This proves the analogue of R558 (4) with the permitted logarithms.

Crucially we count **only** the part \(X^\pm_D>1\) when a large force must be paid for. From (7),
\[
 \int (X^\pm_D)^3{\bf1}_{X^\pm_D>1}\,d\nu
     \le\widetilde O\!\left(\frac{sD^6}{t}+\frac{D^4}{tm}\right)
     \le\widetilde O(t^{3\zeta}D^3/t).                                 \tag{8}
\]
For the past part drop \(\lambda_s\), integrate the band for each fixed o and sum over dyadic \(1\le h\le 2D\). Sites at levels \(h\le 1+u<2h\) cost at most \((D/h)^3\) each. Their expected past count in the enlarged cap is at most \(s\,\widetilde O(D^2 h^4/t)\) by independent marks. For the added trial in plus use the fixed-time rule, discard the band and apply (7) for disk \(\mathcal D\), paying \((D/h)^3\widetilde O(P_0^2 h^4/t)\) before normalization. The last inequality uses \(D\le C_3 m t^\zeta,\ s m^3\le1\).

By (2) and (8) there is a deterministic \(K_0=\widetilde O(t^{5\zeta})\) such that
\[
 \begin{split}
 \int ((W_{\rm r}^\pm-K_0)_+)^3\,d\nu
          &\le\widetilde O(t^{18\zeta} D^3/t),\\
 \int (W_{\rm b}^\pm)^3\,d\nu
          &\le\widetilde O(t^{18\zeta} D^3/t).
 \end{split}                                                            \tag{9}
\]
For the second line, on \(X_D^\pm>1\) apply (2) and (8). Else use \(K_0^2 W_{\rm b}^\pm\) and the wall mean in (6). Use the same \(K_0\) in the first line to absorb the unit term. Polynomial costs of exceptions are negligible. Thus the wall has the factor \(D/R\) in its **entire** third norm, including at a small trial radius. Pair (9) against \(E^\Sigma{\bf1}_A\) using (6), the bound by two and Hölder. The cost in the normalized integral for red is at most
\[
          \widetilde O(t^{6\zeta})(p+(D/R)p^{2/3})+{\rm negl}.
\]
For the wall the p term may be deleted.
## 4. Restricting the jumps and finishing

We verify the use of J438 §§3–4 and E559 §3. In the score identity of T39 (2) and the original red jump, restrict red summands and the wall integrand to a smooth cutoff in direction one through r about o and zero from \(2r\). The error has negligible absolute integral against \(\mathcal M_s\), including on the near band. This also applies after subtracting K436 (3) from the velocity in the score identity. Only the score permits the rigid subtraction.

In detail, for remote red terms use T9 (5) with the remote red facet sum as terminal statistic. The ratio \(H_y\) has a bounded approximation from the \(r/4\) disk and the remote red term is recovered outside the \(r/2\) disk, up to negligible errors by T9 §2 and T17 §2. Marks of all red sites in these terms are in the past. Conditional covariance is negligible in first norm by T8 (1) with exponent \(\zeta/2\). The direct change on insertion is negligible in first norm after multiplication by the ratio, since an insertion changing remote faces has negligible ratio on good geometry by L371 §4 as extended in T9 §2. For the remote surface, at each fixed z multiply the difference by \(\lambda_s(y)\). As in W395 §3 this gives
\[
     \operatorname{Cov}(H_y,H_z\mid\text{past})
           +E^-[H_{y,z}-H_y H_z]
\]
with \(H_{y,z}\) the joint ratio. Apply the same covariance bound and T9 §2 for separated insertions. All errors permit polynomial factors by the moment bounds, uniformity at fixed y,z, and finite basis expansion of the field and the rigid motion before choosing coefficients from the trial and history. There are polynomially many clocks and the cutoffs are deterministic. Consequently the original jumps are negligible in absolute integral on \(d(o,b)>C_0L+4r\), including without a terminal indicator.

Sum the two signs of the W quantities and denote the sums by \(W_{\rm r},W_{\rm b}\), with center and radius displayed. Up to errors of negligible integral the majorants are
\[
 \begin{array}{ll}
 r\ge L:\quad
    &Z\ \le(\log t)^{C_6}[1+W_{\rm r}(b,C_7 L)+W_{\rm b}(b,C_7 L)],\\
 r\le L:\quad
    &Z+(L/r)Z'\ \le(\log t)^{C_6}
                  [1+W_{\rm r}(o,2r)+(L/r)W_{\rm b}(o,2r)] .
 \end{array}                                                            \tag{10}
\]
Take \(C_7\) sufficiently large. For the first bound at most logarithmically many fields are active at each position by the clock spacing. Their divergences at the trial are logarithmically bounded and the absolute normal speeds times t are \(\widetilde O(L)\) both on the wall and at incident faces by K436 (2) and the normal estimate. Use the actual scaled incident area in the red sum, and keep \(1-s\) on the wall.

For the second, restrict to \(d(o,b)\le C_0L+4r\) for the nonconstant terms. Red vertices within \(2r\) have clock difference at most \(l'r\) from the trial on the good predictor and geometry events. Only clocks within \(\widetilde O(L)\) of the trial clock or of zero can contribute, by the cutoffs, including a nonzero rigid subtraction. Use K436 (3) when \(\chi_c(y)\ne0\), taking the subtraction zero otherwise. The score red normal speed times t after subtraction is \(\widetilde O(r)\) by K436 (4), and the corresponding wall speed times t is \(\widetilde O(L)\) by (6) there, also for the unmodified wall speed. Bound the original red jump using that score jump, the original divergence and separately localized original wall term through T39 (2). For each retained term the trial divergence vanishes. K436 (5)–(6) improve the two score speed bounds by \(r/L\) under the stated plateau and tangency conditions. These arguments prove (10) with \(\gamma\) included in the red jump, since it is uniformly bounded. All exceptional errors are integrated as in §2.

For \(r\ge L\), \(C_7 L\le 2 C_7m t^\zeta\) and \(L\le C R\). For \(r\le L\), \(2r\le 2L\) and \(2r\le4m t^\zeta\). Hence (9) applies to both radii with fixed constants. Insert the pairing bounds after (9) into (10). In the second line the factor \(L/r\) multiplying the wall is paid by \(2r/R\), with no separate constant to multiply. Restoring \(mP_0^2\) proves (1).

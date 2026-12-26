# TRANSFER T20R · The intrinsic volume normalizer, inverse moments through the pole and separation of shape laws

26 December 2026. Use iid uniform volume sites in the solid three-ball \(B\), \(v=4\pi/3\), labelled \(D=12\pi c_3\) and \(\kappa=9h_*/2>0\) as in CELL P688. Write \(P_n\) for the all-vertex probability at count n, \(Q_n\) for the law given success, U for the hull volume fraction and
\[
  L_n(u)=E_{Q_n}U^u,\quad R_n=\log P_n-n\log(D/n),\quad R=n^{1/3}.
\]
For \(n\ge4\), in the notation of CELL I180 (6) let \(H_n^*\) be the intrinsic shape integral, \(\nu_n^*\) its probability law on anchored data and C the normalized hull. Thus C has volume v, centroid zero, scalar inertia and \(c B\subset C\subset C_0 B\) for absolute positive constants. For \(q>3\) write
\[
 J_q(C)=\int_{b+A C\subset B}|\det A|^{q-4}\,dA\,db,\qquad
                   S_n^*=\log H_n^*-n\log(D/n).
\]
Here A ranges over real three by three matrices with ordinary Lebesgue measure. The exact disintegration and the integrability threshold in the following are I180, where W below is denoted by U. CELL A181 and G185 gave comparisons retaining the intrinsic term. We estimate that term using the volume-weighted pressure.

## 1. Statements

For each fixed \(J>0\),
\[
 \boxed{
 \begin{split}
 S_n^*&=O_J(R(\log n)^{-J}),\\
 \log L_n(-\lambda n)
   &=\kappa R(1-(1-\lambda)^{2/3})
       +\log^+\!\left(\frac1{n(1-\lambda)-3}\right)
       +O_J\big(\lambda R(\log n)^{-J}\big)
                         \quad (0\le\lambda<1-3/n).
 \end{split}}                                                         \tag{1}
\]
The bound is uniform even arbitrarily close to the finite-n pole. Here \(\log^+ y=\max(\log y,0)\). At or beyond the pole the inverse moment diverges.

For an application to the shape of the vertices given their number, define \(d(C)=\max\{|\det A|: b+A C\subseteq B\}\) and \(T=-n\log d(C)\). Put, for fixed \(p>0\) and all large n,
\[
                 \frac{d\nu_n^p}{d\nu_n^*}(C)
                     =\frac{J_{pn}(C)}{E_{\nu_n^*}J_{pn}(C)}.
\]
We use the full anchored data here or just the normalized hull, since the likelihood depends only on C. For \(p=N/n\) and integers \(N\ge n\), \(\nu_n^p\) is exactly the law of the standardized vertex shape in a sample of N sites given n vertices, with the I180 frame determined by the maximal simplex of those vertices. The following limits hold also for ratios p tending to a fixed positive number, using that limit on the right:
\[
 \boxed{
 \begin{split}
 \lim_{n\to\infty}\frac1R\log\nu_n^*(T\le Rx)
      &=-\frac{27h_*^3}{2x^2}\qquad(x>0),\\
 \lim_{n\to\infty}\frac1R D_q(\nu_n^p\Vert\nu_n^*)
      &=\kappa p^{2/3}\frac{q^{2/3}}{1+q^{1/3}+q^{2/3}}
                                                    \quad(q>0),\\
 \lim_{n\to\infty}\frac1R\log(1-\|\nu_n^p-\nu_n^*\|_{\rm TV})
      &=-\frac{4\kappa}{27}\,p^{2/3}.
 \end{split}}                                                         \tag{2}
\]
Here \(D_q\) is the Rényi divergence with natural logs, at one the relative entropy, and TV is the supremum of probability differences over events. In particular at the original count ratio one, the relative entropy has coefficient \(\kappa/3\). These are logarithmic scales. Neither (1) nor (2) evaluates the constant term in \(S_n^*\).

Use CELL G167 §§3–4, I180 (1)–(2),(6)–(11) including the uniform determinant density bounds, V184 (1)–(3) with its proof in §2, P688 (2), and TRANSFER T17 definitions, T18 (1) and T19 (1). In particular only the **selected** count of V184 is assumed to have its chart bound. We use no statement of regularity at every intrinsic count.

## 2. Selecting and covering

Apply V184 with its family fixed equal to \(\{B\}\), and \(\beta=1/10\). Let m be a maximizer of
\[
       S_j^*-R_j-n^{-\gamma}|j-n|,\qquad n/2\le j\le 2n .
\]
Here \(0<\gamma<1/4\) is as in its proof. We have \(|m-n|=O(n^{1/2+\gamma}\log n)\) by V184 (3). Since \(R_j=-\kappa j^{1/3}+O(\log j)\) by P688, it follows that
\[
           S_n^*\le S_m^*+R_n-R_m
                        \le S_m^*+O_J(R(\log n)^{-J}).                 \tag{3}
\]
At m take the intrinsic volume window \(\mathcal L_m\) of I180 (10), namely successful full-dimensional labelled lists in \(\mathbb R^3\) with hull K of volume fraction \(|K|/v\) within \(m^{-2}\) of one, centroid norm at most \(m^{-2}\) and covariance normalized to determinant one within Frobenius distance \(m^{-2}\) of identity. Its ordinary product volume divided by \(v^m\) lies between constant multiples of \(m^{-18}H_m^*\) by I180 (11). The uniform law on this window gives probability at least \(1/2\) for the event of V184 (2) with the shell there. Write \(\xi>0\) for the exponent called \(\lambda\) in V184.

Choose \(0<\theta<\min(1/42,\xi/4)\) and put
\[
                   r=m^{-1/6+\theta},\qquad \varepsilon=m^{-\xi}r^2 .
\]
This r belongs to the range of V184. Take \(O(r^{-2})\) fixed directions o such that the normalized rays through \(o+r y,\ y\perp o,\ |y|\le1\), cover the unit sphere. For example take a maximal chord-separated set at distance \(r/4\). Fix tangent frames there. Record at the three base points \(0,e_1/2,e_2/2\) in each frame the values of
\[
                        G_K(o+r y)-|o+r y|
\]
rounded to mesh \(\varepsilon\), with G the gauge of K. These values are bounded by the shell. Since each chart function is within \(C\varepsilon\) of an affine function, any two hulls with the same record on the stated event have gauge difference at most \(C'\varepsilon\) throughout the charts, by the bounded interpolation coefficients for affine functions. By homogeneity this holds on the whole unit sphere. The log number of records is at most \(C r^{-2}\log m\).

For every occupied record take E the closed convex hull of the union of the corresponding hulls on this event. For **each** contributing K,
\[
       K\subseteq E\subseteq(1+C''\varepsilon)K,\qquad
              p_E=|E|/v=1+O(\varepsilon+m^{-2}) .                     \tag{4}
\]
Indeed the gauges are bounded below by \(1/2\) and the upper inclusion holds for each member before convexifying. Each E is a fixed compact convex body of positive volume. No smoothness of its boundary is required.

## 3. Paying for excess volume

Use \(\lambda=1-m^{-1/3}\) and \(z=e m^2/D\) against normalized volume on E. Let \(Z_E\) be the successful grand sum with weight \(\exp(\lambda m(1-|K|/|E|))\). Here we need a comparison for a **negative** scalar charge. For an ordinary list of j independent uniform sites of E, let \(V_j\) be its unconditioned hull fraction in E, including zero for the empty list. Then
\[
            Z_E=e^{\lambda m}
                    \sum_{j\ge0}\frac{z^j}{j!}
                             E_E e^{-(z+\lambda m)V_j}.
\]
Indeed applying G167 (7) to the ordinary expectation and summing the remaining labels over each successful i-site hull of fraction t gives the factor \(e^{zt}\). The residual weight is \(e^{\lambda m(1-t)}\), also for \(t=0\) with the empty power one. All terms are nonnegative. Now \(z+\lambda m>0\), so the test of the ordinary volume fraction is decreasing. G167 §4 compares each ordinary expectation to that in a ball of equal volume, which by scale invariance is the same as in B. With \(z\) equal to the physical activity of T19 times v, this proves
\[
                Z_E\le \exp F(m,-\lambda m)
                     \le\exp(2m+O_J(m^{1/3}(\log m)^{-J}))
\]
by T19. Write \(I_E\) for the product volume divided by \(v^m\) of the lists in the record and event. Retaining those terms in the m-site integral gives
\[
     I_E\le p_E^m\,\frac{m!}{z^m}\, Z_E
                  \exp\left(-\lambda m\left(1-\frac{1+m^{-2}}{p_E}\right)\right).
\]
This remains a valid bound when the expression in the last parentheses is negative. Crucially, the log cost left from the containing volume and the charge is bounded above by
\[
       m\{\log p_E-\lambda(1-1/p_E)\}+O(m^{-1})
          \le C\big(m^{2/3}\varepsilon+m\varepsilon^2+m^{-1}\big).     \tag{5}
\]
The linear term is reduced by the small gap in the charge. A bound on the unweighted coefficient in E alone would still pay \(O(m\varepsilon)\).

By Stirling,
\(\log(m!/z^m)+2m=m\log(D/m)+O(\log m)\).
All terms of (5) and the log record count are \(O(m^{1/3-c})\) for some \(c>0\), since \(2\theta<\xi\). Summing over the cover and using the window lower bound proves \(S_m^*\le O_J(m^{1/3}(\log m)^{-J})\). Apply (3).

## 4. Lower comparison and uniform inverse moments

The exact I180 formula is
\[
       P_n L_n(u)=H_n^* E_{\nu_n^*}J_{n+u}(C),\qquad n+u>3 .           \tag{6}
\]
Here the determinant density \(\rho_C(t)\) on \(0<t\le1\) is uniformly bounded, and bounded below on \(0<t\le c_0\) for an absolute \(c_0>0\), by I180 (8)–(9). Hence \(J_y(C)\le C_1\) for \(y\ge4\), and \(J_y(C)\asymp(y-3)^{-1}\) uniformly for \(3<y\le4\).

Take \(\delta_0=(\log n)^{-L_0}\) with \(2L_0/3>J+1\), \(u=-(1-\delta_0)n\). By T18 (1) and P688,
\[
      S_n^*\ge R_n+\log L_n(u)-O(1)
                  \ge -O_J(R(\log n)^{-J}).
\]
This finishes the intrinsic estimate. For \(0\le\lambda\le1-\delta_0\), T18 (1) gives the second line of (1) with a smaller error and vanishing pole term. For \(1-\delta_0<\lambda\le1-4/n\), monotonicity from the left endpoint and (6) give the lower and upper bounds, respectively, since \(\kappa R(1-\lambda)^{2/3}\le\kappa R\delta_0^{2/3}\). For \(3<n(1-\lambda)<4\) use the two-sided determinant bound just proved, retaining its logarithm. In these last two intervals \(\lambda\ge1/2\) for large n, so the error has the required factor. This proves (1).

## 5. The likelihood of the standardized vertex shape

The success law tilted proportionally to \(U^{(p-1)n}\) has shape law \(\nu_n^p\) by the change of variables in I180 §2. For \(p=N/n\) the tilt is exactly the volume available to the additional \(N-n\) sites raised to their count, by separating labels of the vertices and integrating the others in the actual hull, as in G167 (7).

We have \(d(C)\in[c_1,1]\) uniformly by the two ball bounds on C and by volume. Allowed maps are bounded in all twelve coefficients, and their set is compact, so the maximum is attained. Uniformly for p in compact subsets of \((0,\infty)\),
\[
                   \log J_{pn}(C)=-pT+O(\log n).                       \tag{7}
\]
The upper bound follows from bounded coefficients. For the lower, multiply an optimal placement, including the translation, by \(1-1/n\), then take a ball of radius \(c_2/n\) in all twelve coefficients. All of it remains feasible by the resulting clearance and boundedness of C, with determinant magnitude at least \(d(C)(1-C_2/n)\) by the uniform lower bound on d. Integrate there. By (1),(6),(7), P688 and T18 applied on such p ranges,
\[
        \frac1R\log E_{\nu_n^*} e^{-pT}\longrightarrow -\kappa p^{2/3},
\qquad
        \frac1R\log\frac{d\nu_n^p}{d\nu_n^*}
                =\kappa p^{2/3}-pT/R+o(1),                            \tag{8}
\]
where the second error is uniform over the shape data. In the first formula convergence is uniform on the same compact p ranges.

Under the normalized \(e^{-pT}\) law, \(T/R\) is exponentially concentrated about \(x_p=(2\kappa/3)p^{-1/3}\). Compare (8) at \(p\pm h\) for small h by Markov's inequality and use the derivative of \(\kappa p^{2/3}\). The same holds for \(\nu_n^p\) by (7), with uniform estimates on compact p bands for fixed tolerances. For every \(x>0\), applying the first line of (8) at \(p=(2\kappa/(3x))^3\) gives the upper bound for \(\nu_n^*(T/R\le x)\) at rate \(\kappa p^{2/3}-p x=27h_*^3/(2x^2)\). For the lower choose \(x_p<x\), restrict to a small interval around \(x_p\) under the exponential law and undo the tilt there. Shrinking the interval and taking \(x_p\uparrow x\) gives the reverse bound. The same rate holds for the open lower half-line by monotonicity.

For \(q>0,\ q\ne1\), integrate the qth power of the likelihood in (8) and take its logarithm divided by \(q-1\). This gives rate \(\kappa p^{2/3}(q-q^{2/3})/(q-1)\) as asserted. At \(q=1\) use (8) and concentration of \(T/R\) under \(\nu_n^p\), with \(T\le C n\) to absorb the tails in expectation. Finally the overlap \(1-\mathrm{TV}\) is the integral of the minimum of one and the likelihood. It is at most the integral of the likelihood to the power \(8/27\), giving the claimed upper exponent by (8). On \(T/R\le\kappa p^{-1/3}-\epsilon\) with fixed small \(\epsilon>0\), the likelihood is at least one for large n by (8). The first line of (2) and then \(\epsilon\downarrow0\) give the matching lower exponent, since \(27h_*^3/(2\kappa^2)=4\kappa/27\). Thresholds depending on a converging p can be bracketed by fixed thresholds. This proves (2).

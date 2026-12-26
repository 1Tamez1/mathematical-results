# TRANSFER T19 · Pressure within a power of the critical volume charge

26 December 2026. In the solid unit three-ball B put \(v=4\pi/3,\ D=12\pi c_3,\ w=e/(vD)\) in the labelled convention. Use \(\mu\) for normalized volume. As in T16 sum over successful vertex lists, including the empty list, with intensity \(w s^2\,dy\) against ordinary volume and count factorials. Write K for the list hull and define
\[
  Z=s(1-\mu(K)),\qquad
  F(s,-\lambda s)=\log\sum_{\rm grand}\exp(\lambda Z).
\]
Here the sum includes the stated unnormalized list measure and s is real. Take n real large. A tilde allows fixed logarithmic powers.

## 1. Statement

For every fixed \(J>0\) and sufficiently large fixed \(L=L(J)\), uniformly on
\[
           n^{-1/3}\le\delta\le(\log n)^{-L},\qquad \lambda=1-\delta ,
\]
one has
\[
      \boxed{\quad F(n,-\lambda n)=2n+O_J(n^{1/3}(\log n)^{-J}).\quad}     \tag{1}
\]
In particular this is a two-sided estimate at a polynomial gap. The following intermediate estimate is only at the maximizers in §2. For every \(n^{-1/3}\le\delta\le1\) and each such maximizer s,
\[
               E Z\le\widetilde O(s^{1/3}\delta^{-2/3}) .               \tag{2}
\]
Its logarithmic powers are independent of J and L. The exponent in (2) is not claimed optimal. The proof does not differentiate (1) or estimate the count probabilities at the maximizers.

Use T3 §§2–5, T5 §§2–5, T16 §§2–5 and T17 (1). From CELL we use G167 §§3–4, V123 §§1–4, H124 §§2–4, S208 §4 including (12), T210 (1),(4)–(8), W211 (1)–(18), G212 (7), T238 §§2–4 and G239 §§2–6. In using these arguments we extend the admitted ranges of the shell and motion scales by checking the costs below.

## 2. Selecting the activity

For \(\lambda=1-\delta\) let
\[
  \mathcal F_n(\lambda)=
    \max_{n/2\le s\le 2n}
       \big[F(s,-\lambda s)-2s-n^{3/5}(s/n-1)^2\big].                 \tag{3}
\]
The series is smooth on compact parameter ranges by factorial convergence. By T16 (5) all maximizers have \(s/n=1+o(1)\) uniformly, since the maximum at least equals the value at n and the unpenalized residual is \(O(\sqrt n\log n)\). In the rest of the proof of (2) use any such s and the corresponding normalized list law.

For any compact convex \(E\subset B\) of relative volume p between \(1/2\) and 1 we have
\[
 \begin{split}
 \log\Pr(K\subseteq E)
 &\le \lambda s(1-p)+F(\sqrt p\,s,-p\lambda s)-F(s,-\lambda s)\\
 &\le \lambda s(1-p)+2s(\sqrt p-1)+C n^{3/5}(1-p)\\
 &\le -c\delta s(1-p).
 \end{split}                                                          \tag{4}
\]
The first line uses T3 (8) and the decreasing ordinary-list test of G167 as in T16. In the second line increase the reward parameter at \(\sqrt p\,s\) from \(\lambda\sqrt p\) to \(\lambda\) and apply (3), since \(\sqrt p\,s\) is in its interval. The penalty difference has the displayed bound. The last line uses \(2(1-\sqrt p)\ge1-p\) and \(\delta s\gg n^{3/5}\). By enlargement the conclusion holds for every E with a smaller c. The disk and cap argument of T3 §5 now gives
\[
 \begin{split}
 &K\supset (1-l_0)B,\qquad
       l_0=(s\delta)^{-1/2}(\log s)^{C_0},\\
 &\Pr\big(\inf_{D(o,d)}Y\ge b\big)\le
             \exp(-c\delta b d^2/s),\qquad
              d\le\sqrt s,\quad 0<b\le c_0d^2 .                       \tag{5}
 \end{split}
\]
The first line is outside probability \(\exp(-(\log s)^a)\) for any specified fixed \(a>1\) by choosing \(C_0\) sufficiently large. Here the sphere has distances scaled by \(\sqrt s\), area \(dA\), probability area \(d\sigma\), and \(D(o,d)\) is a geodesic disk of unit angular radius \(d/\sqrt s\). Set \(Y=s(G-1)\) with G the hull gauge on directions, taking zero without half-ball inclusion. The count outside \([s/2,2s]\) costs \(e^{-c s}\) by the generating estimate in T16 §2 through \(\lambda=1\).

## 3. Inserting a chart with the enlarged shell

At fixed failure power we have T3 (1), the face diameter and count bounds with \(s\) in place of its grand parameter. We give the additional volume check, since the estimate \(s l_0^2\) from T16 can now exceed the full logarithmic budget at the finest charts.

Use the charts and tolerance of T3 §3, with \(0<\tau<1/20\) fixed, scale \(r\le s^{-\tau/2}\), chart factor \(h=r^2\), local activity parameter \(N=sr^2\) and V123 tolerance \(\eta=(\log s)^{-B_0}\). Fix \(B_0\) as in T3 for accuracy \((\log s)^{-4}\). At a failure of the gain bound V123 (9) subject to its hypotheses, let \(U_0\subset D_4\) be the recorded region, \(K_0\) the hull after deletion there and \(K'\) the hull after one of the constructed reinsertion lists of V123 §3. Here \(D_j\) with an integer subscript refers to the chart base disk. We have
\[
                             \mu(K'\setminus K_0)\le C r^4 .           \tag{6}
\]
First T3 (6) gives this for \(K\setminus K_0\). The constructed inserted sites are interior to K except possibly over \(D_1\) by V123 §3. There a site \(X=(r y,1)/(1+h z')\) has \(|z'-g(y)|\le C\) by V123 (5),(7) and its tile approximation, where \(g(y)=(G(r y,1)-1)/h\). Thus \(G(X)\le1+C h\), giving \(K'\subseteq(1+C h)K\). Moreover every old facet meeting a boundary ray outside the chart disk \(D_5\) has all its vertices retained by the contact argument of T3 §2. Its support is valid for each new site. Indeed the exterior comparison in V123 §3 holds also for a support through a retained site without strict exposure. One may approximate it by strict exposing covectors at that vertex by mixing with one strict covector normalized at the vertex. Each strict covector holds against the insertions by the same comparison, which only uses the supporting inequalities, the shell and equality at that vertex. Hence over each such exterior ray the new radius is at most the old one. The excess over K is supported on area fraction \(O(r^2)\) with radial change \(O(r^2)\), proving (6).

In the kept-list insertion test require (6) explicitly, a measurable restriction on the retained and new lists. The available insertion mass lower bound is unchanged because (6) holds on all the constructed lists witnessing that bound. The original weight is at most the kept weight, and the admitted insertion weight is at least the kept weight times \(\exp(-Csr^4)\). Thus the ratio estimate in T16 §4 still holds with \(O(N r^2)=o(N\eta^4)\) as the extra log cost. The insertion mass is integrated over its actual counts as there. This gives the V123 implication simultaneously at all required frames and scales. The shell in (5) implies H124 (3). Its deterministic iteration and the deletion bound for final chart counts in T16 §4 yield the asserted geometry. In particular at the final scale \(\ell=(\log s)^C/\sqrt s\) in unit chord, the diameter, angular counts and T3 §4 simultaneous deletion statement use \(\ell\), even though the initial shell in (5) is wider.

## 4. Tensor estimate at larger initial heights

We use the lift and geometry event of T5 §2 with the shell in (5) in place of its old shell. For the lifted list X the reference is still Poisson with \(\Lambda=w s^2\,dy\), filled with this intensity inside K conditionally on the vertices. The reward coefficient in T5 (4) is \(c'=w(1+\lambda/(w v s))\). Insertion decreases the lifted density, giving the same factorial moment estimates. With a fixed sufficiently large logarithmic power put
\[
      H=(s/\delta)^{1/2}(\log s)^C,\qquad
      \mathcal D=\int |\nabla Y|^2\,d\sigma,\quad
      \mathcal U=\int Y^2\,d\sigma .
\]
On the geometry event \(0\le Y\le H/100\) and \(|\nabla Y|\le\sqrt H/100\) almost everywhere by the shell support estimate. Here \(H\le\widetilde O(s^{2/3})\). All exceptions can be set at the probability precision of T5 §2, in particular with ample slack for a fixed moment power \(p=\lceil(\log s)^3\rceil\).

We claim T5 (5) with this H, namely for N deterministic tests in the range of T5 (3), with supports disjoint up to area-null sets, radius r in scaled metric and coefficients \(Z_i\) as there,
\[
                    r^2\sum_i Z_i^2
                         \le\widetilde O(N+\mathcal D+E\mathcal D).    \tag{7}
\]
The tensor T is zero off the new geometry event. Its mean \(\tau_* I\) still has \(c_1\le\tau_*\le\widetilde O(1)\) by the angular mesh and count band. The two-input comparison in T5 (6) only uses the linear plane test T210 (4), first arrivals, and the cap on intercepts and slopes. It is valid for \(H=o(s)\) since that cap is then below the clock ceiling and the bounds are fixed at each s. In the verification of T210 (6)–(8), \(|W''|\le C/s\) through \(O(H)\) in the extended clock including negative arguments, and \(W'\) is bounded above and below there. On the near branch through \(C\sqrt H\) the quartic and squared slope errors divided by the squared offset are \(O((1+H)/s)=o(1)\). Beyond that branch the Q term still absorbs the bounded intercept and slope tests. Consequently the interpolation and fourth-site criterion there are valid with
\[
 \eta_0=C P_*^4(1+|\nabla Y|^2)/s,\qquad
       \eta'=\eta_0+P_*^2 |M(o)| ,
\]
where \(P_*\) is a sufficiently large logarithmic power and \(M=\sum_i m_i\Psi_i\) is a small test tensor. In particular \(\sup\eta_0=o(1)\) on the geometry event. The altitude integral S208 (12) is geometric in the angular offsets. The exceptional area bound T238 (4) continues by T5 §3, since deletion of the true witnesses increases their list weight and the hidden witnesses have unchanged intensity.

One change in using T238 (7) is necessary. Wherever \(P_*^2|M|\le\eta_0\), pay the entire loss \(\eta_0+2\eta'{\bf1}_{\mathcal B}\) by \(5\eta_0\), whose integral is \(\widetilde O(1+\mathcal D)\). Elsewhere on support i the criterion has threshold at most a logarithmic power times \(s^{-1}+|m_i|\), chosen at most one by the coefficient restriction. T238 (4) bounds the integrated extra loss there by \(\widetilde O(1+r^2 m_i^2)\). This uses no estimate \(\sup\eta_0\le\widetilde O(s^{-1/2})\). Summing gives the lower comparison in T5 §3, and its coefficient rounding and entropy argument proves (7).

## 5. Motion beyond the former last scale

Set
\[
 S=s^{1/3}\delta^{-1/6},\qquad
   (\log s)^{B_*}\le t\le 2 S,\qquad
        \omega_t=(H+t^2)/s .
\]
Uniformly \(S=O(s^{7/18}),\ H\le\widetilde O(S^2)\) and
\[
               \omega_t=o(1),\qquad
                    t\omega_t\le\widetilde O(\delta^{-1/2}).           \tag{8}
\]
Use the local fields and disjoint charts of T5 §4, with \(A_j,J_j,B_j\) there defined by W211 (1)–(5). Use the enlarged gauge \(A_j^\circ\) with an inscribed cutoff ball of radius \((1+H/s)^{-1}\). For N such patches write \(V=t^2 N^{-1}\sum_j(A_j^\circ)^2\). We show
\[
                   \|V\|_p\le\widetilde O
                              (\delta^{-1}+\|\mathcal D\|_p/N).        \tag{9}
\]

Here are the scale checks. In W211 §2 the chart second derivative bounds of the supporting plane and the first-order regularity estimates (4) there use the shell only for bounded supports, and \(t=o(\sqrt s)\). To estimate the central slope by nonnegativity one can evaluate at distance \(O(\sqrt H)=o(\sqrt s)\) in the same chart. Thus (3) and the exact trace identity remain in force. In §3 of W211 the cutoff and product trace estimates (12)–(13) require \(H/s=o(1),\ t\sqrt H/s=o(1)\); the bracket at a contact has size \(O(t^2)\) after subtracting the affine term, even if its slope is large. More explicitly the clock ratio error against the affine velocity costs \(O(t^2/s)\,O(\sqrt H t)=O(t^2)\), and the derivatives of the cutoff on its transition use only \(a_0=O(t^2),\ |b_0|=O(t)\). The cutoff gauge and the velocity formula have the same polynomial bounds on arbitrary lists as there. In particular the product divergence and the derivative of \(A_j^\circ\) cost \(O(1)\) on good lists. Only the original log density score changes by the factor \(c'/w\).

In the expansion W211 (14)–(18) retain \(\omega_t\) instead of bounding it by \(O(1/t)\). The contact first moment costs \(\widetilde O(t/s)\), the support Hessian differs from \(-I\) by \(O(\omega_t)\) and its third derivative is \(O(t/s)\). These follow from (14)–(15) there using \(t\sqrt H\le H+t^2\). For (16) there the two clock ratio errors are \(O(p_*^2/s)\) and \(O(|p_*|/s)\) where \(p_*=h_*-L_{\rm aff}\) is the supporting height less the affine reference, of size \(O(t^2)\), first derivative \(O(t)\), second bounded. The smooth multipliers in these errors have derivatives through order two bounded by \(O(t^{-j})\), since \(t(\sqrt H+t)/s=O(1)\). Hence the order j derivative of the velocity remainder costs \(O(t^{2-j}\omega_t)\) through order two. After the exact divergence cancellation W211 (17), the interpolation errors cost \(\widetilde O(\omega_t+1/t)\) per base. In particular the support Hessian error times the field value uses the first moment before estimation, and the third-order remainder on the main term is \(O(1/t)\) times a logarithmic power as in W211. Thus the score in chart j is
\[
                       c't^2 B_j+\widetilde O(t+t^2\omega_t).
\]

In the dyadic calculation T5 (7), (7) above suffices with containing disks of radius \(O(t)=o(\sqrt s)\). The projected scalar-mean replacement costs \(\widetilde O(t^2/s)\) in each \(B_j\), yielding
\[
       \frac{t^2}{N}\sum_j |B_j-2\tau_* A_j|^2
        \le\widetilde O\!\left(\delta^{-1}+(\mathcal D+E\mathcal D)/N\right)
\]
by (8). Integrate by parts with \(A_j^\circ V^{p-1}\) as in T5 §4. The error from the new score bound is at most \(\widetilde O(\delta^{-1/2}) E V^{p-1/2}\) by (8). The centered tensor replacement costs at most a logarithmic multiple of
\(E[V^{p-1/2}(\delta^{-1}+(\mathcal D+E\mathcal D)/N)^{1/2}]\).
Cross derivatives vanish on good geometry by separated patches, and the divergence and test-derivative terms are bounded in average by \(O(1+p/N)E V^{p-1}\) up to the same score-sized error and negligible exceptions. As in T5 no exceptional event is differentiated. Since \(c'\tau_*\) is bounded below, Hölder and absorption give (9).

## 6. Energy and integration

Take the fields built from the difference of radial smoothings in T5 §5 and rotate a packing of \(N\asymp s/t^2\) patches. Stop doubling at the first scale at least S. By (9), the deterministic first-scale slope approximation, and the final smoothing bound of T5 (10),
\[
 \|\mathcal D\|_p
   \le \widetilde O(\delta^{-1}+(S^2/s)\|\mathcal D\|_p)
                                    +C S^{-2}\|\mathcal U\|_p .        \tag{10}
\]
In detail each intermediate squared gradient increment integrated in probability area has p-norm at most \(\widetilde O(\delta^{-1}+(t^2/s)\|\mathcal D\|_p)\), by the chart identity \(tA_j=-\partial_i[g_j*(\psi_t-\psi_{2t})](0)\) and rotation averaging. Separate the last smoothed gradient before summing the earlier terms to keep its constant absolute.

Take \(d=S(\log s)^{-2}\). For the minimum over \(D(o,d)\), (5) gives
\[
       \|(\min Y)^2\|_p\le C(p s/(\delta d^2))^2
                              =\widetilde O(S^2\delta^{-1}).
\]
Indeed \(\delta d^4/s=s^{1/3}\delta^{1/3}(\log s)^{-8}\) dominates every fixed logarithmic power. The deterministic estimate G212 (7), integrated over centers as in T5 §5, now gives
\[
          S^{-2}\|\mathcal U\|_p\le
                   \widetilde O(\delta^{-1})
                          +C(\log s)^{-2}\|\mathcal D\|_p .
\]
Since \(S^2/s=O(s^{-2/9})\), (10) gives \(\|\mathcal D\|_p\le\widetilde O(\delta^{-1})\) and \(\|\mathcal U\|_p\le\widetilde O(S^2\delta^{-1})\). On half-ball inclusion \(Z\le3\int Y\,d\sigma\), and elsewhere \(Z\le s\) with negligible probability. Cauchy–Schwarz proves (2).

Finally (3) is Lipschitz on this interval since its functions have derivatives \(E Z\le2n\). At each differentiability point its derivative is that of any maximizing function there, by comparison at both signs of an increment. Therefore for a fixed C independent of L,
\[
  0\le\mathcal F_n(1-\delta)-\mathcal F_n(1-\delta_0)
       \le C n^{1/3}(\log n)^C\int_0^{\delta_0}u^{-2/3}\,du
                 \qquad(n^{-1/3}\le\delta\le\delta_0).
\]
Take \(\delta_0=(\log n)^{-L}\). By T17 (1) with \(L+1\), the unpenalized residual at \(1-\delta_0\) for all parameters in (3) has magnitude \(O(n^{1/3}\delta_0^{2/3}+n^{1/6})\). Choose L sufficiently large after C and J. This proves the upper bound in (1). For the lower bound evaluate at s equal to n and use monotonicity from \(1-\delta_0\). No estimate of the derivative at an arbitrary nonmaximizing parameter was required.

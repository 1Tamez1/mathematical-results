# TRANSFER T26 · Vertex counts and sharp volume deficits in an ordinary sample

26 December 2026. Take N iid volume-uniform sites in the solid three-ball, vertex count V and hull volume fraction U. Write \(P_j=\Pr(V_j=j)\) for the corresponding j-site probability and \(L_j(p)=E[U_j^p\mid V_j=j]\). Use the labelled constants of CELL P688 and the grand pressure F of TRANSFER T17. Put
\[
  D=12\pi c_3,\quad d_*=D/e,\quad h=h_*,\quad \kappa=9h/2,\quad
  c=27h^3/2,\quad r=\sqrt{d_*N}.
\]
For \(0<u<1,\ \ell=-\log u\), define at real \(t>0\)
\[
 R_t=t^{1/3},\quad x_t=t^{2/3}\ell,\quad
 a_t=(3h/x_t)^3-1,\quad \sigma_t=\sqrt h(1+a_t)^{-2/3},\quad
 E_t=N-t(1+a_t).
\]
Here \(\sigma_t\) means the scale at parameter \(a_t\) in T17. Use \(\epsilon>0\) arbitrarily small and write \(\eta_t=t^{-1/3+\epsilon}\). Implicit constants may depend on it and on all fixed bounds. Every displayed density uses a continuous version in the open volume interval. Define the two masses
\[
 P_{N,j}^-(u)=\Pr(V=j,\ U\le u),\qquad
 P_{N,j}^{\,0}(u)=\frac{u}{N}\frac{d}{du}P_{N,j}^-(u).
\]
Use a star to allow either superscript, and omit j in the subscript for the sum over j. The factor \(u/N\) is part of the density convention throughout.

## 1. Statements

First take \(4\le j\le N,\ j\to\infty\), with
\[
      c_0\le x_j\le (\log j)^L,\qquad E_j\ge\delta N
\]
for arbitrary fixed \(c_0,L,\delta>0\). Then
\[
 \boxed{
 \begin{split}
 A_{N,j}(u)&=\binom Nj P_j L_j(j a_j) u^{E_j}
                         \frac{j}{N\sigma_j\sqrt{2\pi R_j}},\\
 P_{N,j}^{\,0}(u)&= A_{N,j}(u)(1+O_\epsilon(\eta_j)),\\
 P_{N,j}^-(u)&=\frac N{E_j} A_{N,j}(u)(1+O_\epsilon(\eta_j)).
 \end{split}}                                                         \tag{1}
\]
Given \(V=j,\ U\le u\), the variable \(E_j\log(u/U)\) is within \(O_\epsilon(\eta_j)\) in total variation of a mean-one exponential. This holds also for the absolute error of densities integrated against any fixed polynomial weight. In (1) the ratio \(N/j\) is unbounded above.

Now take
\[
                      c_0\le x_r\le(\log r)^L,\qquad N\to\infty .       \tag{2}
\]
In particular this covers a missing fraction of order \(N^{-1/3}\) with any fixed positive coefficient. For any integer n with \(|n-r|\le C r^{1/3}\), C fixed,
\[
 \boxed{\quad
 P_N^*(u)=\sqrt{\pi n}\, A_{N,n}(u)(1+O_\epsilon(\eta_r)).
 \quad}                                                               \tag{3}
\]
Section 5 gives a relative evaluation of (1) and (3) by finite expressions without unknown constants. For the analytic form define
\[
  {\cal R}(t)= F(t,t a_t)-2t+\kappa R_t(1+a_t)^{2/3}.
\]
Then, with \(x=x_r\),
\[
 \boxed{
 P_N^*(u)=
 \frac{r^{5/6}u^N}{N\,\sigma_r\sqrt{2\pi}}\,
 \exp\left(2r-\frac{d_*}{2}-\frac{cR_r}{x^2}+{\cal R}(r)\right)
                                      (1+O_\epsilon(\eta_r)).
 }                                                                     \tag{4}
\]
Here \({\cal R}(r)=O_\epsilon(r^\epsilon)\). If \(|x-3h|\le r^{-\gamma}\) for any fixed \(\gamma>0\), it may be replaced by \(\alpha\log r+C_*-\tfrac12\log 2\) with relative error \(o(1)\) in (4). A fixed separated x has no such constant-term evaluation from this estimate.

Define on the integers \(G_\mu(j)\) proportional to \(\exp(-(j-\mu)^2/r)\), where
\[
                         \mu=r+\frac{c R_r}{2x^2}.
\]
Given \(U\le u\), the joint law of \(V,\ S=N\log(u/U)\) is within \(O_\epsilon(\eta_r)\) in total variation of \(G_\mu\) times an independent mean-one exponential. This also holds with the absolute difference integrated against
\((1+|j-r|/\sqrt r+s)^b\) for any fixed \(b\ge0\). Given U by density at u the corresponding assertion holds for V alone. In particular under either conditioning,
\[
 \boxed{\quad
   EV=r+\frac{c R_r}{2x^2}+O_\epsilon(r^{1/6+\epsilon}),
       \qquad \operatorname{Var}V=r/2+O_\epsilon(r^{2/3+\epsilon}).
 \quad}                                                               \tag{5}
\]
The correction to the mean is smaller than the standard deviation.

There is also a transition from a normal tail to a geometric one. If \(j/r\) is in a fixed compact subset of \((0,\infty)\), take \(\tau=1\) for \(j\ge r\) and \(\tau=-1\) for \(j\le r\), allowing either at equality. For either star under (2),
\[
 \boxed{
 \frac{\sum_{i:\,\tau(i-j)\ge0}P_{N,i}^*(u)}{P_{N,j}^*(u)}
 = (1+O_\epsilon(\eta_r))
       \sum_{l\ge0}\exp\left[-2\tau l\log(j/r)
                    +\frac{\tau c\, l}{j^2\ell^2}-\frac{l^2}{j}\right].
 }                                                                     \tag{6}
\]
At \(j/r\to z>1\) the limit is \(1/(1-z^{-2})\), and at \(j/r\to z<1\) it is \(1/(1-z^2)\). The sum uses the actual j and N in the transition range.

Use T14 (2)–(5) and §4 as extended by T17 (1)–(3) and §§2–5, T18 (1),(5),(8)–(9) and §3, T20R (1), and T21 (6)–(8). For the constant in (4) use CELL P688 (2) in T10 (7). Only the scalar grand law and fixed orders are needed. The use of (2) here is distinct from asymptotics at a typical missing fraction, or conditioning at a fixed positive fraction of the N sites being vertices.
## 2. Density at the imposed volume

Write \(a=a_j,\ R=R_j,\ q=j\ell=R x_j\). For (1), \(a\in[-1+(\log j)^{-L'},A]\) for sufficiently large fixed \(L',A\). Use \(W=-j\log U_j,\ Z=j(1-U_j)\) in the successful j-site experiment. Let \(f_{j,a}\) denote the density of W after weighting by \(U_j^{ja}\) and normalizing. We need an improvement over the global leading density estimate of T18 (6). For every fixed B, uniformly at \(|q'-q|\le(\log j)^B\),
\[
 \sqrt R f_{j,a}(q')=
                  \frac{1}{\sigma_j\sqrt{2\pi}}\,(1+O_\epsilon(\eta_j)).
                                                                         \tag{7}
\]

To prove it use T14 (3) at order one in the T17 grand law of parameter j, activity \(z=j^2/d_*\) in normalized volume probability and charge \(e^{-aZ}\). Use \(M\) for the count, \(X=(M-EM)/\sqrt j,\ H=(Z-EZ)/\sqrt R\) with the grand centering, and put \(z_0(q')=j(1-e^{-q'/j})\). The evaluation arguments \((j-EM)/\sqrt j,\ (z_0(q')-EZ)/\sqrt R\) both cost \(O_\epsilon(j^{-1/6+\epsilon})\). This follows from T17 (1) and \(g'(a)=x_j\), where \(g(a)=\kappa((1+a)^{2/3}-1)\). Also
\[
  \operatorname{Var}X=1/2+O_\epsilon(j^{-2/3+\epsilon}),\qquad
  \operatorname{Var}H=\sigma_j^2+O_\epsilon(j^{-1/3+\epsilon}),\qquad
  |\operatorname{Cov}(X,H)|=O_\epsilon(j^{-1/6+\epsilon}).
\]
Use T17 (2), its charge derivatives in (1), and the extended T14 (4). In particular \(\sigma_j\) is bounded below and grows at most logarithmically to a fixed power. The determinant differs from \(\sigma_j^2/2\) by \(O_\epsilon(j^{-1/3+\epsilon})\), since the covariance enters quadratically. The Gaussian term thus has the value at zero for the diagonal limiting scales to relative error \(O_\epsilon(\eta_j)\).

The term involving the third cumulant in T14 (2) is odd under simultaneous negation of its two arguments. Its derivative is \(O_\epsilon(j^{-1/6+\epsilon})\) by T14 (5) with the extended hypotheses, since the inverse integral is bounded by Gaussian moments using the uniform lower bound on the covariance matrix. Thus this term costs \(O_\epsilon(\eta_j)\) here as well. In these estimates take smaller initial exponent losses to absorb products and logarithms. The scaled remainder in T14 (3) is already \(O_\epsilon(\eta_j)\). Divide by the scaled count mass \(1/\sqrt\pi+O_\epsilon(\eta_j)\) of T17 (3). The Jacobian \(e^{-q'/j}\) and the conversion from exponential to power tilt have relative effects \(O_\epsilon(\eta_j)\), the latter by T18 (5) and \(q'-z_0(q')=O_\epsilon(\eta_j)\). This proves (7).

The density version used here is continuous on \(q'>0\), by T21 (6)–(8) and the smooth change of variable and tilt. Thus the right-continuous version in the expansion agrees with it. Moreover
\[
               e^{(1+a)q'}f_{j,a}(q')\ \text{is nondecreasing},
           \qquad f_{j,a}(q')\le 1+a\quad(q'>0).                       \tag{8}
\]
Indeed the common maximum scale gives the first assertion by T14 §4 with the power tilt. Alternatively multiply its exponentially tilted version by the conversion factor. Integrating the consequent lower bound on the density to the right of any \(q'\) proves the second assertion since \(1+a>0\).

Choose the j vertex labels and integrate the remaining sites inside the hull as in T21 (6). With \(s=E_j\log(u/U)\), the exact joint subdensity on \(V=j,\ U\le u\) is
\[
     \binom Nj P_j L_j(ja)u^{E_j}\,\frac{j}{E_j}\,e^{-s}
                            f_{j,a}(q+s j/E_j),\qquad s\ge0.            \tag{9}
\]
In fact the ratio of the two weights on the j-site list is \(U^{N-j-ja}\). Apply (7) for \(s\le(\log j)^2\) using \(j/E_j\le1/\delta\), and (8) for the rest. The latter integral is smaller than every inverse polynomial relative to the leading density integral, even with fixed polynomial weights. At zero the joint density in (9) times \(E_j/N\) is \(P_{N,j}^0(u)\). This proves (1) and its conditional law. For \(a=0\) the exponent in (9) is exactly \(N-j\), as required by the direct vertex-label reduction.
## 3. Comparing nearby and separated counts

Assume (2). In any fixed compact interval \(0<b_0\le j/r\le b_1<\infty\), (1) holds with enlarged bounds, \(N/E_j=1+O(1/r)\). The second quantity in (1) and the ceiling mass therefore have the common expression
\[
 P_{N,j}^*(u)=\frac{R_j u^N}{\sqrt2\,\pi N\sigma_j}
   \exp\left(2j(1-\log(j/r))-\frac{j^2}{2N}
                    -\frac{c}{j\ell^2}+{\cal R}(j)\right)
                                      (1+O_\epsilon(\eta_r)).          \tag{10}
\]
Indeed by T17 (3) and T18 (5) with Stirling,
\[
  P_j L_j(j a_j)
   =j!\,(j^2/d_*)^{-j}e^{F(j,j a_j)}
           \frac{1+O_\epsilon(\eta_j)}{\sqrt{\pi j}}
   =\sqrt2(D/j)^j e^{F(j,j a_j)-2j}(1+O_\epsilon(\eta_j)).
\]
The remaining factorials give
\[
 \binom Nj(D/j)^j=(2\pi j)^{-1/2}
       \exp\big(2j(1-\log(j/r))-j^2/(2N)\big)(1+O(1/r)),
\]
using \(\log((N)_j/N^j)=-j^2/(2N)+O(1/r)\) for the falling factorial. Finally \((1+a_j)j\ell-\kappa R_j(1+a_j)^{2/3}=-c/(j\ell^2)\).

It is essential to control the variation of the residual in (10). On the entire real interval \(b_0 r\le t\le b_1 r\),
\[
             {\cal R}(t)=O_\epsilon(t^\epsilon),\qquad
                         t{\cal R}'(t)=O_\epsilon(t^\epsilon).         \tag{11}
\]
For the value use T17 (1). For the derivative use the exact partial derivatives \(tF_t=2 EM,\ tF_b=-EZ\) at \(b=t a_t\), with M and Z at parameter t and its current charge. Since \(ta_t'=-2(1+a_t)\), differentiating
\(F(t,t a_t)-2t+(1+a_t)t\ell\) by \(t\partial_t\) gives
\[
  2(EM-t)+(2+a_t)EZ-(1+a_t)t\ell
      = R_t(2B(a_t)+x_t)+O_\epsilon(t^\epsilon)
      = \frac{c}{t\ell^2}+O_\epsilon(t^\epsilon).
\]
Here T17 (1) has \(B(a_t)=x_t(a_t-1)/4\). The differentiated expression before taking its derivative equals \({\cal R}(t)-c/(t\ell^2)\), proving (11). This argument does not differentiate the error in a prescribed integer-count formula.

For later use restrict each sum to a sufficiently large compact interval in \(j/r\). We justify this for the full sum relative to its center and for each outward tail relative to its starting mass. By T21 (6)–(8) both masses are bounded by
\[
                  C\binom Nj H_j^*\,u^{N-3}/(N-3).
\]
By T20R (1) for any \(\zeta>0\) the binomial factor times \(H_j^*\) is at most
\[
          C_\zeta\exp\big(2j(1-\log(j/r))+\zeta j\big)
\]
for all j, using \(j!\ge(j/e)^j\). To compare to an arbitrary compact interval that includes large \(j/r\), we need only the relevant **side**. For the full sum compare to \(j/r\) near one. For a lower tail starting at \(j\le r\) in the specified compact interval compare only smaller counts to j, and for an upper tail starting at \(j\ge r\) compare only larger ones. The function \(2v(1-\log v)\) increases strictly from zero to 2 on \([0,1]\) and then decreases strictly to \(-\infty\). Thus in each of these comparisons choose the outer cutoff and then \(\zeta>0\) to obtain a loss at least a fixed positive multiple of r. The factors \(u^{-3}\) are bounded in (2), and the terms beyond the leading profile at the reference j in (10) cost \(o(r)\) in logarithms, apart from the common \(u^N\). Summing at most N terms preserves the exponential loss. This also handles fixed small counts including four.
## 4. Summing and conditioning

Let \(J_0(t)\) stand for the full positive main expression of (10) with real t in place of j. Comparing within the retained compact interval, the leading log profile has second derivative \(-2/t\). The derivative of the correction \(-c/(t\ell^2)\) is \(O(r^{-2/3})\). By (11) the remaining terms, including log prefactors and \(-t^2/(2N)\), have derivatives \(O_\epsilon(r^{-1+\epsilon})\). For \(|j-r|\le\sqrt r(\log r)^2\) it follows that
\[
  \frac{P_{N,j}^*(u)}{J_0(r)}
     =\exp\left(-\frac{(j-r)^2}{r}
                   +\frac{c(j-r)}{r^2\ell^2}\right)
                                       (1+O_\epsilon(\eta_r)).         \tag{12}
\]
Indeed the cubic profile remainder is \(O(r^{-1/2}(\log r)^6)\) and the quadratic correction remainder is \(O(r^{-2/3}(\log r)^4)\). The ratio on the left outside this window but inside the retained interval is bounded by
\(C\exp(-c_1(j-r)^2/r+C_1 r^{-2/3}|j-r|)\), negligible even after summation against polynomial weights.

Completing the square in (12) gives \(\exp(-(j-\mu)^2/r)\) times \(1+O(r^{-1/3})\). The sum of this discrete Gaussian is \(\sqrt{\pi r}(1+O(r^{-1/2}))\), with an analogous absolute \(O(r^{-1/2})\) error for the normalized first and second moments of \((j-\mu)/\sqrt r\) compared to the continuous law. Partition the line into intervals of length \(1/\sqrt r\) in the scaled variable and bound the quadrature error by that length times the integral of the absolute derivative. Thus (12) and the outside-window bounds give (4) and the count assertions with polynomial weights. For (3), (12) gives \(P_{N,n}^*(u)/J_0(r)=1+O_\epsilon(\eta_r)\) for the stated n, and use (1). When \(|x-3h|\le r^{-\gamma}\), \(|a_r|=O(r^{-\gamma})\). Integrate the charge derivative bound of T17 (1) at fixed r from zero to \(a_r\) with exponent loss less than \(\gamma\). Use T10 (7) for the unweighted value. This proves the claimed replacement in (4).

For the ceiling law add S to the approximation. In the retained interval \(E_j/N=1+O(1/r)\), so (9) yields the mean-one exponential also under the scaling N, with the same weighted error, by integrating the difference of the two exponential densities. Outside the retained interval, putting \(t=u e^{-s/N}\) in T21 (6)–(8) bounds the joint subdensity by
\[
       C\binom Nj H_j^* u^{N-3} N^{-1} e^{-s(N-3)/N}.
\]
This handles all fixed polynomial weights. Integrating the first two scaled count moments gives (5) with the stated errors.

For (6) expand now at j, writing \(i=j+\tau l\) on the specified side. The first derivative \(-2\log(j/r)\) of the leading profile has sign making its linear contribution nonpositive. For \(l\le\sqrt r(\log r)^2\), the same remainder estimates as in (12) give the summands in (6) to relative error \(O_\epsilon(\eta_r)\). Larger l in the retained interval are negligible by the same quadratic bound using the nonpositive linear term. The outward comparison of §3 handles the rest. The model sum contains 1 and its extension beyond this window has negligible relative cost by the quadratic term. This proves (6). At a separated limiting ratio the summands have a common geometric majorant, which gives the displayed limits.

## 5. Removing unknown inputs

Use the finite expressions \(T_p^{(j)}\) of T18 §5 at count j for integer powers p, on one common mesh for all powers at that count, including the negative-power prescription there. In particular retain the rule rejecting a failure of test 2 in T4 before applying test 3. These expressions concern successful j-site lists and do not require a separate calculation of the N-site probability.

Compute
\[
 \widehat h_j=
   \frac{-2\log(T_j^{(j)}/T_0^{(j)})}
              {9R_j(2^{2/3}-1)},\qquad
 \widetilde a_j=(3\widehat h_j/x_j)^3-1 .
\]
Choose an integer p within two of \(j\widetilde a_j\). In \(A_{N,j}\) use \(T_p^{(j)}\) for \(P_j L_j(j a_j)\), \(p/j\) in place of \(a_j\) elsewhere including \(E_j\), and \(\widehat h_j\) for h. In (1) use the same \(E_j\) replacement in \(N/E_j\). This preserves the relative errors. In fact for each fixed \(\xi>0\), \(\widehat h_j-h=O_\xi(j^{-1/3+\xi})\) by T18 (1),(9). The same holds for \(\Delta=p/j-a_j\), with the fixed parameter bounds enlarged if necessary. After substitution the prefactors cost relative \(O_\epsilon(\eta_j)\), since \(E_j\ge\delta N\) and \(1+a_j\) is at least an inverse logarithmic power. The log cost for \(L_j\) times the volume power is at most
\[
        O_\xi(|\Delta| j^\xi)
                    +O\big(R_j(\log j)^{C_2}\Delta^2\big),
\]
by T18 (1) with its derivative, since the linear terms cancel by \(R_jg'(a_j)=j\ell\). Take \(\xi\) sufficiently small.

To choose n in (3) without \(d_*\), put \(m=\lfloor\sqrt N\rfloor\) and use
\[
   \widehat D=m\exp\left(
            \frac{\log T_0^{(m)}+(9\widehat h_m/2)R_m}{m}\right),
      \qquad \widehat r=\sqrt{\widehat D N/e}.
\]
By P688 (2) and the estimate on \(\widehat h_m\) we have
\(\log(\widehat D/D)=O_\xi(m^{-1+\xi})\), hence \(\widehat r-r=O_\xi(r^\xi)\). Take any integer n within two of \(\widehat r\). This suffices for (3). For (6) one may also replace r in the weights by \(\widehat r\) and h in c by \(\widehat h_j\), retaining the requested tail side. For the contributing offsets \(l\le\sqrt r(\log r)^2\) the exponent change costs \(O_\epsilon(r^{-1/2+\epsilon})\), and the quadratic cutoff still applies beyond this range. Rounding that reverses the apparent side within \(O_\xi(r^\xi)\) of r has no effect on this estimate.

Thus (1),(3) admit relative equivalents with independent finite inputs. The prescribed tolerances in the integers allow ordinary high-precision approximations in their selection. The formulas give no practical onset. In particular the subpower log bound on \({\cal R}\) at separated parameters would not justify dropping that factor in (4).

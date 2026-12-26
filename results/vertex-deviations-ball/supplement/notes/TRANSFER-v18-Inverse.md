# TRANSFER T18 · Inverse moments, power corrections and both sides of the hull volume law

26 December 2026. Take iid uniform volume sites in the solid three-ball, vertex count \(V_N\) and covered fraction \(U_N\). Keep \(k\to\infty\), \(m=N-k\ge0\), \(P_k=\Pr(V_k=k)\), \(Q_k\) the law conditional on \(V_k=k\) in the k-site experiment. Put
\[
 L_k(p)=E_{Q_k}U_k^p,\quad W=-k\log U_k,\quad Z=k(1-U_k),\quad R=k^{1/3},
\quad v=4\pi/3,\quad d_*=12\pi c_3/e
\]
with \(c_3\) labelled. Use the constants and grand pressure of T17. Thus
\[
  \kappa=9h_*/2,\quad g(a)=\kappa((1+a)^{2/3}-1),\quad
  \sigma_a^2=h_*(1+a)^{-4/3},\quad
  B(a)=(\kappa/6)(a-1)(1+a)^{-1/3}.
\]
Take arbitrary fixed \(L,A>0\). Throughout, uniformly,
\[
       -1+(\log k)^{-L}\le a\le A,\qquad 0\le b=m/k\le A .
\]
An \(\epsilon>0\) in an error may be any fixed number, the constants depending on it and the fixed parameters. A tilde allows fixed logarithmic powers.

## 1. Statements

Put \(J(a)=B(a)^2+a g'(a)^2/2\). For all such a,
\[
 \boxed{
 \begin{split}
 \log L_k(ka)
   &= F(k,ka)-F(k,0)-k^{-1/3}\big(J(a)-J(0)\big)
                             +O_\epsilon(k^{-2/3+\epsilon}),\\
 \log L_k(ka)&=-R g(a)+O_\epsilon(|a| k^\epsilon).
 \end{split}}                                                         \tag{1}
\]
The first error retains its bound under any fixed number of derivatives in a. The second error after any positive fixed derivative is \(O_\epsilon(k^\epsilon)\). In particular under \(Q_k\) tilted by \(U_k^{ka}\) the cumulant of order j of W is
\[
             (-1)^{j+1}R g^{(j)}(a)+O_\epsilon(k^\epsilon),\quad j\ge1 .
\]
This covers inverse powers up to an inverse logarithmic relative gap from the limiting pole. The exact pole itself, \(p=3-k\), and the affine disintegration near it are CELL I180.

For \(x=g'(a)>0,\ q=-k\log(1-k^{-2/3}x),\ t=|a-b|\sqrt R\), use \(s=\operatorname{sign}(a-b)\), choosing either sign at equality. Put
\[
 E=\{s(k^{2/3}(1-U_N)-x)\le0\},\qquad
 {\cal B}(r)=e^{r^2/2}\Phi(-r)\quad(r\ge0),\qquad
 \eta_k=k^{-1/6+\epsilon},
\]
where \(\Phi\) is the standard normal distribution function. Then
\[
 \boxed{
 \begin{split}
 \Pr(V_N=k,E)&=\binom Nk P_k L_k(ka)e^{(a-b)q}
                                  {\cal B}(\sigma_a t)(1+O_\epsilon(\eta_k)),\\
 \frac{\Pr(V_N\ge k,E)}{\Pr(V_N=k,E)}
       &=1+\frac{d_*m}{(k+1)^2}\big(1+O_\epsilon(\eta_k)\big).
 \end{split}}                                                         \tag{2}
\]
Section 5 gives an independent finite relative substitute including for \(a<0\). Under either of these joint conditions,
\(s(q+k\log U_N)/\sqrt R\) is within \(O_\epsilon(\eta_k)\) in total variation of the density
\[
          {\bf1}_{y\ge0}\frac{e^{-t y}\gamma_{\sigma_a^2}(y)}
                                        {{\cal B}(\sigma_a t)}
\]
where \(\gamma_c\) denotes the centered normal density of variance c. Its product by t tends to a mean-one exponential in total variation when \(t\to\infty\). For either count condition \(\mathcal C=\{V_N=k\}\) or \(\{V_N\ge k\}\),
\[
 \log\Pr(E\mid\mathcal C)
      =-R\left(\frac{27h_*^3}{2x^2}+(1+b)x-\frac{9h_*}{2}(1+b)^{2/3}\right)
              +\log{\cal B}(\sigma_a t)
              +O_\epsilon(|a-b| k^\epsilon+\eta_k).                    \tag{3}
\]
Thus every fixed \(x>0\) occurs for an appropriate choice of the fixed parameters. For fixed negative a the upper-deficit tail is on the other side of the unweighted center from the range in T15. The logarithmic estimate (3) alone gives no elementary relative approximation at separated fixed a and b.

Use CELL G167 (2), I180 (2), G185 (3), T1 §2, T4 §§1–7, T10 (1)–(2), T14 (1) and the count conclusion, T15 §§2–4, T16 angular estimates and T17 (1)–(3) with the extended T14 bounds. For nonnegative charge the original T3 geometry used by T4 is needed only for a nonnegative integer power. No hypothesis on negative charge is inferred from nonnegative charge by analytic continuation.

## 2. Nearly flat samples

First, G167 (2) at activity \(k^2/d_*\), with T14 at zero charge, bounds the log gain of any container over the ball at count k by \(O(\log k)\). Thus G185 (3) yields
\[
                  E_{Q_k} e^{(1-4/k)W}\le e^{C k^{3/7}}.               \tag{4}
\]
This use of the unrestricted inverse moment is below the pole by one. For the other input T17 (1),(3) imply
\[
   e^{-C R}\le E_{Q_k}e^{-aZ}\le e^{C R}
\]
also with \(L+1,2A+1\) in the parameter band. Write \(\delta=(\log k)^{-L}\). We show that for \(H=R(\log k)^C\) with C sufficiently large, all contributions from \(W>H\) to **either** exponential \(e^{-aW},e^{-aZ}\), multiplied by any fixed power of \(1+k+W\), are \(O(e^{-R\log k})\) in unnormalized \(Q_k\) expectation.

Indeed both exponentials are bounded by \(e^{(1-\delta)W}\). Up to \(W\le\delta k/2\), \(Z\ge W-W^2/(2k)\), so
\[
          (1-\delta)W\le (1-\delta/2)Z-\delta W/4 .
\]
Use the preceding exponential bound at \(a=-1+\delta/2\), absorbing the polynomial into half the gain. For \(W>\delta k/2\), (4) pays for everything except the factor \(e^{-(\delta-4/k)W}\), which beats its cost even after polynomial multiplication. This proves the claim. In particular we may differentiate the integrals to any fixed order in this band using (4) with slack.

## 3. Converting the exponential charge

Let \(E_a\) denote expectation under \(Q_k\) normalized after multiplication by \(e^{-aZ}\). By T17 all fixed cumulants of Z there are \((-1)^{j+1}R g^{(j)}(a)+O_\epsilon(k^\epsilon)\), with the corresponding derivative estimates. The finite moment partition formula gives
\[
        E_a Z^2=R^2g'(a)^2+O_\epsilon(R k^\epsilon),\qquad
                   E_a Z^p=\widetilde O_p(R^p) \quad (p\ge1)
\]
including after any fixed number of differentiations, with the displayed leading term differentiated too.

The conversion factor is \(E_a \exp(-a(W-Z))\). On \(W\le H\), \(W-Z=\sum_{i\ge2}Z^i/(i k^{i-1})=\widetilde O(k^{-1/3})\). Its contribution in this expectation is
\[
                  1-\frac{a}{2k}E_a Z^2+O_\epsilon(k^{-2/3+\epsilon}), \tag{5}
\]
including all fixed derivatives. To check differentiation fix an order p and truncate both the series for \(W-Z\) and the outer exponential after degree \(J_0>6(p+2)\). The tails and their explicit a derivatives up to p on this set are \(\widetilde O_{J_0,p}(k^{-(J_0+1)/3})\), since the first series tail is \(O(k(H/k)^{J_0+1})\). Differentiating the normalized law costs at most \(C_p k^p\) by \(Z\le k\). For retained monomials remove the event at negligible cost by §2. A product of r factors from the inner series of total Z degree i costs at most \(\widetilde O(R^i/k^{i-r})\), also for its derivatives, by the moment estimates. Since \(i\ge2r\), only \(r=1,i=2\) can have cost above \(k^{-2/3}\) times logarithmic powers. The discarded part of the full conversion on \(W>H\) and its normalized derivatives are negligible directly by §2. This proves (5). Taking logarithms and using T17 (3) gives the first line of (1). The derivative estimate for the second line follows from T17 (1). Integrate from a zero to retain the factor \(|a|\).

The variance and all fixed central moments now show that, in the power law, \((W-Rg'(a))/\sqrt R\) has all fixed absolute moment norms at most logarithmic, by the even moment formula. On \(0\le W\le H\), its unscaled density \(f_{k,a}(w')\) satisfies
\[
       \sqrt R f_{k,a}(w')
               =\gamma_{\sigma_a^2}\big((w'-Rg'(a))/\sqrt R\big)
                                                +O_\epsilon(\eta_k).    \tag{6}
\]
Indeed condition the T17 extension of T14 (1) on \(M=k\) and multiply by the conversion likelihood \(1+\widetilde O(k^{-1/3})\) there. No global pointwise bound on a growing inverse likelihood is required.

## 4. Thresholds at adjacent counts

Use the power change of T15 (7). With \(u=e^{-q/k}\), for each \(k\le j\le N\) put
\[
 c_j=k a-(j-k),\qquad a_j=c_j/j,\quad b_j=(N-j)/j,\quad
          D_j=\binom Nj P_j L_j(c_j) u^{-k(a-b)} .
\]
Then \(1+a_j=(k/j)(1+a)\) stays in the admitted band with \(L+1\) in place of L. The exponent difference \(c_j-(N-j)=k(a-b)\) never changes. We have \(\Pr(V_N=j,E)\le D_j\) by the choice of s. For \(j=k,k+1\) in the range we have
\[
              \Pr(V_N=j,E)
                  =D_j {\cal B}(\sigma_a t)(1+O_\epsilon(\eta_k)).      \tag{7}
\]
At k the residual integral over \(y\ge0\) is of \(e^{-t y}\sqrt R f_{k,a}(q-s\sqrt R\,y)\), taking the density zero at negative arguments. Use (6) on \(0\le y\le k^\xi\) for \(0<\xi<\min(1/6,\epsilon/4)\) with smaller exponent loss. The threshold displacement \(q-Rx=\widetilde O(k^{-1/3})\) is negligible at this precision. On this interval all arguments are between 0 and H for sufficiently large C. Outside use the moment bounds of §3 at sufficiently high fixed order and the Gaussian tail. Since \({\cal B}(\sigma_a t)\asymp(1+\sigma_a t)^{-1}\), this gives integrated absolute error \(O_\epsilon(\eta_k {\cal B}(\sigma_a t))\). Indeed the interval length cost is at most \(\min(k^\xi,1/t)\), and \(\sigma_a\) is at most logarithmic and bounded below. For \(j=k+1\) the log threshold \(-j\log u\) differs from \(j^{1/3}g'(a_j)\) by \(\widetilde O(k^{-1/3})\), and the argument of \({\cal B}\) changes by \(\widetilde O(k^{-5/6})\), since \(a_j-a,b_j-b=O(1/k)\). Use its bounded log derivative on the nonnegative axis from T15. This proves (7) and the stated total variation estimate at k. The exponential limit follows by rescaling the displayed reference density since \(t\sigma_a\to\infty\).

To compare neighboring coefficients, take the grand law at \(n=j\) with charge parameter \(a_j\). Its count masses at \(j+1\) and j are in ratio \(1+O_\epsilon(j^{-1/6+\epsilon})\) by T17. On each of these counts replacing \(e^{-c_j(1-U)}\) by \(U^{c_j}\) costs a relative \(\widetilde O(j^{-1/3})\) by (5) at the respective count with exponent fixed. Thus
\[
   \frac{P_{j+1}L_{j+1}(c_j)}{P_j L_j(c_j)}
       =\frac{d_*(j+1)}{j^2}\left(1+O_\epsilon(j^{-1/6+\epsilon})\right).
\]
Replacing \(c_j\) by \(c_j-1\) at \(j+1\) costs a relative \(\widetilde O(j^{-2/3})\) by integrating (1) in a over a length \(1/(j+1)\). The required bands hold also for this interval with enlarged fixed L. It follows that \(D_{j+1}/D_j=d_*(N-j)j^{-2}(1+O_\epsilon(\eta_k))\) for \(j<N\). As in T15 §3, the sum from \(k+2\) is at most \(O((m/k^2)^2)D_k\), negligible to the stated relative precision even with respect to the \(k+1\) term when \(m>0\). The upper tail changes conditioning in total variation by \(O(m/k^2)\). This proves (2) and the overshoot assertion. Divide by the count masses using T1 §2 and T10 (2). Apply the derivative estimate of (1) between a and b and the algebraic rate identity of T15 §2 to obtain (3).

## 5. Evaluating the relative substitute with no unknown pressure

Use the T4 construction with its rational mesh \(H_k\), rejecting a failed test 2 before test 3. Write
\[
                   T_r=k!\,H_k^{3k}v^{-k-r}A_{k,r}\qquad(r\ge0)
\]
for integer r as in T15. To define \(T_{-l}\) for \(1\le l\le k\), form the polynomial
\[
     P_{k,l}(u')=2^{-l}\sum_{p=0}^{4096k}
                         \binom{p+l-1}{p}(1-u'/2)^p ,
      \qquad T_{-l}=\sum_i [u'^i]P_{k,l}\, T_i .                       \tag{8}
\]
Here \(T_i\) are the exact finite expressions on one common mesh, even in a sum with alternating signs. Then uniformly over **integer** r with \(-1+(\log k)^{-L}\le r/k\le A\),
\[
                    T_r=P_k L_k(r)(1+O(e^{-(\log k)^2})).              \tag{9}
\]
For \(r<0\) this requires a new comparison on the weighted lists. Under the prescribed exponential charge first take the T16 event with failure power 4 and its close-pair test at \(k^{-(p_0+3)}\), where \(p_0=\lceil\log_2 k\rceil\). Conditioning on \(M=k\) costs \(O(\sqrt k)\) by T17. The bound \(O(k^{7/2} k^{-2(p_0+3)})\) suffices for the desired error. Pass to the power using §2 outside \(W\le H\) and the bounded conversion factor inside. Thus the original good-list conditions of T4 §5 still have the required probability. All tests on their deterministically moved lists and the converse for accepted representatives are those of T4 §§4–6. In the lower comparison the radial change \(r'\mapsto r'/(1-\tau+\tau r')\), \(\tau=k^{-(p_0+2)}\), moves each site by \(O(\tau)\), so changes the hull volume fraction by a multiplicative \(1+O(\tau)\) on that event by the inscribed ball. This costs \(e^{O(k\tau)}\) also for negative r. Cube fluctuations cost \(e^{O(kH_k)}\). The upper bound from the enlarged ball still uses the homogeneous factor \((1+4H_k)^{3(k+r)}\). Finiteness holds by I180 for the stated range for large k. Consequently the sum of the **inverse** powers of representative fractions times the common ordered cube mass approximates \(P_k L_k(r)\) with the required relative precision.

Each accepted representative volume fraction is in \([1/64,2]\) for large k by the inscribed ball in T4 and the outer radius restriction. On this interval (8) approximates \(u'^{-l}\) to relative error \(O(e^{-k})\). Indeed put \(z'=1-u'/2\in[0,127/128]\). The tail of the nonnegative series relative to its sum is at most
\[
     (1+1/256)^{-4096k}
      \left(\frac{1-z'}{1-(1+1/256)z'}\right)^l
        \le (1+1/256)^{-4096k} 2^k .
\]
Summing first at each representative proves (9) by linearity. Substituting approximate continuous moments into the alternating sum would not justify (9). The finite quantities (8) can still be evaluated with the T4 asymptotic cost \(\exp(k^{1/2+o(1)})\) in bit operations to the relative precision in (9). Compute the nonnegative rational \(A_{k,i}\) exactly as in T4 with a fixed enlarged degree bound. Rounding v with \(k^2\) bits suffices for the final powers and sums, since the total absolute coefficient after evaluation at any \(u'\in[1/64,2]\) is at most \(\exp(O(k))\) by the binomial bounds, while \(u'^{-l}\ge2^{-k}\).

Finally from x and the indicated side s take
\[
 \widehat h=\frac{-2\log(T_k/T_0)}{9R(2^{2/3}-1)},\qquad
             \widehat a=(3\widehat h/x)^3-1 .
\]
Use any integer r within two of \(k\widehat a\), \(a'=r/k\), \(\sigma'=\sqrt{\widehat h}(1+a')^{-2/3}\). In the first line of (2) substitute \(T_r\) for \(P_k L_k(ka)\), \(a'\) for a in the exponential and \({\cal B}(\sigma'|a'-b|\sqrt R)\) for its final factor. This preserves the relative error, including if rounding reverses the apparent side. Indeed \(\widehat h-h_*=O_\xi(k^{-1/3+\xi})\) by (1),(9) for every fixed \(\xi>0\), so the changes in a and \(\sigma_a\) have that order after absorbing logarithms, and (9) holds with enlarged fixed ranges. The log cost in \({\cal B}\) is \(O_\xi(k^{-1/6+\xi})\). In the other factors use (1) between a and \(a'\). The linear term cancels against the threshold to within \(\widetilde O(|a'-a|k^{-1/3})\), leaving \(\widetilde O(R|a'-a|^2)+O_\xi(|a'-a|k^\xi)\). Taking \(\xi\) sufficiently small proves the claim. This finite prescription asserts no practical onset.

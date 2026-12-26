# TRANSFER T15 · Relative joint tails for vertex count and covered volume

26 December 2026. Take N iid volume-uniform points in the solid three-ball, vertex count \(V_N\), and covered volume fraction \(U_N\). Keep the actual integers \(k\to\infty,\ m=N-k\ge0\). Write \(Q_k\) for the all-vertex law at k, \(P_k=\Pr(V_k=k)\) and \(L_k(p)=E_{Q_k}U_k^p\) for real \(p\ge0\). Set
\[
 R=k^{1/3},\quad b=m/k,\quad d_*=12\pi c_3/e,\quad
 g(a)=(9h_*/2)((1+a)^{2/3}-1),\quad
 \sigma_a=\sqrt{h_*}(1+a)^{-2/3},
\]
using the labelled constants of T10. Define
\[
 {\cal B}(r)=\frac{1}{\sqrt{2\pi}}\int_0^\infty e^{-r y-y^2/2}\,dy
             =e^{r^2/2}\Phi(-r),\qquad r\ge0
\]
with \(\Phi\) the standard normal distribution function. In particular \({\cal B}(0)=1/2\) and \({\cal B}(r)\sim 1/(r\sqrt{2\pi})\) as \(r\to\infty\).

## 1. Statements

Fix \(A>0\). Uniformly for \(0\le a,b\le A\) use
\[
 x=g'(a)=3h_*(1+a)^{-1/3},\qquad
 q=-k\log(1-k^{-2/3}x),\qquad t=|a-b|\sqrt R .
\]
Choose \(s=1\) if \(a>b\), \(s=-1\) if \(a<b\), either sign at equality. The volume event is
\[
             E=\{s(k^{2/3}(1-U_N)-x)\le0\}.
\]
Thus for \(s=1\) the hull covers an unusually large fraction or meets the central threshold. For \(s=-1\) the range extends up to the unweighted central deficit. For every fixed \(\epsilon>0\) write \(\eta_k=k^{-1/6+\epsilon}\). Then
\[
 \boxed{
 \begin{split}
 \Pr(V_N=k,E)
      &=\binom Nk P_k L_k(ka)\,e^{(a-b)q}
                      {\cal B}(\sigma_a t)(1+O_{A,\epsilon}(\eta_k)),\\
 \frac{\Pr(V_N\ge k,E)}{\Pr(V_N=k,E)}
      &=1+\frac{d_*m}{(k+1)^2}\big(1+O_{A,\epsilon}(\eta_k)\big).
 \end{split}}                                                         \tag{1}
\]
Section 4 gives a finite substitution in the first line using T4 that requires neither \(c_3,h_*\) nor the evaluations \(P_k,L_k\) when the event is specified by x and s. This gives an independent relative equivalent for both joint probabilities. The second line resolves the first relative count increment even under the additional rare volume constraint.

Under either joint condition of (1),
\[
                 \frac{s(q+k\log U_N)}{\sqrt R}
\]
has total variation distance \(O_{A,\epsilon}(\eta_k)\) from the law with density
\[
          {\bf1}_{y\ge0}\frac{e^{-t y}\gamma_{\sigma_a^2}(y)}
                                        {{\cal B}(\sigma_a t)},          \tag{2}
\]
where \(\gamma_c\) is the centered normal density of variance c. When \(t\to\infty\), multiplication of this random variable by t gives a standard exponential limit in total variation.

A version retaining only limiting constants is
\[
 \boxed{
 \log\Pr(E\mid V_N=k)=
       -R\left(\frac{27h_*^3}{2x^2}+(1+b)x-\frac{9h_*}{2}(1+b)^{2/3}\right)
       +\log{\cal B}(\sigma_a t)
       +O_{A,\epsilon}(|a-b|k^\epsilon+\eta_k).
 }                                                                     \tag{3}
\]
The same holds given \(V_N\ge k\). For any fixed \(\delta>0\), exponentiating its main expression gives a relative equivalent for \(|a-b|\le k^{-\delta}\). For separated fixed a and b the displayed error can dominate the logarithmic prefactor. At \(N=k,\ 0<x<3h_*\) fixed, \(a=(3h_*/x)^3-1\), one instance of the relative result is
\[
 \Pr_{Q_k}(k^{2/3}(1-U_k)\le x)\sim
        L_k(ka)\frac{\exp(a R x)}{a\sqrt{2\pi R}\,\sigma_a}.
\]
The restriction \(x\le3h_*\) is substantive. We use no negative power law.

Use TRANSFER T1 §2, T2 (1),(4),(10) and §6, T4 (1), T10 (1)–(2) and §§2–4 including (6),(9)–(11), T14 (1) and the count conclusion. All charges used here are scalar. These assertions also hold under nonsingular affine images using the corresponding volume fractions.

## 2. A continuous change of power

Let \(\mathbb P_{k,a}\) denote the list law with density \(U_k^{ka}/L_k(ka)\) relative to \(Q_k\) for real a in the stated interval. Under this law set
\(W=-k\log U_k,\ Z=k(1-U_k)\).
Three estimates will be used. First, for the density \(f_{k,a}\) of W,
\[
  \sup_{w\ge0}
       \left|\sqrt R f_{k,a}(w)-
                 \gamma_{\sigma_a^2}((w-Rg'(a))/\sqrt R)\right|
                  \le O_{A,\epsilon}(\eta_k).                         \tag{4}
\]
Second, for each fixed \(0<\xi<1/6\),
\[
     \mathbb P_{k,a}(|W-Rg'(a)|> k^\xi\sqrt R)
                                =O_{A,\xi,J}(k^{-J})\quad(J>0).        \tag{5}
\]
Third, uniformly for two real powers,
\[
   \log\frac{L_k(ka)}{L_k(kb)}
       =-R(g(a)-g(b))+O_{A,\epsilon}(|a-b|k^\epsilon+\eta_k).           \tag{6}
\]

Indeed start under the prescribed exponential charge \(e^{-aZ}\), obtained by conditioning the T14 grand law at \(n=k\) on count k. Divide its joint density by its count mass to obtain (4) for that law. The additional factor to reach the power law is \(e^{-a(W-Z)}\le1\) divided by a normalization \(1+O_A(k^{-1/3})\). T2 (10) holds also at real powers \(ka\) by the same Taylor bound for \(1-U\le1/2\) and the bound \(1\le4(1-U)^2\) on the other range. The second moment bound there is from T2 (4) by decreasing tilt in the deficit. For \(W\le C R\) with C a sufficiently large fixed constant the factor differs from one by \(O_A(R^2/k)\). For \(W>C R\) the Gaussian term is negligible. This proves (4). In the prescribed exponential law all fixed absolute moments of \((Z-Rg'(a))/\sqrt R\) are bounded uniformly by T10 §4, using the cumulants (10)–(11) at all even orders. The power likelihood is bounded. On \(W\le C R\), \(Z=W+O(R^2/k)\), and on \(W>C R\) the increasing function \(k(1-e^{-W/k})\) exceeds \(Rg'(a)\) by a constant times R. Markov's inequality at arbitrarily high fixed orders proves (5).

In T10 (6) use instead the T14 count estimate at the center, with absolute error \(O_{A,\epsilon}(\eta_k)\) after scaling. This changes the error for each logarithm of the prescribed normalization to \(O_{A,\epsilon}(\eta_k)\). Apply the grand difference T10 (9) and the same power comparison to prove (6).

In this section allow any q satisfying \(|q-Rx|\le C R^2/k\) for a fixed C. The displayed q of §1 has this property. Under \(\mathbb P_{k,b}\), on \(s(W-q)\le0\), put \(y=s(q-W)/\sqrt R\). Changing the power to a gives the unnormalized measure on \(y\ge0\)
\[
 \frac{L_k(ka)}{L_k(kb)} e^{(a-b)q}
              e^{-ty}\sqrt R f_{k,a}(q-s\sqrt R\,y)\,dy,              \tag{7}
\]
where the density is zero at negative arguments. After removing the first two factors, replacement of \(\sqrt R f_{k,a}\) here by \(\gamma_{\sigma_a^2}(y)\) costs at most \(O_{A,C,\epsilon}(\eta_k {\cal B}(\sigma_a t))\) in integrated absolute error. In fact (4) gives the uniform bound \(O(\eta_k)\) before multiplication by \(e^{-ty}\), by the bounded normal derivative and the negligible normal tail at negative arguments of f. For \(t\ge1\) integrate at cost \(1/t\). For \(t\le1\) use (4) with smaller exponent loss on \(y\le 2k^\xi\) with \(0<\xi<\min(1/6,\epsilon/3)\), then (5) with this \(\xi\) and the Gaussian tail. The comparison \({\cal B}(\sigma_a t)\asymp_A(1+t)^{-1}\) follows by integrating first to \(1/(1+\sigma_a t)\) for the lower bound and dropping one of the exponent terms for the upper bound. This proves the claimed integrated error in both regimes.

The actual vertex list given \(V_N=k\) has law \(\mathbb P_{k,b}\) up to labels by T1 §2. Integrate (7) and multiply by \(\binom Nk P_k L_k(kb)\) for the first line of (1). Normalizing (7) gives (2) for the point condition. The exponential limit follows by rescaling \(y\mapsto t y\) and dominated convergence since \(\sigma_a\) stays bounded above and away from zero. Using \(q=Rx+O_A(k^{-1/3})\) in (7) and applying (6) yields (3) for that condition, since
\[
             g(a)-g(b)-(a-b)x
              =27h_*^3/(2x^2)+(1+b)x-(9h_*/2)(1+b)^{2/3}.
\]

## 3. Summing over larger counts under the same volume event

Write \(u=1-k^{-2/3}x=e^{-q/k}\). The event E concerns \(U_N\) and this fixed u regardless of how many vertices occur. For \(k\le j\le N\) put
\[
   m_j=N-j,\quad c_j=(ka-(j-k))_+,\quad
   a_j=c_j/j,\quad b_j=m_j/j,\quad p_j=c_j-m_j,\qquad
   B_j=\binom Nj P_j L_j(c_j) u^{-p_j}.
\]
Here \(p_j=\max(k(a-b),-m_j)\). Its sign agrees with s when nonzero. On the volume event \(U_N^{-p_j}\le u^{-p_j}\), so
\[
                 \Pr(V_N=j,E)\le B_j .                               \tag{8}
\]
For \(j=k,k+1\) within this range,
\[
         \Pr(V_N=j,E)=B_j\,{\cal B}(\sigma_a t)(1+O_{A,\epsilon}(\eta_k)).
                                                                         \tag{9}
\]
Indeed at \(j=k+1\), \(a_j-a,\ b_j-b\) are \(O_A(1/k)\), including when the positive part is zero. Its log threshold \(-j\log u=(j/k)q\) differs from \(j^{1/3}g'(a_j)\) by \(O_A(j^{-1/3})\), so use §2 at j with this threshold and the same side s. The argument \(\sigma_{a_j}|a_j-b_j|j^{1/6}\) changes by \(O_A(k^{-5/6})\). The log derivative of \({\cal B}\) is bounded on the nonnegative axis, since its negative equals the mean of a half-normal tilted by \(e^{-r y}\), decreasing in r by the variance formula. This proves (9).

For \(j<N\) we claim
\[
          B_{j+1}/B_j=\frac{d_* m_j}{j^2}
                                      (1+O_A(k^{-1/3})).              \tag{10}
\]
At fixed real exponent \(c_j\), T2 (1),(10) at reference j and charge \(c_j\) give
\[
        \frac{P_{j+1}L_{j+1}(c_j)}{P_j L_j(c_j)}
                =d_*\frac{j+1}{j^2}(1+O_A(j^{-1/3})).
\]
Decreasing \(c_j\) by at most one to \(c_{j+1}\) changes the numerator by relative \(O_A(j^{-2/3})\). Indeed for \(0\le h\le1,\ p\ge0\), \(L_i(p+h)/L_i(p)\) is between \(E_{Q_i}U_i=1-O(i^{-2/3})\) and one by monotone covariance and \(U_i^h\ge U_i\). Also \(0\le p_{j+1}-p_j\le1\), so the change in the u factor has relative size \(O_A(k^{-2/3})\). Inserting the binomial ratio proves (10).

If \(m>0\), terms at \(j\ge k+2\) have total mass at most \(O_A((m/k^2)^2)B_k\) by (8),(10). Relative to the mass at \(k+1\) this costs \(O_A((m/k^2)(1+t))=O_A(k^{-5/6})\) by (9)–(10). The adjacent ratio from (9)–(10) proves the second line of (1), with \(k^2\) freely replaced by \((k+1)^2\). The case \(m=0\) is immediate. The two joint conditions thus differ in total variation by \(O_A(m/k^2)\). This proves (2) for the upper tail. The ratio in (1) and the unconditional count ratio in T10 (2) give (3) for the upper tail as well. A small unconditional difference in count conditioning alone would not have justified (9).

## 4. A substitution using only the finite volume polynomials

For the given x and s in the permitted range the following prescription avoids the unknown constants in the first line of (1). Use T4 (1), with its mesh \(H_k\), polynomials \(A_{k,r}\) and volume \(v=4\pi/3\), to set
\[
 T_r=k!\,H_k^{3k}v^{-k-r}A_{k,r},\qquad
 \widehat h=\frac{-2\log(T_k/T_0)}{9R(2^{2/3}-1)},\qquad
 \widehat a=\max\{0,(3\widehat h/x)^3-1\}.
\]
Here r is a nonnegative integer. Use any integer \(r\ge0\) within two of \(k\widehat a\), put \(a'=r/k,\ \sigma'=\sqrt{\widehat h}(1+a')^{-2/3}\). For large k the inputs above are positive where needed. Then
\[
 \Pr(V_N=k,E)
   =\binom Nk T_r e^{(a'-b)q}{\cal B}(\sigma' |a'-b|\sqrt R)
                         (1+O_{A,\epsilon}(\eta_k)).                   \tag{11}
\]
Use the prescribed side s of the original event even when rounding changes the apparent ordering. No comparison at a negative exponent is used.

Indeed \(T_r=P_k L_k(r)(1+O(e^{-(\log k)^2}))\) uniformly over bounded \(r/k\), with the implicit fixed bound enlarged as necessary. By T10 (1) at \(m=k\), \(\widehat h=h_*+O_\xi(k^{-1/3+\xi})\) for arbitrarily small \(\xi>0\). Since x is bounded away from zero at fixed A, \(|a'-a|+|\sigma'-\sigma_a|=O_{A,\xi}(k^{-1/3+\xi})\). Hence the log of the \({\cal B}\) factor changes by \(O_{A,\xi}(k^{-1/6+\xi})\). In the other factors (6) gives
\[
 \log\frac{L_k(ka')}{L_k(ka)}+(a'-a)q
  = O_{A,\epsilon}\!\left(R|a'-a|^2+
             |a'-a|(k^{-1/3}+k^{\epsilon/3})+\eta_k\right),
\]
by Taylor expansion at \(g'(a)=x\). Taking \(\xi\) sufficiently small yields (11). The finite evaluations in T4 are asymptotic constructions. This substitution asserts neither a practical onset nor an elementary evaluation of the proportional constant term.

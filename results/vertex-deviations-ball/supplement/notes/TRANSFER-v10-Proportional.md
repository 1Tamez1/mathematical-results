# TRANSFER T10 · The proportional vertex tail and conditional volume fluctuations

26 December 2026. All logs are natural. Let \(V_N\) be the number of hull vertices of N iid uniform volume draws in the solid three-ball, \(P_k=\Pr(V_k=k)\), \(Q_k\) the law for k draws conditional on all being vertices, U the fraction of ball volume covered by their hull and \(L_k(m)=E_{Q_k}U^m\). Retain the actual integers \(k,\ m=N-k\). Put
\[
  D=12\pi c_3,\quad d_*=D/e,\quad \kappa=9h_*/2,\quad
  g(a)=\kappa((1+a)^{2/3}-1),\qquad \rho_k=k/N .
\]
Use the labelled constants of CELL P688 (2), including \(h_*>0,\alpha,C_*\), and Euler's e. The argument uses TRANSFER T1 (1)–(2), T2 (2)–(4),(10), T8 (2) and T9 (1). All estimates concerning a nonzero charge below are scalar. The unweighted expansion P688 (2) is used only in value.

## 1. Statements

Fix \(A>0\). Uniformly for \(0\le m\le Ak,\ k\to\infty\), with \(a=m/k\), there is \(\gamma_A>0\) such that for every fixed \(\epsilon>0\),
\[
 \boxed{
 \log L_k(m)=-k^{1/3}g(a)
          +O_{A,\epsilon}(a k^\epsilon)+O_A(k^{-\gamma_A}).
 }                                                                    \tag{1}
\]
The main term here is a matching log equivalent uniformly for \(1\le m\le Ak\). At \(N=2k\) it gives
\[
 \log L_k(k)\sim-\frac{9h_*}{2}(2^{2/3}-1)k^{1/3}.
\]
Thus, with the same uniformity,
\[
 \boxed{
 \begin{split}
 \log\Pr(V_N=k)
    ={}&\log\binom Nk+k\log(D/k)-\kappa k^{1/3}\rho_k^{-2/3}
                +\alpha\log k+C_*\\
       &{}+O_{A,\epsilon}(a k^\epsilon)+O(e^{-c(\log k)^{2/3}}),\\
 \frac{\Pr(V_N\ge k)}{\Pr(V_N=k)}
    ={}&1+\frac{d_*m}{(k+1)^2}\big(1+O_A(k^{-1/3})\big).
 \end{split}}                                                         \tag{2}
\]
For \(m\le k^{1-\delta}\) with any fixed \(\delta>0\), exponentiating the displayed main expression in (2) gives a relative equivalent for both probabilities. For \(a\) bounded away from zero the error in (2) can exceed the logarithmic and constant terms. No elementary relative equivalent at proportional counts follows from (2) alone.

Set \(\mu_k=E_{Q_k}U\). For \(m/k^{5/6}\to s\) finite,
\[
 \boxed{\quad L_k(m)/\mu_k^m\longrightarrow\exp(h_*s^2/2).\quad}       \tag{3}
\]
Under the conditional law given \(V_N=k\) take U to be the volume fraction of the N-point hull. At every \(m/k\to a_0\in[0,A]\), with \(a=m/k\) still used in the centering, we have
\[
 \boxed{
 k^{5/6}\big[U-1+k^{-2/3}g'(a)\big]
            \ \Longrightarrow\ N\!\left(0,h_*(1+a_0)^{-4/3}\right)
 }                                                                    \tag{4}
\]
with convergence of every fixed positive absolute moment. In particular the weighted mean deficit is centered to error \(o(k^{-5/6})\) by \(3h_* k^{-2/3}\rho_k^{1/3}\). This also holds under conditioning on \(V_N\ge k\) in the sense of convergence in law. These results hold for nonsingular affine images using the corresponding volume fraction.

## 2. A local count estimate with a power error

Use the T2 notation \(P_j[b]=P_j E_{Q_j}e^{-b(1-U_j)}\), where \(U_j\) is the hull volume fraction at j vertices, and
\[
 z_t=t^2/d_*,\quad F(t,b)=\log\sum_{j\ge0} z_t^j P_j[b]/j! .
\]
The empty list succeeds with zero volume. The normalized sum gives the grand law at \((t,b)\), with count M. At integer \(k\to\infty\), uniformly for \(0\le b\le Ak\) and all integers j,
\[
 \sqrt k\,\Pr_{k,b}(M=j)
       =\frac{1}{\sqrt\pi}e^{-(j-k)^2/k}+O_A(k^{-\gamma_A}).           \tag{5}
\]
Indeed \(F_t=2 EM/t=2+O_A(t^{-2/3})\) by T9 (1), throughout a fixed multiplicative neighborhood of k, using \(2A\) if needed and holding b fixed. Put \(G_k(s)=E_{k,b}\exp(s(M-k)/\sqrt k)\), an entire function by factorial convergence. Let \(T=\sqrt{\log k}/10\). For real \(|s|\le T\), integration at fixed b gives
\[
 \begin{split}
  \log G_k(s)
    &= F(k e^{s/(2\sqrt k)},b)-F(k,b)-s\sqrt k\\
    &=s^2/4+O_A(k^{-1/6}|s|+k^{-1/2}|s|^3).
 \end{split}
\]
To pass to imaginary arguments set \(H(s)=G_k(s)e^{-s^2/4}-1\). On the bottom of the rectangle \(|\Re s|\le T,\ 0\le\Im s\le T\) we have \(|H|\le k^{-1/7}\) for k large. Elsewhere in it \(|H|\le1+2e^{T^2/4}\le k^{1/100}\) by the real bound. The harmonic function
\[
 C(s)=2\Im s/T+\Re(s^2)/T^2
\]
is nonnegative at the bottom and at least one on the other three edges. Therefore \(\log|H(s)|/\log k\le -1/7+(1/7+1/100)C(s)\) by the maximum principle, also if H has zeros by using the corresponding analytic exponential multiplier. On the imaginary axis through \(iT/5\) we have \(C\le 9/25\), so \(|H(iu)|\le k^{-1/13}\) for \(|u|\le T/5\) by reflection.

On the rest of \([-\pi\sqrt k,\pi\sqrt k]\), T2 (2) gives \(|G_k(iu)|\le\exp(-c_A u^2)+\exp(-k^{2/5})\), with a changed positive constant. Its integral there and that of the Gaussian tail are \(O_A(k^{-\gamma_A})\) for some \(\gamma_A>0\). Fourier inversion with \(u=\sqrt k\,\theta\) proves (5) since \(e^{-u^2/4}\) has inverse transform \(\pi^{-1/2}e^{-x^2}\). Decrease \(\gamma_A\) below \(1/13\) as needed. In particular
\[
 \begin{split}
 \log P_k[b]&=k\log(D/k)+F(k,b)-2k+\tfrac12\log 2
                                      +O_A(k^{-\gamma_A}),\\
 \log E_{Q_k}e^{-b(1-U)}
          &=F(k,b)-F(k,0)+O_A(k^{-\gamma_A}).                           \tag{6}
 \end{split}
\]
This follows using Stirling in \(P_k[b]=k!z_k^{-k} e^{F(k,b)}\Pr_{k,b}(M=k)\). The extraction constant in the first line cancels in the second.

## 3. Differentiated grand pressure and the first logarithm

For real \(t\to\infty\),
\[
 F(t,0)=2t-\kappa t^{1/3}+\alpha\log t+C_*-\tfrac12\log2
                                  +O(e^{-c(\log t)^{2/3}}).            \tag{7}
\]
Use (6) and P688 (2) at the closest integer and integrate the bound on \(F_t-2\). Thus T9 (1), with \(t_0=t/(1+a)\), gives for \(0\le a\le A+1\)
\[
 \mathcal R_t(a):=F(t,ta)-2t+\kappa t^{1/3}(1+a)^{2/3}
                                         =O_{A,\epsilon}(t^\epsilon). \tag{8}
\]
Every fixed positive derivative of this remainder satisfies the same estimate, with constants also depending on the order. To prove this without differentiating an asymptotic error, fix the desired order p, take an integer \(q>p\), and use T8 (2) for the qth derivative. It gives \(\|\mathcal R_t^{(q)}\|_\infty=O_{q,A,\epsilon}(t^{1/3+\epsilon/3})\) on this entire interval. Approximate the pth derivative on \([0,A]\) by differentiating the degree-\((q-1)\) interpolating polynomial on the forward grid \(a+j h,\ 0\le j<q,\ h=t^{-1/(3q)}\). The coefficients are fixed multiples of \(h^{-p}\) since the grid in units of h is fixed. Taylor's formula and exactness on polynomials of degree below q bound the error by \(C_q h^{q-p}\|\mathcal R_t^{(q)}\|_\infty\). Use (8) with exponent \(\epsilon/3\) for the polynomial contribution. Both bounds are \(O(t^{p/(3q)+\epsilon/3})\). Choose q sufficiently large. This proves in particular, uniformly for \(a,a'\in[0,A]\),
\[
 F(t,ta')-F(t,ta)=-t^{1/3}(g(a')-g(a))
                          +O_{A,\epsilon}(|a'-a|t^\epsilon).            \tag{9}
\]
No derivative in t of the averaged correction in P688 is taken.

Take \(t=k,\ a'=m/k\) and a zero in (9). Use (6) and T2 (10), costing only \(O_A(k^{-1/3})\) in log for replacing the exponential by the power. This proves (1). For \(m\ge k^{2/3}\), the leading positive magnitude is comparable to \(m k^{-2/3}\ge1\) and the errors are relatively small by taking \(\epsilon<1/3\). For \(1\le m<k^{2/3}\), use T1 (2) and \(g(a)=3h_*a+O(a^2)\). This yields the full matching assertion. The exact counting identity T1 (1), T2 (3) and P688 (2) give (2).

## 4. Fluctuations and the finite tilt

Write \(R=k^{1/3}\) and \(Z=k(1-U)\). For \(0\le a\le A\) take the prescribed exponential law with density proportional to \(e^{-a Z}\) relative to \(Q_k\). In the grand law for the same charge \(ka\) use \(Z=kD_K\). By (8) and the derivative estimate there, for each fixed p the grand cumulants are
\[
 \operatorname{cum}_p(Z)=(-1)^{p+1}R g^{(p)}(a)+O_{p,A,\epsilon}(k^\epsilon).
                                                                         \tag{10}
\]
Indeed differentiation in a is insertion of \(-Z\) in the log partition. Thus \(W=(R g'(a)-Z)/\sqrt R\) has all fixed absolute moments uniformly bounded in the grand law, by the moment and cumulant partition formula applied first at even orders. To obtain prescribed moment convergence we quantify the effect of conditioning in (6). For each fixed \(q\ge1,\epsilon>0\), conditional Hölder using orders arbitrarily high and \(\Pr(M=k)\asymp k^{-1/2}\) gives
\[
             E[|W|^q\mid M=k]=O_{q,A,\epsilon}(k^\epsilon).
\]
Consequently for each \(q\ge2\) the qth prescribed cumulant of Z is \(O_{q,A,\epsilon}(R^{q/2}k^\epsilon)\), by translation invariance at these orders and the same partition formula. Apply this also with A enlarged by one.

Let \(D_0(a)=\log E_{Q_k} e^{-a Z}-F(k,ka)+F(k,0)\), uniformly \(O_A(k^{-\gamma})\) on \([0,A+1]\) by (6) with some \(\gamma>0\). Its qth derivative for \(q\ge2\) is \(O_{q,A,\epsilon}(R^{q/2}k^\epsilon)\) by the two cumulant bounds. The same forward interpolation as in §3, now with \(h=R^{-1/2}k^{-\gamma/q}\), proves for every fixed \(p\ge1\),
\[
 |D_0^{(p)}(a)|\le O_{p,q,A,\epsilon}
         \big(R^{p/2} k^{-\gamma(1-p/q)+\epsilon}\big)=o(R^{p/2})       \tag{11}
\]
by choosing \(q>2p,\epsilon<\gamma/4\). It follows from (10)–(11) that all cumulants of W in the prescribed exponential law converge to those of the normal in (4), since \(-g''(a)=h_*(1+a)^{-4/3}\). This gives convergence in distribution by moment determinacy of the Gaussian and convergence of absolute moments by uniform bounds at higher even orders.

For the conditional hull given \(V_N=k\), the law of the vertex list up to labeling is \(Q_k\) weighted by \(U^m/L_k(m)\) by the counting argument of T1. Relative to the prescribed exponential law its unnormalized factor \(U^m e^{m(1-U)}\) is in \([0,1]\) and its expectation is \(1+O_A(k^{-1/3})\) by T2 (10). Thus its normalized density tends to one in each fixed finite \(L^p\). This proves (4) with moments by Hölder. T2 (3) gives the asserted weak convergence for the upper tail by vanishing total variation. The affine extension preserves both volume fractions and vertex counts.

At zero tilt the mean in (4) gives \(1-\mu_k=3h_* k^{-2/3}+o(k^{-5/6})\). If \(m=O(k^{5/6})\), the errors in (1) are \(o(1)\) and
\[
   \log L_k(m)=-3h_*m k^{-2/3}
                       +(h_*/2)m^2 k^{-5/3}+o(1),\qquad
                m\log\mu_k=-3h_*m k^{-2/3}+o(1).
\]
This proves (3). The curvature in (9) is essential for this correction. In particular powering the typical volume through the proportional regime would change the first log coefficient.

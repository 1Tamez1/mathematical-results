# TRANSFER T29 · The logarithm in the conditional missing volume

26 December 2026. Take the solid unit three-ball with volume probability and the labelled constants of CELL P688. Write \(P_k=\Pr(V_k=k)\), \(Q_k\) for the corresponding conditional law of k iid points given that all k are vertices, \(U\) for hull volume fraction, \(L_k(p)=E_{Q_k}U^p\). In the successful grand law of T17 take real size n, activity \(e n^2/(12\pi c_3)\) in normalized volume with count factorials, count M, volume weight \(e^{-aZ}\), \(Z=n(1-U)\), and log partition \(F(n,na)\). Use \(E_{n,a}\) for its expectation. At prescribed count k set \(n=k\) in Z and put \(W=-k\log U\). Write
\[
 R_n=n^{1/3},\quad \kappa=9h_*/2,\quad g(a)=\kappa((1+a)^{2/3}-1),\qquad
 B(a)=\tfrac{\kappa}{6}(a-1)(1+a)^{-1/3}.
\]
Take a compact nondegenerate interval \(I\subset(-1,\infty)\) containing zero. All charges are scalar. Use \(\lambda,K\) of CELL H672 (2) and \(C_D\) of CELL D457R (1), and put
\[
 \ell=\lambda+\tfrac43=\tfrac{26}{9}-\alpha,\qquad
 C=3(K-C_D),\qquad
 {\cal D}(n,a)=E_{n,a}Z-R_n g'(a).
\]
In particular \(2<\ell<26/9-1/40\) by CELL S702 (1).

## 1. Statements

There is a \(\gamma>0\) such that at zero charge
\[
 \boxed{
 \begin{split}
 E_{n,0} Z &= 3 h_* R_n+\ell\log n+C+O(n^{-\gamma}),\\
 E_{Q_k} Z,\quad E_{Q_k}W
              &=3h_*R_k+\ell\log k+C+O(k^{-\gamma}).
 \end{split}}                                                        \tag{1}
\]
The two prescribed expectations each have the displayed expansion. In both laws at their respective sizes t the mean sum of vertex depths \(1-|y|\) equals
\[
                 h_* R_t+\tfrac{\lambda}{3}\log t+K+O(t^{-\gamma}).
\]
Uniformly for \(a\in I\), with arbitrary fixed \(\epsilon>0\),
\[
 \log L_k(ka)=-R_k g(a)-a(\ell\log k+C)
                 +O_\epsilon\big(|a| k^{-\gamma}+a^2 k^\epsilon\big).    \tag{2}
\]
In the N-point experiment with \(m=N-k\in[0,k^{1-\delta}]\) for fixed \(\delta>0\), \(a=m/k\), both conditioning events \(\mathcal A=\{V_N=k\}\) and \(\mathcal A=\{V_N\ge k\}\) satisfy for some \(\gamma_\delta>0\)
\[
     E[k(1-U)\mid\mathcal A]=R_k g'(a)+\ell\log k+C
                                           +O(k^{-\gamma_\delta}).     \tag{3}
\]

Here is a sufficient and necessary comparison for power accuracy of the charged residual. Take any given smooth real function \(b\) on I. Suppose for some \(\zeta>0\)
\[
 \sup_{\substack{a\in I,\ 1\le\tau\le2\\ T\le u\le v\le 2T}}
 \left|\int_u^v
       \big({\cal D}(\tau t,a)-{\cal D}(t,a)-b(a)\log\tau\big)
                                                \frac{dt}t\right|
                                                    =O(T^{-\zeta}).    \tag{4}
\]
Then there is a smooth \(C(a)\) on I with \(C(0)=C,\ b(0)=\ell\), and some \(\eta>0\), such that
\[
 \boxed{
 \begin{split}
 {\cal D}(n,a)&=b(a)\log n+C(a)+O(n^{-\eta}),\\
 \log L_k(ka)&=-R_k g(a)-\log k\int_0^a b(v)\,dv
                          -\int_0^a C(v)\,dv+O(|a|k^{-\eta}).
 \end{split}}                                                        \tag{5}
\]
The errors retain a power saving under any positive fixed number of derivatives in a, dropping \(|a|\) in the second error. Conversely the first line implies (4). In particular (4) with \(b\equiv\ell\) would give a loss \(k^{-\ell a}\) beyond the stretched exponential, times a fixed function of a. Only the zero-charge comparison is established here. Estimate (2) alone gives no constant-order conclusion at separated nonzero ratios.

Use CELL D457R (1) with §1, R466 (4) with §1, H672 (2) first line, P688 (2), S702 (1), and TRANSFER T1 §§2,4, T10 (2), T17 (1),(3) with §§2–4 and T18 (1). All unweighted signed estimates are in the activity with count factorials. We use T17 estimates on a slightly larger compact interval.

## 2. Passing from signed intervals to a single size

Set
\[
        {\cal R}(n,a)=F(n,na)-2n+\kappa R_n(1+a)^{2/3}.
\]
All mixed differentiations of the grand sum below hold by locally uniform factorial domination. At fixed a,
\[
 \begin{split}
 \partial_a{\cal R}&=-{\cal D},\\
 n\partial_n{\cal R}
   &=2(E_{n,a}M-n)-a E_{n,a}Z+\tfrac{\kappa}{3} R_n(1+a)^{2/3}.
 \end{split}
\]
The term \(-a E Z\) comes from scaling the missing volume charge with n. The identity
\[
             2B(a)-a g'(a)+\tfrac{\kappa}{3}(1+a)^{2/3}=0
\]
cancels the entire term at scale \(R_n\). T17 (1) and the last paragraph of its §4, including the differentiated remainder of the mean count, now give for all fixed \(j\ge0\)
\[
       |\partial_a^j{\cal D}|+|n\partial_n\partial_a^j{\cal D}|
                                         =O_{j,\epsilon}(n^\epsilon).   \tag{6}
\]
This use of the count law avoids differentiating any signed asymptotic estimate.

Let \(A(n)\) be the unweighted grand mean sum of vertex depths. With \(m(n)\) the angular mean in R466, \(3m(n)=E_{n,0}Z\) up to an error smaller than any inverse power. Indeed radial integration gives equality on half-ball inclusion. Otherwise the deficit is bounded below by the volume fraction of a cap of height \(1/2\), while T17 (1) at zero and the moment partition formula give \(E Z^r=O_r(R_n^r)\) at every fixed positive integer r. Thus by R466 (4)
\[
              A(n)-\tfrac13 E_{n,0}Z
                            =-\tfrac49\log n+C_D+O(n^{-\gamma_0})       \tag{7}
\]
for some \(\gamma_0>0\). Insert (7) into the first line of H672 (2). For \(H(n)={\cal D}(n,0)-\ell\log n-C\) this gives, decreasing \(\zeta>0\) if necessary,
\[
        \sup_{T\le u\le v\le2T}
               \left|\int_u^v H(t)\frac{dt}t\right|=O(T^{-\zeta}).
\]
Choose \(u=T=n,\ v=n\exp(n^{-\zeta/2})\) and divide by \(n^{-\zeta/2}\). The average differs from \(H(n)\) by \(O_\epsilon(n^{-\zeta/2+\epsilon})\) by (6). This proves the first line of (1) with a power error. Equation (7) gives the claimed grand depth.
## 3. Count and volume conditioning

At zero differentiate the second line of T17 (3) and the first line of T18 (1). The changes from \(E_{k,0}Z\) to \(E_{Q_k}Z\) and to \(E_{Q_k}W\) are both \(O(k^{-1/3})\). In the prescribed law the directional height Y of D457R §1 has \(E Y(o)=E Z/3+\widetilde O(k^{-1/3})\). In detail, by the geometry estimate in that section the gauge height on half-ball inclusion is at most \(k^{1/3}\) times a fixed logarithmic power uniformly in direction outside negligible probability. There \(Y-k(1-r^3)/3=O(Y^2/k)\) for the radial value r. Both fields are polynomially bounded with the zero convention, the half-ball exception is negligible by T1 §4, and isotropy gives the mean at o. The tilde allows fixed logarithmic powers. D457R (1) now proves the prescribed depth formula, decreasing \(\gamma\) if necessary.

Under \(U^{ka}Q_k/L_k(ka)\) write \(E^a\) for expectation. By T18 (1), T17 (1) and (6),
\[
 E^a W=-\partial_a\log L_k(ka)
       =R_k g'(a)+{\cal D}(k,a)+O(k^{-1/3})
       =R_k g'(a)+\ell\log k+C+O_\epsilon(k^{-\gamma}+|a|k^\epsilon).
                                                                         \tag{8}
\]
Integration gives (2). For the nonnegative \(a\le k^{-\delta}\) of (3) use \(0\le W-Z\le W^2/(2k)\). T18 (1) gives \(E^a W^2=O(R_k^2)\). Conditional on \(V_N=k\) the hull has this power law by the same label decomposition as in T1 §2. Choose \(\epsilon<\delta\). For \(V_N\ge k\) the additional error is at most k times \(\Pr(V_N>k\mid V_N\ge k)=O(m/k^2)\) by T10 (2). This proves (3), including \(m=0\).

## 4. A criterion at fixed nonzero charges

Assume (4). Write \(D_0(n,a)={\cal D}(n,a)-b(a)\log n\). Apply the short interval argument of §2 to \(D_0(\tau t,a)-D_0(t,a)\), using (6) at both sizes. For some \(\nu>0\) the result is
\[
             D_0(\tau n,a)-D_0(n,a)=O(n^{-\nu})
                      \qquad(1\le\tau\le2,\ a\in I).                   \tag{9}
\]
For each fixed derivative order p the same difference with \(\partial_a^p\) is \(O_p(n^{-\nu/2})\). Indeed interpolate to degree \(j-1\) on a one-sided mesh within I with step \(n^{-\nu/j}\), \(j>4p+4\). By (6) and smoothness of b the jth derivative before interpolation costs \(O_{j,\epsilon}(n^\epsilon)\). Taylor's bound for the pth derivative on this mesh costs \(O(n^{-\nu+p\nu/j+\epsilon})\), sufficient with \(\epsilon<\nu/4\). At the endpoints derivatives are understood one-sided.

For any sufficiently large real N the uniformly convergent series
\[
 C(a)=D_0(N,a)+\sum_{j\ge0}\big(D_0(2^{j+1}N,a)-D_0(2^jN,a)\big)
\]
defines a smooth function by the derivative bounds. Its value is independent of N, since arbitrary real sizes between consecutive dyadic sizes have the same limit by (9). The same estimates give the first line of (5) with derivatives. At zero, (1) forces the two constant identifications. Use the first equality with \({\cal D}\) in (8) and the differentiated T18 error, and integrate from zero to a. This proves (5) for any sufficiently small \(\eta>0\). The converse follows by cancellation and integration.

For example, (4) on \([0,A]\) would give for \(m=N-k\in[0,Ak]\), \(a=m/k\), both the local probability and the upper tail equivalent to
\[
 \binom Nk\left(\frac{12\pi c_3}{k}\right)^k
  \exp\left(-\kappa R_k(1+a)^{2/3}+C_*-\int_0^a C(v)\,dv\right)
                    k^{\,\alpha-\int_0^a b(v)\,dv}
\]
by P688 (2), T1 §2 and T10 (2). This last implication requires the additional charged estimate (4). The signed unweighted input from H672 proves its specialization at \(a=0\) only.

# TRANSFER T14 · A mixed local limit for the vertex count and hull volume

26 December 2026. Take the solid unit ball in dimension three with volume probability \(\mu\), \(v=4\pi/3\), labelled \(w=e/(v\,12\pi c_3)\). In the successful grand law let the vertex list have intensity \(w n^2\,dy\) against ordinary volume, count factorials and charge \(\exp(-a Z)\), where
\[
 K=\operatorname{conv}(Y),\quad M=\#Y,\quad U=\mu(K),\quad
 R=n^{1/3},\quad Z=n(1-U),\quad W=-n\log U .
\]
Use \(W=\infty\) for zero volume. Take n a large integer, \(0\le a\le A\) with A fixed. Put
\[
 g(a)=(9h_*/2)((1+a)^{2/3}-1),\quad
 \sigma_a^2=h_*(1+a)^{-4/3},\qquad z(q)=n(1-e^{-q/n}) ,
\]
where \(h_*>0\) is as in T10. Write \(\gamma_c\) for the centered normal density of variance \(c>0\). A tilde allows fixed logarithmic factors. Negligible means smaller than every inverse polynomial in n.

## 1. Statements

For \(4\le j\le 2n\) take the version in §4 of the joint density
\(p_j(q)\,dq=\Pr(M=j,W\in dq)\). Uniformly for these j, \(0\le q<\infty\) and every fixed \(\epsilon>0\),
\[
 \boxed{
 \sqrt{nR}\,p_j(q)
    =\gamma_{1/2}\left(\frac{j-n}{\sqrt n}\right)
       \gamma_{\sigma_a^2}\left(\frac{q-Rg'(a)}{\sqrt R}\right)
                        +O_{A,\epsilon}(n^{-1/6+\epsilon}).
 }                                                                     \tag{1}
\]
Also \(\sqrt n\Pr(M=j)=\gamma_{1/2}((j-n)/\sqrt n)+O_{A,\epsilon}(n^{-1/6+\epsilon})\) for all integers j.

There is an expansion to any fixed order with the current grand cumulants. Put
\[
     x=EM,\quad y=EZ,\quad X=(M-x)/\sqrt n,\quad H=(Z-y)/\sqrt R,
 \quad C_r(s,t)=\operatorname{cum}_r(sX+tH).
\]
For a fixed nonnegative integer l, let \(E_l(u,v')\) be the inverse Fourier transform, with kernel \(e^{-i(su+tv')}\,ds\,dt/(2\pi)^2\), of
\[
 e^{-C_2(s,t)/2}
  \sum_{\substack{m_3,\ldots,m_{l+2}\ge0\\\sum (r-2)m_r\le l}}
           \prod_{r=3}^{l+2}\frac{(i^r C_r(s,t)/r!)^{m_r}}{m_r!}.       \tag{2}
\]
The indices in the sum are integers and the empty term is one. Write \(E_l^M\) for the one-dimensional inverse with t set to zero. Then
\[
 \boxed{
 \begin{split}
 \sqrt{nR}\,p_j(q)
     &=e^{-q/n} E_l\left(\frac{j-x}{\sqrt n},
                      \frac{z(q)-y}{\sqrt R}\right)
                             +O_{l,A,\epsilon}(n^{-(l+1)/6+\epsilon}),\\
 \sqrt n\Pr(M=j)
     &=E_l^M((j-x)/\sqrt n)
                             +O_{l,A,\epsilon}(n^{-(l+1)/6+\epsilon}).
 \end{split}}                                                         \tag{3}
\]
The count range in the second line is unrestricted. In particular at \(j=n\) division gives an expansion for the volume density in the prescribed exponential law. Errors are absolute after the indicated scaling. The expansion uses current cumulants and does not compute them all in terms of limiting constants.

Use T1 §2 for common radial scale, T5 (1)–(2) including count moments, T6 (1)–(2), T8 (1) at \(s=0\) with Y membership as the only labels, T9 (1), T10 §§2–4 including (10), and T13 (1). We use CELL P368 §2 for geometric locality, G362 §§2–3 for the local recursion and P363 §3 for the count inversion method. We give the extension to charged missing volume, both frequency ranges and the step removing smoothing. We only use fixed orders. The extra hidden sites in T8 are not part of M.

## 2. First and second moments

We have
\[
 \begin{split}
  x&=n+O_A(R),& y&=Rg'(a)+O_{A,\epsilon}(n^\epsilon),\\
 \operatorname{Var}X&=1/2+O_{A,\epsilon}(n^{-1/6+\epsilon}),&
 \operatorname{Var}H&=\sigma_a^2+O_{A,\epsilon}(n^{-1/3+\epsilon}),\\
 \operatorname{Cov}(X,H)&=O_{A,\epsilon}(n^{-1/6+\epsilon}).
 \end{split}                                                          \tag{4}
\]
The two means and the variance of H follow from T9 and T10. By T10 (10) the fixed absolute moments of H are uniformly bounded, first by the even moment formula and then Hölder. For \(X_0=(M-n)/\sqrt n\), the real transform in T10 §2 obtained by integrating the estimate on x at nearby activity gives
\[
             \log E e^{sX_0}=s^2/4+O_A(n^{-1/6}),\quad |s|\le2 .
\]
All fixed derivatives on \([-1,1]\) are bounded uniformly by these exponential moments and the positive lower bound on the transform. Thus the second derivative of the error at zero is \(O_{A,\epsilon}(n^{-1/6+\epsilon})\). Indeed use the forward degree-\((k-1)\) interpolation at steps \(n^{-1/(6k)}\) with fixed k large. An error in value \(O(n^{-1/6})\) and bounded kth derivative cost \(O_k(n^{-1/6+p/(6k)})\) at derivative order \(p<k\), by exactness through degree \(k-1\) and Taylor's remainder. This proves the variance assertion for X.

For the mixed term apply the same interpolation with \(p=1\) to \(E_{a+s/\sqrt R}X_0\) at \(0\le s\le1\), holding n fixed and changing only the charge parameter. Its value is \(O_A(n^{-1/6})\) by T9 for the enlarged range. Its kth derivative is the mixed cumulant with k further arguments \(-Z/\sqrt R\) under that charge, by differentiating the finite moments. It is uniformly bounded because at each charge we can center those arguments and use the moment bounds just proved. The derivative at zero is \(-\operatorname{Cov}(X,H)\), proving (4). In particular \(C_2\) is uniformly positive definite for large n.

## 3. Local expansion and inversion

For real \(\lambda,\nu\) with \(\lambda^2+\nu^2=1\) write \(S=\lambda X+\nu H\). We show, for fixed \(m\ge2,\ B>0,\ |u|\le(\log n)^B\),
\[
 \begin{split}
 |\operatorname{cum}_r(S)|&\le O_{r,A,\epsilon}(n^{-(r-2)/6+\epsilon})
                                                   \quad(2\le r\le m),\\
 E e^{iuS}
   &=\exp\left(\sum_{r=2}^m (iu)^r\operatorname{cum}_r(S)/r!\right)
                                 +O_{m,A,B,\epsilon}(n^{-(m-1)/6+\epsilon}).
 \end{split}                                                          \tag{5}
\]
Here is the verification of the G362 recursion. Use distance \(d(o,o')=\sqrt n|o-o'|\), a sufficiently small fixed \(\delta>0\) and \(b=Rn^\delta\). This b denotes a radius only. Take a maximal b-separated set and a Lipschitz partition of unity \(\chi_i\) supported on the disks of radius \(2b\), with scaled Lipschitz norms \(O(1/b)\). Normalize the tent functions \((1-d(o,o_i)/(2b))_+\) by their sum, bounded above and bounded away from zero by packing and covering. There are \(O(n^{1/3-2\delta})\) disks, with boundedly many meeting any fixed enlargement.

Split S by these weights. The count term uses weighted vertex counts. Its centered contribution after scaling is \(\widetilde O(b/\sqrt n)\) off negligible probability by T6, with the exact centering by rotation invariance. The Z term uses
\(3\int \chi_i f\,d\sigma\)
with spherical probability \(\sigma\), \(f=n(1-r_K^3)/3\) and \(r_K\) the radial value. For this integral recover the radial value by the local P368 prescription on Y with a fixed sufficiently large logarithmic radius, using a bounded value in \([0,1]\) if the local computation fails. By T5 the local support tests hold except with negligible probability, and this equals the actual radial value there. Thus the sum of these terms agrees with Z off negligible failure and is bounded by n. On the good event \(f=\widetilde O(R)\) by T5. After centering and division by \(\sqrt R\) the contribution is \(\widetilde O(b^2\sqrt R/n)\) at every fixed moment norm. Consequently we may use the sum \(S'=\sum_i S_i\) of these centered local contributions in place of S with negligible error at every fixed moment and for (5). Each \(S_i\) is observed within radius \(3b\) and has all fixed p-norms bounded by \(\widetilde O_p(L)\) with \(L=n^{-1/6+2\delta}\).

For a test J localized in a disk of radius \(C b\), C fixed at least 3, with fixed p-norms \(\widetilde O_p(L^j)\) at all orders, \(j\ge0\), let \(S_0\) sum those \(S_i\) with observation disks meeting the concentric radius \(2C b\) disk. Then
\[
 E[(J-EJ)e^{iu(S'-S_0)}]
\]
and its fixed derivatives at zero are negligible by T8 (1) at time zero with gap radii \(C b,2C b\), since all variables have polynomial moment bounds. Complex tests use real and imaginary parts. All fixed enlargements satisfy \(C b\le\sqrt n/100\) eventually. The sum \(S_0\) has all fixed p-norms \(\widetilde O_p(L)\). The recursion through fixed order q is therefore
\[
 E[J e^{iuS'}]=(EJ)E e^{iuS'}
  +\sum_{k=1}^q \frac{(-1)^{k+1}(iu)^k}{k!}
          E[(J-EJ)S_0^k e^{iuS'}]+\widetilde O(L^{j+q+1}).
\]
Expand \(1-e^{-iu S_0}\) on the real axis. The remainder has negligible derivatives at zero through q. Iterate with local tests \((J-EJ)S_0^k\) of size parameter \(j+k\) to order \(q-k\), allowing a larger fixed radius each time. This gives \(E e^{iuS'}\) times a polynomial of degree q whose coefficients at degree h are \(\widetilde O(L^{j+h})\), with the same error and derivative property. The coefficients up to negligible errors are the formal coefficients of \(E[J e^{iuS'}]/E e^{iuS'}\) at zero since the denominator has constant one and polynomially bounded fixed derivatives. In powers of \(iu\) they are \(\operatorname{cum}(J,S',\ldots,S')/h!\) with h copies, using EJ at h zero. This uses the formal derivative in a new parameter of the joint log moment generating series.

Sum at \(J=S_i,\ j=1,\ q=m-1\). This bounds the rth cumulant by \(\widetilde O(n^{1/3-2\delta}L^r)\) and gives the characteristic-function equation \(\phi'=P'\phi+\widetilde O(n^{1/3-2\delta}L^{m+1})\) where P is the exponent in (5) for \(S'\). For s between zero and u, \(\Re(P(u)-P(s))\le o(1)\) by the nonpositive quadratic difference and small higher terms. Integrate with factor \(e^{P(u)-P(s)}\). Taking \(\delta\) sufficiently small depending on m and the exponent loss, and absorbing logarithms, proves (5).

With \(m=l+2\), (5) gives the transform (2) to absolute error \(O_{l,B,A,\epsilon}(n^{-(l+1)/6+\epsilon})\) on each fixed logarithmic square. Indeed set the argument along the corresponding unit vector. Expand the exponent above degree two through l factors, using the rth term bound \(O(n^{-(r-2)/6+\epsilon'})\) there for arbitrarily small \(\epsilon'>0\), and keep total degree \(\sum(r-2)m_r\le l\). The coefficients of (2) are uniformly bounded, so its inverse and all its fixed derivatives are bounded by a fixed polynomial times a decaying Gaussian, uniformly by (4).

Take \(h=n^{-D}\) with D any fixed positive number and G a standard normal independent of the list. Write \(p_{j,h}^Z(z')\,dz'=\Pr(M=j,Z+hG\in dz')\). In joint Fourier inversion at variables \(s=\sqrt n\theta,\ t=\sqrt R\,t_{\rm raw}\), \(|s|\le\pi\sqrt n\), use T13 (1). For \(|t|>(\log n)^B\) with B sufficiently large the first bound is negligible. For \(|t|\le(\log n)^B,\ |s|>(\log n)^B\) the second bound applies since \(|s|/\sqrt n\ge C |t|/(n\sqrt R)\) eventually. The discarded integrals cost negligibly because the smoothing multiplier \(e^{-h^2 t^2/(2R)}\) is integrable with polynomially bounded integral and the s range is polynomial. Inside the square the multiplier may be dropped at cost \(O(n^{-2D}(\log n)^{4B})\), absorbed for sufficiently large D. Applying (5) with smaller exponent loss and extending (2) over the plane proves, uniformly in \(j,z'\),
\[
 \sqrt{nR}\,p_{j,h}^Z(z')
    = E_l\left(\frac{j-x}{\sqrt n},\frac{z'-y}{\sqrt R}\right)
                       +O_{l,A,D,\epsilon}(n^{-(l+1)/6+\epsilon}).       \tag{6}
\]
With t zero and no smoothing the same inversion proves the second line of (3).

## 4. Pointwise removal of smoothing

At any fixed \(j\ge4\), before weighting, \(U=S_0 U^\circ\) with \(S_0\) of density \(j s^{j-1}\) on the unit interval, independent of \(U^\circ>0\), by the common maximum argument of T1 §2. Here \(S_0\) is a new scalar. Thus \(W=W^\circ+E\) with \(W^\circ=-n\log U^\circ\) and an independent exponential E of rate \(j/n\). Multiplying the convolution by the weight \(e^{-a z(q)}\) and the grand mass and normalization constants shows that
\[
                      e^{(j/n)q+a z(q)}p_j(q)
                          \quad\text{is nondecreasing in }q .
\]
Take the right-continuous version using \(W^\circ\le q\) in the convolution and extend the density by zero to negative q. This monotonicity includes zero. The exponent on \([0,\infty)\) has derivative at most \(2+A\) when \(j\le 2n\).

Put \(d=n^{-D_0}\) for a sufficiently large fixed \(D_0>l+2\). The backward average of the density on a length d interval ending at q times \(e^{-(2+A)d}\) is at most \(p_j(q)\), and \(p_j(q)\) is at most the forward average times \(e^{(2+A)d}\). For the forward interval use (6) on \([z(q),z(q+d)]\), enlarged at both ends by \(h^{1/2}\). For \(q\ge d\) use the analogous backward interval contracted at both ends, possibly empty. These provide upper and lower bounds on the respective masses with negligible additive error by the Gaussian tail. At \(q<d\), use only zero for the lower bound. Choose D larger than \(2(D_0+l+3)\). The change in either interval length from \(d e^{-q/n}\) is \(O(d^2/n+h^{1/2})\) for the intervals used, including the empty contraction. Dividing by d in (6), the extra error after scaling is \(O(d+h^{1/2}/d)\) by the uniform derivative and value bounds for (2). For \(q<d\) the target expression is negligible by \(y\asymp R\) and Gaussian decay, so the zero lower bound suffices. This proves the first line of (3), uniformly even for q so large that the image interval in Z is exceptionally short.

Finally take \(l=0\). By (4) the inverse is the product Gaussian with variances \(1/2,\sigma_a^2\) up to uniform error \(O_{A,\epsilon}(n^{-1/6+\epsilon})\), by differentiating in the covariance along uniformly positive matrices. Replacing the two means by \(n,Rg'(a)\) costs the same. For \(q\le C R\) with large fixed C, \(q-z(q)=O(R^2/n)\) and \(1-e^{-q/n}=O(R/n)\). For \(q>C R\) both q and \(z(q)\) exceed \(Rg'(a)\) by at least a constant times R for C sufficiently large. Gaussian decay applies to both. This gives (1) and the count assertion.

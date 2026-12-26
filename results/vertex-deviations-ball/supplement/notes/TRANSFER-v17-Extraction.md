# TRANSFER T17 · Signed volume pressure and the first cost of imposing the count

26 December 2026. Take the solid unit ball in dimension three with volume probability \(\mu\), \(v=4\pi/3\), labelled \(D=12\pi c_3\) and \(w=e/(vD)\). As in T16 sum over successful vertex lists at intensity \(w n^2\,dy\) against ordinary volume with count factorials. Use real n large, and integers n for local probabilities. Set
\[
  U=\mu(K),\quad M=\#Y,\quad Z=n(1-U),\quad W=-n\log U,\quad
      z=wvn^2,\quad R=n^{1/3},
\]
where Y is the vertex list, K its hull and W is infinite if \(U=0\). Put weight \(e^{-aZ}\) in the sum and let \(F(n,b),\ b=an\), be its logarithm. Probabilities without subscripts use the resulting normalized grand law. For arbitrary fixed \(L,A>0\) take
\[
                        -1+(\log n)^{-L}\le a\le A .
\]
Use \(h_*>0\) of T10 and define
\[
 \kappa=9h_*/2,\quad g(a)=\kappa((1+a)^{2/3}-1),\quad
 \sigma_a^2=h_*(1+a)^{-4/3},\quad
 B(a)=\frac{\kappa}{6}\,(a-1)(1+a)^{-1/3}.
\]
A tilde permits fixed logarithmic powers. For a bound \(O_\epsilon\) take any fixed \(\epsilon>0\), uniformly on this a range. Constants may depend on fixed orders and parameters.

## 1. Statements

Put \(n_0=n/(1+a)\). Then
\[
 \boxed{
 \begin{split}
 F(n,na)&=(1+a)F(n_0,0)+O_\epsilon(|a|n^\epsilon),\\
 \partial_a^j\left(F(n,na)-2n+\kappa R(1+a)^{2/3}\right)
            &=O_\epsilon(n^\epsilon) \qquad(j\ge0),\\
 EM&=n+R B(a)+O_\epsilon(n^\epsilon).
 \end{split}}                                                         \tag{1}
\]
All orders in this note are fixed. In addition
\[
 \boxed{\quad
     \operatorname{cum}_r M=2^{1-r} n+O_\epsilon(n^{(r-1)/3+\epsilon})
                                      \quad(r\ge2).
       \quad}                                                         \tag{2}
\]
The bound at higher r is an absolute error and may exceed the displayed main term. T14 (1) and (3), including the exact version there and the specified absolute errors after scaling, hold throughout this enlarged interval at integer n. In particular with \(Q_n\) denoting the prescribed n-point uniform law conditioned on success, we have
\[
 \boxed{
 \begin{split}
 \log(\sqrt{\pi n}\,\Pr(M=n))&=-n^{-1/3}B(a)^2
                                         +O_\epsilon(n^{-2/3+\epsilon}),\\
 \log E_{Q_n} e^{-a Z}
   &=F(n,na)-F(n,0)-n^{-1/3}\big(B(a)^2-B(0)^2\big)
                                         +O_\epsilon(n^{-2/3+\epsilon}).
 \end{split}}                                                         \tag{3}
\]
The errors in (3) retain their bounds after any fixed number of derivatives in a. These formulas distinguish the cost of imposing the count from the evaluation of the grand pressure. They do not give additive \(o(1)\) evaluation of F in fixed constants for a fixed nonzero charge ratio.

Use CELL P688 (2) in the unweighted form T10 (7), T1 §2, T2 §§3–4 including its unweighted (6), T5 §2, T6 §§2–4, T7 (1)–(9), T8 (1)–(7), T9 (1)–(8), T10 §§2–4, T13 §§2–4, T14 §§2–4 and T16 (1)–(6). For T7–T9 and T13–T14 we use the calculations under their pinned geometric inputs and verify the extensions below. Only integrated conditional estimates are needed.

## 2. Pressure for either sign

For the additional negative range use T16. In particular \(\beta=b/z\) satisfies \(|\beta|\le C/n\) and the lift with the usual independent hidden filling in K has density
\[
               \exp((1-\beta)\Lambda(B_{\rm ball}\setminus K)-F)
\]
against the marked Poisson reference \(\Lambda=w n^2\,dy\) with independent uniform priorities. We use \(B_{\rm ball}\) here to distinguish the body from \(B(a)\). The coefficient \(c=w(1-\beta)\) lies between \(w/2\) and \(2w\). The following are the sign and uniformity checks in using T7–T9.

* In T7 §2 the insertion ratios are at most one, bounded below by \(e^{-z-|b|}\). The bound on the log density by z still follows from the empty term \(F\ge-b\). Thus the entropy and priority argument, allowing \(z+|b|\) for an occupied log increment in §3, is unchanged. The translation remainder uses \(|c-w|=O(1/n)\), times area \(O(R^2)\) and record size \(\widetilde O(R)\). The T16 tensor and fourth-site estimates give the same deterministic-test errors. In §4 the predictor uses only unchanged hidden intensity and the shell and slope bounds. Use \(|\beta| n R^2\) for the extra variation cost in (6). In the reciprocal-radius estimate the expected signed density has magnitude at most \((1+|\beta|)\Pr(y\notin K)\) by the same insertion inequality. The weaker tilde in \(F-2n=\widetilde O(R)\) suffices since the mean height is \(\widetilde O(R)\). In §5 the signed boost score and the \(-3(b/n)H\) term are algebraic derivatives with no sign restriction. The angular corrections use the tilde estimates of T16 including \(2w\tau=\rho x/n+\widetilde O(n^{-2/3})\). Thus with x the actual mean, H equal to \(E Z/3\) and P the centered pressure pairing of T7,
\[
             F-2x=-(1+2a)E Z+2P(n,b)+\widetilde O(1).                  \tag{4}
\]
* T8 applies with the entire marked past without vertex status, and with vertex labels in endpoint tests meaning membership in Y only. Its shallow-site error in §2 costs \(O(|\beta| q^3)=O(1)\) since \(q\le R\). Centering at x there costs at most a logarithmic factor in the divergence estimate if x is replaced by n, by T16 and \(q\le R\). In §3 adjoining the half ball decreases the lifted weight for either sign since \(c>0\). The conditional insertion and one-clock bounds use decrease and a uniform upper bound for c for the visible-volume cost. The two-input inequality (6) there keeps c as common factor, bounded above and below, with the physical clock coefficient still w. All local levels used in (7) there have the T16 bounds. Thus the same exchange, iteration over collars and finite-order cumulant integration give T8 (1)–(2) uniformly. In particular \(\partial_a^q F(n,na)=O_\epsilon(n^{1/3+\epsilon})\) for every fixed \(q\ge1\).
* In T9 §§2–3 the insertion ratios for any union of sites still decrease under enlarging that union. Joint localization, completion comparisons and the pressure-jump bound use only these estimates, the preceding integrated T8 bound, and the same polynomial moments. In §4 the total integrated boundary mass is \(3(x+\beta E\Lambda(K))=O(n)\) by T16 and \(|\beta|\le C/n\). It is nonnegative by its surface representation. The translated motion, clipped predictor, local red count and tangential component estimates thus give (6) of T9 without changing an exponent. The jump pairing in §5 proves \(P=O_\epsilon(n^\epsilon)\). We do not use the monotonicity bound for \(E Z\) at the end of T9 for negative charges. T16 already gives \(E Z=\widetilde O(R)\).

For nonnegative a the same bounds hold by the original results. Integrate (4) as in T7 with \(nF_n=2x,\ nF_b=-E Z\) on \(b(t)=t^2/n_0-t\). On the segment between \(n_0\) and n we have \(1+b(t)/t=t/n_0\) between 1 and \(1+a\), with parameters in the enlarged fixed ranges \(L+1,A+1\) for large n. Also \(n|\int_{n_0}^n dt/t^2|=|a|\). Absorb the logarithmic enlargement of t into the exponent loss using a smaller initial \(\epsilon\). This proves the first line of (1). For order zero in the second line use T10 (7) and \(n_0=n/(1+a)\). For higher orders use the forward interpolation of T10 after (8) on the enlarged range. The qth derivative of the explicit term costs \(O_q(R(\log n)^{C_q})\), sufficient with the T8 estimate for the actual derivative. Thus \(E Z=R g'(a)+O_\epsilon(n^\epsilon)\). Substituting into (4) gives the last line since
\[
     \tfrac12\left((1+2a)g'(a)-\kappa(1+a)^{2/3}\right)=B(a).
\]
In particular the order R shift of x vanishes at \(a=1\).

## 3. Local expansion on the enlarged interval

We give details about the precision needed for inversion. The T13 joint Fourier bounds apply. In §§2–3 there the derivative of the scalar weight contributes \(-a\dot Z\) with bounded coefficient, and a contact has the same volume as the shorter list. T16 and the radial convention of T6 supply all deterministic and integrated estimates at the required logarithmic precision. Local restriction in §4 and splitting the volume among disks are sign independent. For its last paragraph one must check the probability of active cores anew. When \(a<0\), discard \(Z>R(\log n)^C\) at negligible probability by T16 for large fixed C. On the retained set the density against the unweighted law is at most \(\exp(R(\log n)^C)\), since the normalizer increases. This transfers the unweighted \(e^{-n^{5/12}}\) failure in T2 (6) on mixing over \(M\in[n/2,2n]\), with the unweighted far counts exponentially small. The factorization must then be used on the original weighted law **without** the extra cutoff. The event of enough active cores depends on the revealed data. On it T2 §4 gives the same product probabilities since \(|\Delta_i|=O(1/n)\) at each active core. This proves both bounds of T13 (1), with integrated errors per deterministic frequency pair.

Now \(X=(M-x)/\sqrt n,\ H_0=(Z-EZ)/\sqrt R\) have bounded fixed moment norms up to logarithmic factors. For \(H_0\) use the second line of (1) and the moment partition formula, for X use T16 or T5–T6. More precisely the real count transform integrated as in T10 §2 at fixed b has
\(\log E\exp(s(M-n)/\sqrt n)=s^2/4+\widetilde O(n^{-1/6})\) for \(|s|\le2\). The parameter perturbation fits inside \(L+1,2A+1\). Hence the interpolation of T14 §2 gives its covariance estimates (4), the mean estimates here with tilde on \(x-n\). The mixed covariance uses the positive a increment \(s/\sqrt R\) and logarithmic moments in the higher derivatives. In particular the covariance matrix is bounded below uniformly by a fixed positive multiple of the identity, even when \(\sigma_a^2\) grows.

The local recursion T14 (5) uses T16, T8 at zero time and deterministic support recovery on Y. Every patch of radius \(R n^\delta\) contributes centered moments of the two scaled quantities bounded in fixed norms by \(\widetilde O(n^{-1/6+2\delta})\). Thus (5) of T14 holds with all its exponent losses unchanged, for real n too since no inversion or integrality is used for that recursion. In Fourier inversion at integer n the same logarithmic square and T13 bounds apply. The inverse polynomials times the Gaussian have uniformly bounded values and derivatives by the covariance lower bound and the higher-cumulant estimates. The Gaussian tails in physical coordinates now allow logarithmic dilation. In T14 §4 the nondecreasing function is still \(e^{(j/n)q+a z(q)}p_j(q)\), with \(z(q)=n(1-e^{-q/n})\) and \(p_j\) the right-continuous density of \((M=j,W\in dq)\) there. Only an **upper** bound \(2+A\) on the derivative of the exponent is needed for the two interval comparisons. Take the smoothing exponent D sufficiently large for the order l when dropping the multiplier in T14 (6). For \(q\) near zero, \(E Z\ge c R\) and the dilated Gaussian is negligible there. To replace \(z(q)\) by q for T14 (1) take the split \(q=R(\log n)^{C'}\) with \(C'\) sufficiently large depending on L. Below it the Taylor errors cost only the former bounds times logarithms. Above it both arguments exceed the center by at least R and Gaussian decay again suffices. This proves the claimed extension of T14.

## 4. Differentiating the count estimate

For real u near zero set \(t=n e^{u/2}\) and write
\[
   \phi(u)= E_{t,b}M-t-t^{1/3} B(b/t)
\]
with b fixed. On \(|u|\le n^{-1/3}\), (1) for enlarged ranges gives \(\phi=O_\epsilon(n^\epsilon)\). For any fixed \(q\ge1\) the qth derivative of \(E_{t,b}M\) is the cumulant of order \(q+1\) at that neighbor. The coarse bound from T14 (5) is \(O_\epsilon(n^{(q+2)/3+\epsilon})\), valid for real t by §3. The explicit terms have derivatives \(O_q(n+R(\log n)^{C_q})\). Interpolate at \(0,h,\ldots,(q-1)h\) with \(h=n^{-1/3-2/(3q)}\). At each order \(p<q\), Taylor's formula and exactness of the degree-\((q-1)\) polynomial bound the derivative of \(\phi\) at zero by
\[
  C_q\big(h^{-p}\|\phi\|_\infty+
                           h^{q-p}\|\phi^{(q)}\|_\infty\big)
          =O_{q,\epsilon}(n^{p/3+2p/(3q)+\epsilon}).
\]
Choose q large and decrease the initial exponent loss. For \(p\ge1\) the derivatives of the explicit \(t^{1/3} B(b/t)\) are absorbed by \(O_\epsilon(n^{p/3+\epsilon})\). This proves (2).

The remainder in the mean formula of (1) and the errors of (2) retain their bounds under any fixed number of derivatives in a. To see this, for an order r count cumulant the qth derivative in a is the mixed cumulant with q more arguments \(-Z\). For \(r+q\ge2\) this is \(O_{r,q,\epsilon}(n^{(r+1)/3+\epsilon})\). Indeed recover each mixed coefficient of the fixed-degree homogeneous polynomial in T14 (5) by interpolation on unit vectors, then undo the scaling with \(n^{r/2}R^{q/2}\). For the explicit term \(R B(a)\) all fixed derivatives are \(\widetilde O(R)\). Use forward interpolation for the errors with step \(n^{-2/(3q)}\) and the enlarged range. The loss at order p is \(2p/(3q)\), arbitrarily small. This proves the assertion.

## 5. Prescribing the count

Set \(\delta_n=(n-x)/\sqrt n=-n^{-1/6}B(a)+O_\epsilon(n^{-1/2+\epsilon})\). By (2), X has variance \(1/2+O_\epsilon(n^{-2/3+\epsilon})\), third cumulant \(O_\epsilon(n^{-1/2+\epsilon})\), and every fixed order \(r\ge4\) costs \(O_\epsilon(n^{-(r+2)/6+\epsilon})\). These estimates on errors hold with fixed a derivatives by §4.

In the count polynomial of T14 (2) at any fixed \(l\ge3\), all non-Gaussian terms at \(\delta_n\) are \(O_\epsilon(n^{-2/3+\epsilon})\), including their fixed a derivatives. Indeed the only potentially larger term is linear in the third cumulant. Its inverse polynomial times Gaussian is odd and hence vanishes at zero. Evaluation at \(\delta_n\) gains \(\widetilde O(n^{-1/6})\), also after differentiating since every positive fixed derivative of \(\delta_n\) has this bound. The Gaussian alone, multiplied by \(\sqrt\pi\), is
\[
                    1-n^{-1/3} B(a)^2+O_\epsilon(n^{-2/3+\epsilon})
\]
with all fixed derivatives of the error.

To justify differentiating the approximation to the actual count mass, prescribe the derivative order p and take \(l\) sufficiently large, fixed. The difference \(D_l=\sqrt n\Pr(M=n)-E_l^M(\delta_n)\) is \(O_\epsilon(n^{-(l+1)/6+\epsilon})\) on the enlarged interval by T14 (3) as extended. For every fixed q its qth derivative is \(O_q(n^{q+1/2})\) plus a bounded term for large n. In the probability use the quotient rule for the normalized tilt with \(0\le Z\le n\). In the approximant use §4 and smooth dependence of the one-dimensional inverse on the variance bounded away from zero. Interpolate at step \(n^{-2}\) to order \(q>2p+3\), taking \(l>12p+12\). This gives \(D_l^{(p)}=O(n^{-1})\) by the same Taylor bound. The scaled mass stays bounded below, so taking the logarithm proves the first line of (3) with derivatives. Comparing the n-site terms at a and at zero gives the second line exactly up to the displayed error, also with derivatives.

All differentiations are of finite exponential moments or of the specified smooth expressions. No differentiation of the remainder of CELL P688 or of an uncontrolled asymptotic equivalence is used.

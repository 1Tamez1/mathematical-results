# TRANSFER T56R · Growing orders of total positivity and Jensen zeros

26 December 2026. A uniform complex neighborhood and a characteristic function bound give two finite positivity conclusions in a range growing like the cube root of the variance. In one argument a short Gaussian arc controls every trigonometric polynomial of the relevant degree. In the other, interpolation at the extrema of Hermite functions avoids a loss from cancellation near their turning points.

## 1. Statements

Use iid uniform positions in the solid d-ball, \(d\ge2\) fixed, or Poisson input of mean N with this position law. In the iid model N denotes the integer input count. Let \(p_j=\Pr(V=j)\) for the number of vertices V. Write \(T=N^{(d-1)/(d+1)}\) and \(\mu=\lim EV/T\). There are fixed \(\delta,c>0\) such that for all large N, simultaneously for integers
\[
           1\le r\le c T^{1/3},\qquad |k/T-\mu|\le\delta ,
\]
the following hold.

* Every minor of order r of the Toeplitz array \((p_{i-j})\), in increasing rows and columns, is strictly positive if all its count indices \(i-j\) satisfy the displayed band restriction in place of k.
* The polynomial \(J_{k,r}(X)=\sum_{j=0}^r\binom rj p_{k+j}X^j\) has degree r and r distinct negative real zeros. More precisely, with \(t,\sigma\) the real saddle and tilted standard deviation at k, set \(X=e^t(x/\sigma-1)\). Each pair of consecutive real critical points of \(e^{-x^2/4}\operatorname{He}_r(x)\) brackets one zero in this coordinate.

Use T54 (1)–(2) and the analytic bound there, T55 §2 for the real saddle, and the finite matrix argument from T31 §4. The argument below concerns a mean-scale band. It makes no global claim about the full generating function.

Here are abstract sufficient hypotheses for the two assertions. Assume V is integer-valued, with support contained in the integers and no nonintegral shift. For every integer k in an interval, the input law can be tilted by a real t to have mean k and standard deviation \(\sigma\to\infty\), uniformly in k. The centered standardized characteristic function
\[
          \chi(y)=E_t\exp(iy(V-k)/\sigma)
\]
satisfies with fixed positive constants
\[
 \begin{split}
   |\chi(y)|&\le C e^{-b y^2} \quad (y\text{ real},\ |y|\le\pi\sigma),\\
    \chi(y)&=\exp(-y^2/2+R(y)),\quad
       |R(y)|\le C |y|^3/\sigma\qquad (|y|\le b\sigma),
 \end{split}                                                           \tag{1}
\]
the second statement holding analytically in the disk. If \(\sigma_{\min}\) is a uniform lower bound for \(\sigma\) on the interval, the conclusions hold for \(r\le c'\sigma_{\min}^{2/3}\). For each Jensen polynomial the local bound \(r\le c'\sigma^{2/3}\) at its own k suffices. In the ball application (1) follows from \(\sigma^2\asymp T\), T54 (2) on one period and Taylor expansion of the centered K in a complex disk about t, using \(|K|\le CT\) on the larger disk. These uniform hypotheses are used throughout.

## 2. Positive consecutive determinants

For any r consider the r by r Toeplitz matrix at k. Removing positive factors from rows and columns, one may replace its entries by
\[
             P_t(V=k+i-j),\qquad 0\le i,j<r .
\]
Indeed the ratio to the original entries where positive is \(e^{t(k+i-j)}/E e^{tV}\), and zeros agree. The real part of its quadratic form on a complex vector is, up to \(1/(2\pi\sigma)\), an integral
\[
                \int_{-\pi\sigma}^{\pi\sigma}
                      \Re\chi(y)\,|P(e^{iy/\sigma})|^2\,dy             \tag{2}
\]
with P the corresponding polynomial of degree at most \(r-1\), by Fourier inversion. We show this is positive for every nonzero vector when \(r^{3/2}/\sigma\) is sufficiently small.

Set \(I=\int_{-\sqrt r}^{\sqrt r}|P(e^{iy/\sigma})|^2\,dy\). For all real y,
\[
            |P(e^{iy/\sigma})|
              \le \big(C_1(1+|y|/\sqrt r)\big)^r
                                    (I/\sqrt r)^{1/2}.                 \tag{3}
\]
To see this take r equal subintervals of \([-\sqrt r,\sqrt r]\), and in the central half of each choose a point at which the squared modulus is at most \(\sqrt r\, I\) by averaging. Their angular coordinates multiplied by \(\sigma\) are separated by at least the difference of the indices divided by \(\sqrt r\). Their circle points are separated by at least \(c|i-j|/(\sigma\sqrt r)\) as the angles are small. In Lagrange interpolation the numerator differences are at most \((|y|+\sqrt r)/\sigma\). The denominator at index i from zero through \(r-1\) thus uses \(i!(r-1-i)!\) along with \((c/(\sigma\sqrt r))^{r-1}\). Summing those bounds and using \(\sum_i 1/(i!(r-1-i)!)=2^{r-1}/(r-1)!\) proves (3), absorbing powers of r into \(C_1^r\), also for \(r=1\).

By the first bound of (1) and (3), the absolute contribution of \(|y|>B\sqrt r\) to (2) is at most \(e^{-3r}I\) for B a sufficiently large fixed constant. Indeed put \(y=\sqrt r\,v\) and absorb \(2r\log(C_1(1+|v|))\) into half of \(br v^2\) on this range. On the smaller arc \(|y|\le B\sqrt r\), the second bound of (1) gives \(\Re\chi(y)\ge e^{-y^2/2}/2\) by requiring \(C B^3 r^{3/2}/\sigma\) small. Thus the inner part alone contributes at least \(e^{-r/2}I/2\), as claimed. Every eigenvalue of the real tilted matrix has strictly positive real part by (2). Its determinant is positive by conjugate pairing.

This proves positivity for all consecutive minors through the indicated order, since every such pivot k in the interval has the same bounds. Apply T31 §4 on a finite spanned rectangle. For emphasis, the linear algebra step there works at every finite order without an asymptotic threshold. Normalize rows by the last selected column and take successive differences to pass from consecutive columns to arbitrary rows by induction on the order. The differences across selected row gaps are sums over disjoint consecutive intervals, so their minors are positive by multilinearity. Then repeat in columns after fixing arbitrary rows. The spanned rectangle has all entries in the permitted interval because its extreme indices occur at selected corners. This proves the first assertion.
## 3. Hermite values at suitable test points

Write \(H_r=\operatorname{He}_r\) for the probabilists' monic Hermite polynomials,
\[
      e^{xu-u^2/2}=\sum_{r\ge0} H_r(x)u^r/r!,\qquad
                   H_r(x)=E(x+iY)^r
\]
for a standard normal Y. The generating function gives \(H'_r=r H_{r-1}\), \(H_{r+1}=xH_r-rH_{r-1}\). The r zeros are simple and real by this recurrence and induction, evaluating the next polynomial at the alternating zeros and at the two ends of the line. Put \(\psi(x)=e^{-x^2/4}H_r(x)\). Its derivative is a Gaussian times a polynomial of degree \(r+1\), with at least one zero in every complementary interval to those r zeros, including both unbounded intervals by decay. Thus there are precisely \(r+1\) such critical points, simple, with alternating nonzero values of \(\psi\). The equation
\[
                   \psi''+Q(x)\psi=0,\qquad
                   Q(x)=r+1/2-x^2/4
\]
implies \(Q(x)>0\) at each critical point, since it is a strict maximum of positive \(\psi\) or strict minimum of negative \(\psi\) with nonzero second derivative. In particular \(|x|\le3\sqrt r\) at all of them.

For \(x\ge0\) and \(Q(x)>0\), the derivative of \(\psi^2+(\psi')^2/Q\) is \(-(\psi')^2 Q'/Q^2\ge0\). By parity this expression is minimized at zero. At a critical point it gives
\[
                   |H_r(x)|\ge c_0(r/e)^{r/2}.                         \tag{4}
\]
Indeed for even r its value at zero is \(H_r(0)^2\) with \(|H_r(0)|=r!/(2^{r/2}(r/2)!)\). For odd r it is \(r^2 H_{r-1}(0)^2/(r+1/2)\). The factorial bounds from Stirling's formula give (4) with an absolute constant, including \(r=1\).

At each such x we also have for \(0\le l\le\lfloor r/2\rfloor,\ 0\le q\le r\)
\[
 \left| E\big[(x+iY)^{r-l}(iY)^q\big]\right|
              \le |H_r(x)|\,(C_2/\sqrt r)^l(C_2\sqrt r)^q.            \tag{5}
\]
To see this use \(H_{r-1}=xH_r/(2r)\) at the critical point. The recurrence downward in degree, with divisors at least \(r/2\), gives
\(|H_{r-j}|\le(C/\sqrt r)^j |H_r|\) for \(0\le j\le r/2\). The upward recurrence gives \(|H_{r+j}|\le(C\sqrt r)^j|H_r|\) for \(0\le j\le r\). Both inductions use \(|x|\le3\sqrt r\) and a sufficiently large absolute C. Expand \((iY)^q=((x+iY)-x)^q\), apply the estimates in either direction and absorb binomial factors by enlarging C. This proves (5).

## 4. Controlling a growing degree under Fourier inversion

Put \(\lambda=r^{3/2}/\sigma\). We show that for \(\lambda\) sufficiently small the polynomial
\[
      \frac{\sigma^r}{B_k} J_{k,r}\big(e^t(x/\sigma-1)\big),\qquad
      B_k=\exp(K(t)-tk)/(\sqrt{2\pi}\sigma),\quad K(t)=\log E e^{t V},
\]
has the sign of \(H_r(x)\) at each of the \(r+1\) test points of §3. Its Fourier formula is
\[
  \frac1{\sqrt{2\pi}}\int_{-\pi\sigma}^{\pi\sigma}
         \chi(y)\,[\sigma(1-e^{-iy/\sigma})+x e^{-iy/\sigma}]^r\,dy .
                                                                         \tag{6}
\]
This follows term by term by tilting, multiplying by \(e^{tj}\) and inverting at \(k+j\). The formula also works for an arbitrary integer-valued law under (1).

In the rest of the proof x is a test point. Write the bracket as \(x+iy+\Delta(y)\). On the real line the bracket has modulus at most \(3\sqrt r+|y|\). Choose a sufficiently large constant B so that the absolute integral of (6) on \(|y|>B\sqrt r\) is at most \(|H_r(x)|/10\). Indeed the first part of (1) with \(y=\sqrt r\,v\) gives a bound \(C\sqrt r\, r^{r/2}\int_{|v|>B} e^{-brv^2}(3+|v|)^r\,dv\), and (4) applies.

Take a larger fixed A, whose size is specified below. For \(|y|\le A\sqrt r\) in the complex plane and \(\lambda\) sufficiently small depending on A, the analytic estimates are
\[
        |R(y)|\le C A^3\lambda,\qquad
        |\Delta(y)|\le C A^2 r/\sigma=C A^2\lambda/\sqrt r .
\]
They follow from (1) and the elementary Taylor estimate for the exponential, since this disk is inside \(|y|\le b\sigma\). In the central integral expand
\[
 e^{R(y)}(x+iy+\Delta(y))^r
       =(x+iy)^r+
        \sum_{l=0}^r\binom rl(x+iy)^{r-l} a_l(y)
\]
where \(a_0=e^{R(y)}-1\) and \(a_l=e^{R(y)}\Delta(y)^l\) for \(l\ge1\). On the larger disk
\[
   |a_0|\le C_A\lambda,\qquad
   |a_l|\le 2(C_A\lambda/\sqrt r)^l\quad(l\ge1).                       \tag{7}
\]
Write \(M_l\) for these upper bounds, and decrease the admissible \(\lambda\) until \(M_l\le2\).

We record precise truncations for this calculation. All errors are measured against \(|H_r(x)|\).

1. On \(|y|\le B\sqrt r\), the terms \(l>r/2\) contribute at most \(4[2(3+B)]^r r^{r/2}(C_A\lambda)^{r/2}\) in absolute Gaussian integral if \(C_A\lambda\le1\). By (4) this is at most \(1/10\) in relative units after decreasing the bound on \(\lambda\).
2. For \(l\le r/2\) expand \(a_l\) in powers of \(iy\) through degree r. The qth coefficient has modulus at most \(M_l/(A\sqrt r)^q\), and the remainder is at most \(2 M_l(B/A)^{r+1}\) on the central interval for \(A\ge2B\). The sum of the resulting integrated errors is bounded by \(4(B/A)^{r+1}[2(3+B)]^r r^{r/2}\), hence is at most \(1/10\) in relative units by choosing A large after B.
3. Extend the finite Gaussian terms, including the initial \((x+iy)^r\), to the full real line. The error in relative units is at most \(1/10\) by choosing B large enough at the outset. Indeed for \(A\ge1,\ M_l\le2\), using \(v=y/\sqrt r\), the absolute tail is bounded by
\[
      C\sqrt r\, (r+1) r^{r/2}
          \int_{|v|>B} e^{-r v^2/2}
                         [2(3+|v|)(1+|v|)]^r\,dv .
\]
This estimate is independent of the later choice of A and follows by summing absolute values and using \(r\ge1\).

The initial term now integrates to \(H_r(x)\) by the Gaussian identity. For each remaining term first perform its Gaussian integral. By (5) the sum of the moduli of these integrals divided by \(|H_r(x)|\) is at most
\[
      \sum_{q=0}^{r}(C_2/A)^q
         \sum_{0\le l\le r/2}\binom rl (C_2/\sqrt r)^l M_l
               \le 2\left(C_A\lambda+
                        2\big(e^{C_2 C_A\lambda}-1\big)\right)
\]
for \(A\ge2C_2\), using (7). This is at most \(1/10\) by the final choice of \(\lambda\). All discarded and perturbation terms together therefore have modulus less than \(|H_r(x)|\). The integral in (6) is real by conjugate symmetry, proving the asserted signs.

There is a zero between each consecutive pair of test points. These r disjoint intervals force degree r and simple real zeros. Each interval lies below \(x=\sigma\) by the bound in §3 and the assumed small \(\lambda\). In the X variable all zeros are strictly negative. This completes the proof.

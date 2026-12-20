# Note F26. Harmonic compression and entropy in the four-cube comparison

Keep the original four-cube, zero volume coefficient and the stationary reference of [F22](F22-FixedRoot.md) F2. Use strictly ordered reference points, omitting the largest label zero as in F24–25. The physical coordinate $`s`$ is that of [F22](F22-FixedRoot.md) §2. Use the paired algebraic test $`\mathcal G`$ of [F14](F14-PressureError.md) (4)–(5), with positive target weights of sum one, $`r_i=\bar w_i/w_i`$.

**F1.** If $`0<s\le 2^{-10}`$, all $`r_i\le1024`$, and $`0\le Y\le I`$, then $`\mathcal G>0`$ unless all ratios are one and $`Y=\Pi`$. No lower bound on $`d_0`$ and no ratio ordering of the target are needed for this part. The proof gives an explicit logarithmic estimate in (15) below.

**F2.** Thus under the two ratio bounds of [F14](F14-PressureError.md) (2) the entire end and panels 0 through 6 are removed from the remaining negativity test [F25](F25-EqualWeights.md) (2a), since F24 covers larger ratios. A global maximizer different from the stationary body requires a positive-measure set in (2a) with $`s>2^{-10}`$. The sign elsewhere and uniqueness remain open.

F14 already establishes a qualitative estimate near the vertex. Here a separate compression argument gives quantitative control for the true reference on the indicated region, including weights approaching zero. The interval input uses only the first stage of the F24 computation.

## 1. Negative rank-one updates

Use $`f(y)=y^\beta(1-y)^\alpha,\ \beta=.2,\alpha=.8`$, and $`G(t)=\min_{0<y<1}(ty-\log f(y))`$, $`p=G'`$ as in [F23](F23-CompactTest.md) §4. Write $`j(t)=tp(t)`$. For symmetric $`A`$, any unit column $`n`$, and real $`h`$,
$$
 \operatorname{tr}G(A-hnn^t)\ge\operatorname{tr}G(A)+G(m-h)-G(m),
       \qquad m=(\log f)'(n^t p(A)n).                                   \tag{1}
$$
Indeed the Bregman discrepancy of $`-\log\det Y`$ at $`P=p(A)`$ equals the sum of $`\chi(x)=x-1-\log x`$ over eigenvalues of $`P^{-1/2}Y P^{-1/2}`$. This is at least $`\chi(n^tYn/(n^tPn))`$ by convexity and nonnegativity. The same holds for $`I-Y,I-P`$. With weights $`\beta,\alpha`$, put $`q=n^t Y n`$, subtract $`h q`$ and minimize over $`0<Y<I`$. This proves (1).

If $`A>0,\ h\ge0`$, one may replace $`m`$ by $`m_H=(n^t A^{-1}n)^{-1}`$. In fact $`p(1/x)`$ increases and is concave on $`x>0`$. Its inverse is $`q(1-q)/(\beta-q)`$ on $`0<q<\beta`$, increasing and convex by division. Jensen gives $`n^tp(A)n\le p(m_H)`$, hence $`m\ge m_H`$, and $`G(m-h)-G(m)`$ is increasing. No sign condition on $`A-hnn^t`$ is used.

## 2. Vertex model

Take $`X=\operatorname{diag}(r_1,r_2,r_3)>0`$, any unit $`n,\ d=n^t X n,\ e=X^{1/2}n/\sqrt d`$. Use
$$
 a=7/15,\quad b=76/105,\quad p_t=1/7,\quad p_r=7/19,\quad
 c=1/75,\quad \delta=.08,\quad \sigma=2/21,\quad \ell=45/19,\quad\rho=152/875.
$$
Thus $`p(a)=p_t,p(-b)=p_r,\ c+a p_t=\delta`$. Here $`a`$ is a slope, distinct from the F14 shift. For the affine part of [F14](F14-PressureError.md) (14) write $`L+D:Y`$ with
$$
 D=a X-(a d+b d^\sigma)ee^t,\quad
 L=C_1+(D_1-c)d-E_1 d^\sigma+c\sum r_i,
$$
$$
 C_1=.76+9.5\rho\ell,\quad D_1=\delta+b p_r+\rho/1.2,\quad
 E_1=\rho(9.5\ell+1/1.2).
$$
These follow by collecting terms in [F14](F14-PressureError.md) (14), or [F24](F24-ExtremeRatios.md) (6) at the vertex. Put $`A_1=C_1+D_1,\ B_1=A_1-E_1`$. Then $`D_1=\sigma A_1,\ B_1=.84+b p_r`$.

For every $`\lambda>0`$ use the logarithmic comparison
$$
 Q=\lambda L-1-\log\lambda+\operatorname{tr}G(\lambda D)
          +2\log f(p_t)+\log f(p_r)-\delta\sum_i\log r_i .
$$
Apply (1) with $`A=\lambda a X,\ m_H=\lambda ad,\ h=\lambda(a d+b d^\sigma)`$. Write $`y_i=\lambda r_i,\ y=\lambda d,\ U=\lambda d^\sigma=\lambda^{1-\sigma}y^\sigma`$ and
$$
 T(x)=cx+G(a x)-\delta\log x,\qquad
 H(x)= B_1 x+G(-b x)-.84\log x .
$$
With $`\Delta F(x)=F(x)-F(1)`$, elementary collection, using equality at $`\lambda=1,\ X=I`$, gives
$$
 Q\ge\sum_i\Delta T(y_i)-\Delta T(y)+\Delta H(U)
                 +A_1((1-\sigma)\lambda+\sigma y-U).                     \tag{2}
$$

The function $`T(x)-c\chi(x)`$ decreases up to the point 1 and increases afterwards, since $`x(T-c\chi)'=j(ax)-j(a)`$ and $`j'>0`$. Thus, as $`y`$ lies between the smallest and largest $`y_i`$, the difference of the first two terms in (2) is at least $`c(\sum_i\chi(y_i)-\chi(y))`$. Put $`\mu=.84-b(1-p_r)> .38`$. Then $`x(H-\mu\chi)'=b(x(1-p(-bx))-(1-p_r))`$, nonpositive before 1 and nonnegative after, since $`b x(1-p(-b x))=1-\beta/p(-bx)`$ increases. As $`A_1>\mu`$, this proves
$$
 Q\ge c\sum_i\chi(\lambda r_i)
       +\mu(1-\sigma)\chi(\lambda)+(\sigma\mu-c)\chi(\lambda d).          \tag{3}
$$
All three coefficients in (3) are positive. The additional nonnegative multiple $`A_1-\mu`$ of the geometric mean discrepancy can be retained. This is a global quantitative bound in the logarithmic form, including negative updated eigenvalues.

We need a refinement. Use arbitrary $`R>0,\ z>0,\ y=n^t Rn,\ U=z^{1-\sigma}y^\sigma,\ A=(1-\sigma)z+\sigma y-U`$, with $`t=\|R^{1/2}-I\|_F,\ M=(1+t)^2`$. Denote by $`Q_0`$ the preceding $`Q`$ with $`\lambda=z,\ X=R/z`$, after orthogonal diagonalization, transporting $`n`$ too. Thus the $`y_i`$ are the eigenvalues of $`R`$. Set
$$
  k=\min\left(.035,\ c+\frac{j(aM)-j(a)}{M-1}\right),\qquad
  \eta=|\sqrt y-\sqrt z|,\quad \omega=|\sqrt z-1|,
$$
using the derivative at $`M=1`$. Then
$$
 Q_0\ge k(1+1/(1+t))t^2+\mu(1-\sigma)\chi(z)+(A_1-\mu)A,\qquad
             A\ge\sigma\eta^2,\quad \chi(z)\ge\omega^2.                  \tag{4}
$$
Indeed on $`(0,M]`$ one can use $`k`$ in place of $`c`$ in the monotonicity argument for $`T-c\chi`$ by concavity of $`j`$. Also $`\sigma\mu> .035`$. For $`x>0`$,
$`\chi(x^2)=(x-1)^2+2\chi(x)\ge(1+1/\max(1,x))(x-1)^2`$
by integration of $`\chi'`$. The bound on $`A`$ is weighted arithmetic-geometric means applied to $`(1-2\sigma)z+2\sigma\sqrt{zy}`$.

## 3. Exact change to matrix coordinates

Return to the actual reference. Use the unscaled $`L,D,N,S,\Pi,F_i,v_i`$ of [F25](F25-EqualWeights.md) §2, so the matrix coefficient is the original congruence $`D=B_*^t(S+E)B_*,\ N=B_*B_*^t`$ and
$$
  \mathcal G=L+D:Y-(\textstyle\prod_{i=0}^3 r_i)^\delta
                            \mathfrak f(Y)/\mathfrak f(\Pi).
$$
Here and below the scaling in [F23](F23-CompactTest.md) §2 has been divided out. Use $`d_i=(1-\bar w_i)/(1-w_i)`$, $`\ell_i=\operatorname{tr}((\Pi+.2I)F_i)/(.24 w_i)`$, $`B_i=b_i^*+2.4(\bar w_i-1/4)`$ as in [F24](F24-ExtremeRatios.md) §4. Write $`P=1-w_0,\ n=(\sqrt{w_i/P})_{i>0}`$, $`h=\sum_i\sqrt{w_i}r_i v_i`$, and $`\kappa=1-3\delta=.76`$. For all $`\lambda>0`$ put
$$
 \mathcal Q=\lambda L-1-\log\lambda+\operatorname{tr}G(\lambda D)
       +\log\mathfrak f(\Pi)-\delta\sum_i\log r_i .
$$
This is the minimum over $`0<Y<I`$ of
$`\lambda(L+D:Y)-1-\log\lambda-\log((\prod r_i)^\delta
\mathfrak f(Y)/\mathfrak f(\Pi))`$, by [F23](F23-CompactTest.md) §4.

For this $`\lambda`$, take
$$
 R=\lambda N,\qquad z=\lambda r_0,\quad d=d_0,\quad
 H=\lambda hh^t,\quad y=n^t Rn=z d,\quad e=R^{1/2}n/\sqrt y .
$$
Use $`U,A,t,M,\eta,\omega`$ of (4). The following identities explain this choice.
$$
 \begin{split}
 \det R&=\lambda^3\prod_{i=0}^3 r_i,\qquad
 \operatorname{tr} R=\lambda(\textstyle\sum_i r_i-1)-\operatorname{tr}H,\qquad
 |h|^2=\sum_i w_i(r_i-1)^2,\\
 N v_i&=r_i(v_i-\sqrt{w_i}h),\quad v_i^tNv_i=r_i(1-w_i)d_i,\qquad
 h=\sqrt{P/w_0}\,(R/z-I)n .                                              \tag{5}
 \end{split}
$$
Indeed $`N`$ from [F25](F25-EqualWeights.md) (2) equals
$`J^{-1/2}(\operatorname{diag}(r_i)_{i>0}-P(n_i r_i)_{i>0}(n_i r_i)_{i>0}^t)J^{-1/2}`$
with $`J=I-Pnn^t`$, by [F23](F23-CompactTest.md) §3. Hence $`N>0`$ and the determinant uses $`1-Pd=\bar w_0`$. The other identities follow from $`v_i^t v_j=\mathbf1_{i=j}-\sqrt{w_i w_j}`$, $`v_0=-\sqrt P n`$. In particular $`\lambda D`$ is orthogonally congruent to $`R^{1/2}(S+E)R^{1/2}`$.

Write $`S_0=aI-(a+b)nn^t,\ B=c_0w_0`$, retaining $`c_i`$ of F24. Define, with $`\Pi=p(S)`$ throughout this function,
$$
 \begin{split}
 Z&=R^{1/2}S R^{1/2}+bB(y-U)ee^t,\\
 \mathcal F(S,B)&=\log\mathfrak f(\Pi)-j(S):R+\operatorname{tr}G(Z)\\
   &\hspace{12mm}+B\{10.5\rho\ell A-b(y-U)n^t\Pi n\}.
 \end{split}
$$
For $`i>0`$ put $`\Theta_i=(c_i/.24)K'(d_i)R^{1/2}F_iR^{1/2},\ \Theta=\sum_{i>0}\Theta_i`$. Then
$$
\begin{split}
 \mathcal Q={}&Q_0 +\mathcal F(S,B)-\mathcal F(S_0,1)
  +\kappa(\chi(\lambda)-\chi(z))+(\delta I-j(S)-.776S):H+\mathcal E_0+\mathcal E_+,\\
 \mathcal E_0={}&\lambda c_0\{K(d)(B_0-\bar w_0\ell)
                        +w_0(r_0-1)dK'(d)\ell_0\},\\
 \mathcal E_+={}&\operatorname{tr}(G(Z+\Theta)-G(Z))\\
  &+\lambda\sum_{i>0}c_i\{K(d_i)B_i+d_i K'(d_i)(\bar w_i/1.2-w_i\ell_i)\}.   \tag{6}
\end{split}
$$
For verification, expand [F24](F24-ExtremeRatios.md) (6). The terms before the corrections give $`\kappa\chi(\lambda)+\delta(\operatorname{tr}R-3-\log\det R)-j(S):R+(\delta I-j(S)-.776S):H`$ together with the two spectral terms $`\operatorname{tr}G(Z+\Theta)+\log\mathfrak f(\Pi)`$. Label zero uses $`F_0=w_0nn^t,\ z K(d)=10.5\rho A,\ z d K'(d)=\rho(y-U)`$. Substituting $`S_0,1`$ and $`z`$ in place of $`S,B`$ and $`\lambda`$ in these main terms gives exactly $`Q_0`$, since $`p(S_0)`$ has radial eigenvalue $`p_r`$ and transverse eigenvalue $`p_t`$. Thus (6) has no assumption relating eigenvectors of $`R,S`$.

The physical bounds used below are
$$
 \begin{split}
 & P\le4\cdot10^{-7},\quad 1-\xi_0\le.0008,\quad
       |c_0-1|\le.0061,\quad |B-1|\le.0061,\quad c_i\le1.5\cdot10^{-7}\ (i>0),\\
 &\|S-S_0\|_F\le.0111 .                                                   \tag{7}
 \end{split}
$$
They are checked in §7. Here $`\xi`$ denotes the normalized exponentials in F24.

## 4. Spectral change, with the linear terms canceled

In this section allow $`S,B`$ along the segment from $`S_0,1`$ to their final values. We use Frobenius norms unless specified. All eigenvalues of $`S`$ lie in $`[-.735,.478]`$, hence those of $`\Pi`$ lie in $`[.139,.372]`$ by $`-.29\le p'\le0`$ ([F24](F24-ExtremeRatios.md) §3). Also
$$
 j(x)=\tfrac12(1+x-\sqrt{(x+.6)^2+.64}),\quad
             .096\le j'(x)\le .585\quad(-.735\le x\le.478).
$$
We use the following elementary spectral calculus. In the eigenbasis of $`S`$, the derivative of a smooth scalar function applied to $`S`$ multiplies the entries by its first divided differences. For $`p`$,
$$
 \|p(S+J)-p(S)-Dp(S)[J]\|_F\le .112\|J\|_F^2.                             \tag{8}
$$
Indeed $`|p''|/2\le .112`$ by §7. With left eigenbasis at $`S+J`$ and right at $`S`$, the remainder has entries
$`\sum_k p[x_i,y_k,y_j] J^{\rm mixed}_{ik}J^{\rm right}_{kj}`$
with the corresponding eigenvalues $`x_i,y_k,y_j`$. This follows by the first difference identity in the two bases, then differencing the first divided differences in their first argument. Equivalently verify the identity for polynomials by telescoping, then use a polynomial matching the function and derivatives through order two at the finite spectra. The second divided differences are bounded by .112 by Rolle's theorem, and the product of the entrywise absolute matrices has norm at most $`\|J\|_F^2`$. This argument with any local second derivative bound also yields the first derivative formula. In particular these derivatives are self-adjoint in the trace metric.

Differentiation gives
$$
 \begin{split}
 \mathcal F_B &=4.32 A + b(y-U)\{e^t p(Z)e-n^t\Pi n\},\\
 \nabla_S\mathcal F
  &= R^{1/2}p(Z)R^{1/2}-\Pi-Dj(S)[R-I]-bB(y-U)Dp(S)[nn^t].                \tag{9}
 \end{split}
$$
For the latter use $`Dj(S)[I]=\Pi+Dp(S)[S]`$. Put $`v=|y-U|\le(2+2t+\eta)\eta`$, since $`U`$ is between $`y,z`$ and $`\sqrt y\le1+t`$. The coarse bounds are
$$
 \begin{split}
 |\mathcal F_B|&\le4.32A+.63 v,\\
 \|\nabla_S\mathcal F\|_F&\le .91(t^2+2t+1.74)+.33+.212v .                \tag{10}
 \end{split}
$$
Indeed $`p(Z)`$ is between zero and $`I`$ and $`bB\le.729`$. Subtract $`.34R`$ from both $`R^{1/2}p(Z)R^{1/2}`$ and $`Dj(S)[R]`$. The differences have norms at most $`.66\|R\|_F,.245\|R\|_F`$, respectively. For the first use $`2r_i r_j\le r_i^2+r_j^2`$ in the eigenbasis of $`R`$, here using $`r_i`$ only for its eigenvalues. For the second use divided differences. Also $`\|Dj(S)[I]-\Pi\|_F\le .29\|S\|_F<.33`$, and $`\|R\|_F\le t^2+2t+\sqrt3`$.

For $`t\le1.1,\ \eta\le1`$ we use instead
$$
 \begin{split}
 |\mathcal F_B|&\le4.32 A+2.85t\eta+4.34\eta^2,\\
 \|\nabla_S\mathcal F\|_F&\le3.08 t^2+4.75 t\eta+1.92\eta^2 .              \tag{11}
 \end{split}
$$
Write $`C=R^{1/2}-I,\ L_*=\|Z-S\|_F`$. Then
$$
 L_*\le .736(2+t)t+.729 v\le 2.282t+3.791\eta,\qquad
                   \|p(Z)-\Pi\|_F\le .29 L_* .
$$
If $`\theta`$ is the angle between $`e,n`$, then $`\sqrt y\sin\theta\le t`$, and $`v\sin\theta\le(2t+\eta)\eta`$. The expectation difference of $`\Pi`$ on the two lines is at most $`.234\sin\theta`$ by the spectral range and the eigenvalues $`\pm\sin\theta`$ of the difference of projections on their plane. This proves the first line of (11) using $`v\le5.2\eta`$.

For the second, put $`\mathcal J(H)=(SH+HS)/2`$ and use
$`Dj(S)[H]=(\Pi H+H\Pi)/2+Dp(S)[\mathcal J(H)]`$,
from the divided differences. In (9) expand the two outer factors $`I+C`$, and use (8) on the term $`p(Z)`$. The quadratic outer contribution $`Cp(Z)C-(\Pi C^2+C^2\Pi)/2`$ has norm at most $`.87 t^2`$ by centering both matrices at $`I/2`$. The terms $`C(p(Z)-\Pi)+(p(Z)-\Pi)C`$ cost at most $`.58 t L_*`$. The remaining derivative $`Dp(S)`$ has argument
$$
 C S C-\mathcal J(C^2) + bB(y-U)(ee^t-nn^t).
$$
The first difference has norm at most $`t^2`$. Indeed in the eigenbasis of $`C`$ the off-diagonal entries of $`S`$ are multiplied by $`-(C_{ii}-C_{jj})^2/2`$, and the centered norm $`\|S-(\operatorname{tr}S)I/3\|_F\le \sqrt{2/3}(a+b)+.0111<1`$. Since the projection difference has norm $`\sqrt2\sin\theta`$, we have the total bound
$$
 .87t^2+.58t L_*+.112 L_*^2+
                 .29\{t^2+.729\sqrt2(2t+\eta)\eta\}.
$$
Substitution proves (11).

## 5. Remaining errors

We claim the sum after $`\mathcal F(S,B)-\mathcal F(S_0,1)`$ on the first line of (6) is bounded below by
$$
             -.0004 t^2-.003\omega^2-.0003\eta^2-.006 A .                  \tag{12}
$$
For $`r_i\le1024`$, $`d=\sum_{i>0}n_i^2 r_i\le1024`$, so $`\bar w_0=1-Pd>.99959,\ r_0>.99959`$. As $`N\preceq1024 I`$, (5) gives
$$
 \operatorname{tr}H
  =\frac{P}{\bar w_0 z}\|(R-zI)n\|^2
  \le \frac{P}{\bar w_0}(1+\sqrt{1024/r_0})^2(t+\omega)^2
  \le .00044(t+\omega)^2 .
$$
Here factor $`R-zI`$ into the product of the sum and difference of the two square roots. The coefficient on $`H`$ in (6) is bounded below by $`-.37 I`$, by the upper eigenvalue bound on $`S`$ and $`j(.478)<.07`$. The scale change uses
$$
 \chi(\lambda)-\chi(z)\ge (z-1)(1/r_0-1)
                         =(z-1)P(d-1)/\bar w_0 .
$$
For $`z<1/4`$ this costs at most $`.000411\le.00165\omega^2`$. For $`z\ge1/4`$ it costs at most $`.00004\eta\omega`$ using $`|d-1|\le33\eta/\sqrt z`$.

The coefficient
$$
 B_0-\bar w_0\ell
   = \frac{2.32+3/19}{.7}(\xi_0-1)+(2.4-\ell)(\bar w_0-1)
$$
has absolute value below .003 by (7). Since $`\lambda K(d)=10.5\rho A/r_0,\ \ell_0\le 2.92`$ and $`|d-1||y-U|\le33^2\eta^2`$, we have
$$
                  |\mathcal E_0|\le .006A+.00023\eta^2 .
$$
Indeed $`w_0(r_0-1)=-P(d-1)`$ and $`\lambda d K'(d)=\rho(y-U)/r_0`$.

For completeness we check $`|\mathcal E_+|\le 10^{-7}(t^2+\omega^2+\eta^2)`$, keeping its second order vanishing. For each $`i>0`$ put $`x_i=d_i-1,\ m_i=v_i/\sqrt{1-w_i},\ n_i'=R^{1/2}m_i/|R^{1/2}m_i|`$. Thus
$$
 |x_i|=\frac{w_i|r_i-1|}{1-w_i}< .000411,\qquad
 \sqrt\lambda|x_i|\le \sqrt{P\operatorname{tr}H}/(1-P)
                           \le .000014(t+\omega).
$$
In this range $`|K(d_i)|\le .09 x_i^2,\ |K'(d_i)|\le .16 |x_i|`$ by $`K''=\rho(1-\sigma)d^{\sigma-2}`$, and $`|B_i|\le6`$. The trace difference in (6) is the integral of $`\Theta:p(Z+v\Theta)`$ over $`0\le v\le1`$. With
$`q_i=(n_i')^t p(Z+v\Theta)n_i',\ q_i'=m_i^t\Pi m_i`$,
the sum of this integrand for $`\Theta_i`$ and the corresponding term with $`d_i K'(d_i)`$, including its coefficient, equals
$$
 \frac{\lambda c_i w_i}{.24}\,d_i K'(d_i)
                    \{(r_i-1)(.2+q_i)+q_i-q_i'\}.                       \tag{13}
$$
This follows from $`v_i^tRv_i=\lambda r_i(1-w_i)d_i`$.

Uniformly $`|q_i-q_i'|\le \min(1,5(t+\eta))`$. The second bound only needs proof for $`t+\eta<.2`$. There $`\omega\le t+\eta,\ \sqrt\lambda>.79`$, and $`\|\Theta\|_F<10^{-8}(t+\eta)`$ using $`\|\Theta_i\|_F\le(c_i/.24)|K'(d_i)|w_i(1+t)^2`$. Also
$`\|Z-S\|_F\le 2(t+\eta)`$
by the bound on $`L_*`$ above with $`t,\eta<.2`$. Use $`\|p(Z+v\Theta)-\Pi\|_F\le.29\|Z+v\Theta-S\|_F`$, and sine of the angle between $`n_i',m_i`$ at most $`t/(1-t)`$. This proves the asserted bound. Consequently
$`\sqrt\lambda |q_i-q_i'|\le 6(t+\eta+\omega)`$
using $`\sqrt\lambda\le(1+\omega)/\sqrt{r_0}`$. Substitution into (13) with $`w_i|r_i-1|\le |x_i|`$ proves the stated estimate for $`\mathcal E_+`$, including its $`K`$ terms. The $`H`$, scale and two correction bounds give (12).

## 6. Combining the estimates

By (7), the loss in $`\mathcal F`$ is at most $`.0111`$ times the gradient bound plus $`.0061`$ times the $`B`$ derivative bound. Together with (12), take $`.003\omega^2+.033 A`$ out of the loss before treating the other terms. In (4) there remains more than $`.34\chi(z)+.45\eta^2`$ in coefficients, since
$$
       \mu(1-\sigma)-.003>.34,\qquad
                  (A_1-\mu-.033)\sigma>.45 .
$$

First take $`t\le1.1,\ \eta\le1`$. The other losses are at most
$$
 (.0111\cdot3.08+.0004)t^2+
 (.0111\cdot4.75+.0061\cdot2.85)t\eta+
 (.0111\cdot1.92+.0061\cdot4.34+.0003)\eta^2
      \le .039t^2+.447\eta^2 ,
$$
using (11) and completing a square. If $`t\le1.1,\ \eta>1`$, instead (10) gives at most $`.1\eta^2`$, using $`v\le5.2\eta^2`$. Throughout $`t\le1.1`$, $`k>.033`$ by concavity of $`j`$ and $`j(x)\ge .2x/(1+x)`$ for $`x\ge0`$, evaluating the secant at $`M=4.41`$. Hence $`k(1+1/(1+t))>.048`$.

Now take $`t\ge1.1`$. In (10) use $`v\le (3.82t+\eta)\eta`$. The other losses are at most
$$
 .0111\{.91(t^2+2t+1.74)+.33\}+.0008t^2+.447\eta^2 .
$$
Indeed the $`v`$ coefficient is at most .00621 and $`.00621(3.82t+\eta)\eta\le .0004 t^2+.446\eta^2`$. We have
$$
 k(1+1/(1+t))t^2\ge
             .0111\{.91(t^2+2t+1.74)+.33\}+.001t^2 .                     \tag{14}
$$
For a rational check use separately .035 and
$`c+(.2aM/(1+aM)-1/15)/(M-1)`$ in place of $`k`$. Subtract the right side and substitute $`t=1.1+x`$. After clearing positive denominators the two numerators, up to positive constants and linear factors positive for $`x\ge0`$, are
$$
\begin{split}
 &4779800x^3+23512740x^2+26089206x+2361877,\\
 &937580000x^5+5084590000x^4+48674527200x^3\\
 &\hspace{12mm}+198340553760x^2+203325168906x+14481908397 .
\end{split}
$$

Consequently for every $`\lambda>0`$,
$$
 \boxed{\mathcal Q\ge .0002\|R^{1/2}-I\|_F^2+.34\chi(z)+.003\eta^2.}      \tag{15}
$$
For every interior $`Y`$, divide the objective above (5) by $`\lambda`$ and let $`\lambda\to\infty`$. This gives $`L+D:Y\ge .34 r_0>0`$, and hence the same for all $`0\le Y\le I`$ by continuity. The boundary cases follow immediately. For interior $`Y`$ take $`\lambda=1/(L+D:Y)`$. The objective becomes the log of the ratio of $`L+D:Y`$ to the positive determinant term, so equality requires $`R=I,\ z=1`$. Then $`y=1,\ d=1,\ r_0=1,\ \lambda=1`$, and (5) gives $`h=0`$, so every $`r_i=1`$. Equality then requires $`Y=\Pi`$ by [F25](F25-EqualWeights.md) (1). This proves F1 under (7), and F2 follows by [F24](F24-ExtremeRatios.md) F2 and [F25](F25-EqualWeights.md) F2.

## 7. Physical check and scalar bound

Use the [F24](F24-ExtremeRatios.md) §§2–3 transfer on the physical reference. All of these bounds involve only the reference, so they apply even in F1 where no target ratio conditions are imposed. For instance one can apply [F24](F24-ExtremeRatios.md) F1 with temporary target weights $`\xi`$, which satisfy both ratio conditions. In this section $`m=(\sqrt{z_i})_{i>0}`$ denotes the physical angular vector of [F24](F24-ExtremeRatios.md) §5, distinct from the unit $`n`$ of (5). Use the trial angular vector $`g`$ of [F24](F24-ExtremeRatios.md) §2. Then
$$
        \|n-g\|\le .000501 .
$$
Indeed $`n_i=g_i\sqrt{e_i/\bar e'}`$ for the derivatives in [F24](F24-ExtremeRatios.md) (3), with $`\bar e'=\sum_{i>0}g_i^2 e_i`$, $`1-.001\le e_i\le1+.001`$. Thus the squared norm equals $`2(1-\mathbb E\sqrt e/\sqrt{\bar e'})`$ for probabilities $`g_i^2`$. Rationalize the difference and use $`{\rm Var}(\sqrt e)\le(\sqrt{1.001}-\sqrt{.999})^2/4`$. It follows that
$$
 \|S-S_0\|_F\le.0068+
 \|S_{\rm tr}-a I+(a+b)mm^t\|_F+
                 1.684\big(\max_i |g_i/m_i-1|+.000501\big).              \tag{16}
$$
Here $`1.684>(a+b)\sqrt2`$ and $`\|nn^t-mm^t\|_F\le\sqrt2\|n-m\|`$. Use the continuous quotients in the trial fields. For $`s\le2^{-24}`$ the [F24](F24-ExtremeRatios.md) §5 end estimates give at most .0004 for the matrix term and .00004 for the maximum in (16), so (7) follows there including $`c_0`$ by $`.001+.005(1.001)<.0061`$ and $`P<2^{-51}`$.

On F21 panels $`i=0,\ldots,6`$, use the first stage of [F24](F24-ExtremeRatios.md) §6 without subdivision. They have full angular rectangles $`0\le u\le1/3,\ 0\le v\le1/2,\ z=(u,(1-u)v,(1-u)(1-v))`$. To check the matrix term of (16), the three diagonal Bernstein arrays 28,31,33 are corrected by subtracting $`7/15`$ and adding $`(25/21) z_i`$. The coefficients of a multilinear function at the array degrees are its values on the corresponding uniform grid, since the Bernstein averages of the grid coordinates are the variables themselves. For the off-diagonal entries add $`25/21`$ to each of the three quotient fields and use $`\sum_{i\ne j} z_i z_j\le2/3`$. Square and sum, taking the common errors of the arrays into account. For (7) use [F24](F24-ExtremeRatios.md) (3),(5) and the indicated fields directly.

Finally (8) uses the bound $`|p''(x)|/2\le.112`$. In terms of $`q=p(x)`$, the absolute value divided by two is
$$
 \frac{|(1-q)^3-4q^3|q^3(1-q)^3}
                      {5\{((1-q)^2+4q^2)/5\}^3}.
$$
This follows by inverse differentiation. The rational replay bounds the four factors separately by endpoints on 4096 equal intervals (the expression inside the absolute value decreases). This finishes the proof including the scalar and panel checks.

## 8. Inputs and limits

* Note [F14](F14-PressureError.md) §§1–2,4–6, identity and qualitative vertex comparison.
* Note [F20](F20-AxisEnd.md) §§2–3,8, physical coordinates and trial coefficients.
* Note [F21](F21-TrialCheck.md) §§2,5–6,8, domains, tensors and arithmetic.
* Note [F22](F22-FixedRoot.md) F2, §§2,4–6,8, stationary root, physical fields and end.
* Note [F23](F23-CompactTest.md) §§2–4, frame, logarithmic reduction and the unmodified matrix.
* Note [F24](F24-ExtremeRatios.md) F1–2, §§2–6,8, transfer, extreme cases and first-stage fields.
* Note [F25](F25-EqualWeights.md) F1–2 and §§2–3,6, notation and remaining negativity test.

Bounding the shift of the spectral term by a constant times the change of its matrix argument alone loses the vanishing at equality. Even for a fixed base error this would give a first-order loss under a small weight change, whereas the costs in (15) vanish quadratically. Equation (9) retains the cancellation. The effective test only removes the specified polar region of the fixed-wall comparison.

## 9. Running the computation

Use [F24](F24-ExtremeRatios.md) §8 inputs, platform and instructions for the first stage, including its **fields.py**. Use **harmonic.py** below with its final line feed and assertions enabled. Use a fresh directory, or reuse the identical first-stage arrays from that replay. The needed first-stage rows are 0 through 6. The eight output lines give the panel, strict upper bounds in billionths on the matrix term of (16), its angular maximum, the full right hand side of (16), and then the bounds on $`P, |c_0-1|,\max_{i>0} c_i,1-\xi_0`$, followed by the scalar success message.

```sh
g++ -std=c++17 -O3 -march=native -fPIC -shared cert.cc -o cert.so
python3 -B "$PWD"/fields.py 0 1 2 3 4 5 6 >fields.log
python3 -B "$PWD"/harmonic.py
```

**harmonic.py**

```python
from fractions import Fraction as F
import struct
from math import isqrt,prod
from pathlib import Path
rt=Path(__file__).parent
def read(i):
    B=[]
    with open(rt/'cache'/('leaf23_%02d.bin'%i),'rb') as f:
        assert struct.unpack('<i6d',f.read(52))[0]==i
        for j in range(40):
            a,b,c,e=struct.unpack('<3iq',f.read(20)); n=a*b*c
            t=struct.unpack('<%dq'%n,f.read(8*n))
            B.append(((a,b,c),t,e))
        assert not f.read(1)
    return B
U=1<<31
def check(i):
    X=read(i)
    def val(j,b=0):
        (_,w,e)=X[j]
        return max(abs(F(min(w)-e,U)-b),abs(F(max(w)+e,U)-b))
    P=val(4)*F(1002005,1000000)
    co=val(8,1)*F(1005,1000)+F(5,1000)
    ct=max(val(i) for i in [25,26,27])*F(1005,1000)
    xi=val(21,1)+F(575,1000000)
    eg=max(val(i,1) for i in [15,16,17])
    df=0
    for j,k in enumerate([28,31,33]):
        (a,b,c),w,e=X[k]
        assert b>1 and (c>1 or j==0)
        er=0
        for p,m in enumerate(w):
            x=F((p//c)%b,3*(b-1));y=F(p%c,2*max(1,c-1))
            z=(x,(1-x)*y,(1-x)*(1-y))[j]
            er=max(er,abs(F(m,U)-F(7,15)+F(25,21)*z))
        df+=(er+F(e,U))**2
    df+=F(2,3)*max(val(j,-F(25,21)) for j in [29,30,32])**2
    ef=F(isqrt(int(10**18*df))+1,10**9)
    eps=F(68,10000)+ef+F(1684,1000)*(eg+F(501,1000000))
    assert P<=F(4,10**7) and ct<=F(15,10**8)
    assert co<=F(6,1000) and co+P*(1+co)<=F(61,10000)
    assert eps<=F(111,10000) and xi<=F(8,10000)
    print(i,*(int(10**9*a)+1 for a in (ef,eg,eps,P,co,ct,xi)))
for i in range(7):check(i)
for k in range(4096):
    x=F(k,4096);y=F(k+1,4096)
    d=F(1,5)*((1-y)**2+4*x**2)
    a=max(abs((1-q)**3-4*q**3) for q in (x,y))
    assert a*y**3*(1-x)**3 < 5*F(112,1000)*d**3
print("scalar ok")

```

**harmonic.log**

```text
0 1981 75 7645791 1 5000159 1 575004
1 6414 299 7650600 1 5000531 1 575016
2 20981 1193 7666673 1 5001835 1 575101
3 69052 4766 7720761 1 5006722 1 575656
4 228395 19038 7904138 2 5027145 1 579300
5 759630 75865 8531069 18 5123415 5 603126
6 2544132 300016 10693042 380 5632763 134 759679
scalar ok
```

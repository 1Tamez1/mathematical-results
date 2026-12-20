# Note F16. A residual criterion with local estimates in the fixed four-cube

## 1. Scope and criterion

Take exactly $`K=[-1,1]^4`$, generalized affine area and zero volume term. Allow all nonempty compact convex subsets in the maximization, with zero area on thin sets. We address two unknowns in Note [F15](F15-TrialInverse.md) (6), the strong inverse norm and the nonlinear Lipschitz bound in that test. Here is a different criterion which uses neither number. It tests a trial by a weak energy bound, a comparison on the ends and a scalar iteration on ordinary balls. All constants in the iteration and the conversion from the weak estimate at the ends are given below. The sufficient inequalities still have to be verified for an actual trial, including the comparison with rival data. This paper does not assert uniqueness unconditionally.

Use a trial $`q`$ as in Note [F15](F15-TrialInverse.md) §1. It is an invariant degree-one gauge, invariant meaning under all signed permutations. Its physical charts use $`q_c(X)=q(n+X)`$, $`n\in E=\{\pm e_i\}`$, $`X\perp n`$. It is smooth with positive gauge Hessian off the eight poles and
$$
 q_c=1+C R^A+O_*(R^{A+1}),\qquad R=|X|,\quad A=9/2,\quad C>0 .
$$
Stars include estimates with all fixed cylinder derivatives. Drop the subscript in a chart. Write $`\beta=1/5,\ \alpha=1-\beta,\ k=12/5`$. For a positive scalar $`Q`$ and a positive definite three by three matrix $`B`$, put
$$
 F(B)=(\det B)^\beta,\quad S(Q,B)=Q^{-3}F(B)B^{-1},\quad
 b(Q,B)=Q^{-4}F(B),\qquad \mathcal L Z=Z-\beta(\operatorname{tr}Z)I .
$$
Then, with $`H=D^2 q`$, the area $`J(q)`$, free Euler density and dimensionless error are given by
$$
 d\mu=q^{-3}F(H)dX,\qquad J=\int d\mu,\qquad
 \mathscr R(q)=\beta\operatorname{div}\operatorname{div}S(q,H)-3b(q,H),
 \qquad r_q=-\mathscr R(q)/b(q,H).                                       \tag{1}
$$
The free density acts on chart variations with $`dX`$. These conventions agree with [F15](F15-TrialInverse.md) (13). Integrate globally by covering the sphere once, for instance on the eight sectors $`\max_i |X_i|\le1`$ in the respective charts, ignoring overlap of measure zero. All ball tests below use full free charts across sector boundaries.

Use the invariant energy space $`\mathcal E`$ of [F15](F15-TrialInverse.md) §3. Measure variations $`u`$ by
$$
      D_q u=H^{-1/2}D^2u H^{-1/2},\qquad
      N(u)^2=\int |D_q u|^2d\mu,\qquad \|u\|_*=\sup |D_q u| .              \tag{2}
$$
Matrix norms without subscripts are Frobenius. The norms in (2) are independent of chart, since the two degree-one Hessians on a ray transform by the same congruence and scale. The supremum will be used on continuous free data. Use trial changes
$$
  p=q+u,\quad u\in\mathcal X_8,\quad \|u\|_*\le d,\qquad 0<d<1,            \tag{3}
$$
where $`\mathcal X_8`$ is [F15](F15-TrialInverse.md) (5) with $`H^8`$ in place of $`H^4`$, always invariant. In particular $`u=\lambda R^A+R^5 V`$ with $`V\in H^8(dt\,d\theta)`$ on each end, $`\theta=X/R,\ t=\log(R_0/R)`$, using any fixed $`0<R_0<1`$. The coefficient $`\lambda`$ is common to all ends. On every chart, integrating from the pole gives
$$
 |\lambda|\le d C,\quad |u(X)|\le d(q(X)-1),\qquad
 |Du(X)|\le d\int_0^1\|H(sX)\|_{\rm op}|X|\,ds .                          \tag{4}
$$
All gauges in (3) are positive with positive gauge Hessian off the poles and define bodies inside the cube with unit axial intercepts. Indeed the Hessian on the sphere vanishes at the poles and the homogeneous extensions are convex also along lines through zero. Then apply the coordinate reflections.

**Criterion.** Make the following tests.

1. For some $`m>0,\ e\ge0`$, for (3) and invariant free tests $`\psi`$, require
$$
     -J''(p)[\psi,\psi]\ge m N(\psi)^2,\qquad
             \left|\int \mathscr R(q)\psi\right|\le e N(\psi) .             \tag{5}
$$
Section 2 gives ways to test these inequalities using the trial alone.
2. Require the end bound of §3 with a finite $`L`$ and the local bounds of §5 with strict conclusion (18). All tests of coefficients can use the enclosures in (3)–(4).
3. Require Note [F14](F14-PressureError.md) (2) with a positive margin for the data of (3) as in [F15](F15-TrialInverse.md) §5. It suffices to do so on all possible jets of stationary members in the enclosure, including the correct leading coefficient. Use paired rival weights or the full constraints in [F14](F14-PressureError.md) (2), and the full rival matrix interval. [F14](F14-PressureError.md) F2 is available for caps of the stationary class.

Then the original cube has exactly one maximizer. In fact (1)–(5) and the end and local tests alone give a stationary gauge in (3). The last comparison forces every global maximizer to equal this body. The stationary body so obtained then has zero positive index and nullity by [F15](F15-TrialInverse.md) F1. No uniqueness of all stationary bodies is required.

## 2. Weak bounds and the leading coefficient

The norm $`N`$ is equivalent to the energy norm. Indeed on a sector $`H\asymp R^{A-2} I`$, $`\mu\asymp R^A\,dR\,d\theta/R`$. Thus $`N^2`$ is comparable to the integral of $`R^{-A}|R^2D^2 u|^2`$ in logarithmic polar measure. It controls there the corresponding integrals with $`R Du`$ and $`u`$ by one-dimensional Hardy inequalities from zero along rays. For the first step use
$$
 \int_0^b R^{-2h}|v|^2\,dR/R\le h^{-2}\int_0^b R^{-2h}|R v'|^2\,dR/R
$$
on $`v=Du,\ h=A/2-1`$, then take $`v=u,\ h=A/2`$. Integration by parts gives this for tests zero near zero, since the outer endpoint term has favorable sign. Density and the usual polar change of derivatives give the assertion. This argument also bounds $`\int (u/q)^2d\mu`$ by a trial constant times $`N^2`$.

For (5), [F15](F15-TrialInverse.md) F1 with (11)–(12) there gives a lower bound at $`q`$ when the local condition there and $`\xi>0`$ hold. One can use the following more direct calculation. At the trial let $`h=-\psi/q`$, regarded as a function of simplex weights as in [F15](F15-TrialInverse.md) (8). With $`\mathcal W`$ from [F15](F15-TrialInverse.md) (2), use any bound
$$
           |D_q\psi+h I|\le C_0\sqrt{\mathcal W}.
$$
It is a linear map norm at a point using [F15](F15-TrialInverse.md) (7)–(8) and differentiation in the physical chart. It is bounded by the proof of [F15](F15-TrialInverse.md) (11)–(12), since $`D_q\psi+hI`$ involves only first and second derivatives of $`h`$ after composition. Thus $`N(\psi)\le(C_0+\sqrt{3K_\rho K_V})(\int\mathcal W d\mu)^{1/2}`$ by [F15](F15-TrialInverse.md) §2. To transfer a bound to (3) compare the following two quadratic forms at $`p`$ and $`q`$, with $`z=\psi/p,\ D=D_p\psi`$,
$$
             \int \{\beta |D|^2-\beta^2(\operatorname{tr}D)^2+
                      6\beta z\operatorname{tr}D-12z^2\}\,d\mu_p .         \tag{6}
$$
This is $`-J''(p)[\psi,\psi]`$ by twice differentiating the area. Its difference from the trial form is bounded by integrating the pointwise absolute difference using (3)–(4), which is at most $`O(d)(|D_q\psi|^2+|\psi/q|^2)d\mu`$ for $`d\le1/2`$. In particular there is no derivative of the unknown Hessian to bound. For the second part of (5), integrate twice along each sector ray. If $`b_*`$ is its outer radius, put
$$
 P(R,\theta)=\int_R^{b_*} t^2(t-R)\mathscr R(q)(t\theta)\,dt .
$$
One may take $`e^2`$ to be the sum over sectors of $`\int P^2(\theta^t H\theta)^2/(R^2 q^{-3}F(H))\,dR\,d\theta`$, by Cauchy–Schwarz. Indeed the test has zero value and first derivatives at the pole. Formula (1) and the leading model give $`R^3\mathscr R(q)=O_*(R)`$, as in [F15](F15-TrialInverse.md) §4.

Consider the free equation
$$
                    \mathscr R(q+u)=(1-\tau)\mathscr R(q),\qquad
                              0\le\tau\le1 .                             \tag{7}
$$
For solutions in (3), testing along the segment from $`q`$ gives
$$
    N(u)\le U_0:=e/m,\qquad
                    0\le J(q+u)-J(q)\le e U_0 .                           \tag{8}
$$
Indeed $`J'(q)[u]=a_u=\int\mathscr R(q)u`$, $`J'(q+u)[u]=(1-\tau)a_u`$, so $`\tau a_u\ge m N(u)^2`$. These pairings and (5) extend by energy density, or by cutting off $`u=O_*(R^A)`$ with the derivatives needed here. Area is concave along this segment by (5), which proves (8) including $`\tau=0`$.

Put $`c=1/(A-1)=2/7`$ and
$$
 M(C)=4\pi\beta(2-c)(AC)^{-2/5}(A-1)^{1/5}.
$$
Here $`J'(q)`$ on arbitrary $`C^2`$ tests means the formal stress pairing as in Note [C4](C4-GaugeEquation.md) (2) with the opposite sign. It consists of the free density minus $`M(C)`$ at each pole. Indeed the leading stress $`S`$ has radial and tangential entries $`c,1,1`$ times $`(AC)^{-2/5}(A-1)^{1/5}/R`$. Its divergence is that constant times $`(c-2)\theta/R^2`$, with the corresponding point mass after a second divergence. The remainder is $`O_*(1)`$ with vanishing boundary terms. For $`p`$ the same argument applies with $`C+\lambda`$, since the stress remainder is $`O(R^{-1/2})`$ with one cylinder derivative by (3). Consequently scaling and (7) give
$$
 \begin{split}
   8M(C)&=kJ(q)+\int \mathscr R(q)q,\\
   8|M(C+\lambda)-M(C)|
       &\le |8M(C)-kJ(q)|+(k+1)e U_0 .                                  \tag{9}
 \end{split}
$$
For the second line subtract the two scaling identities and use (8). Use any resulting upper bound $`\Lambda`$ for $`|\lambda|/C`$, also using (4). In particular one can estimate the leading change with no strong inverse norm.

## 3. Weighted estimate at the eight ends

All the following estimates concern (7) within (3). Work on $`R\le R_0<1,\ t=\log(R_0/R)\ge0`$, with measure $`dt\,d\theta`$, full sphere $`\mathbb S^2`$. Use
$$
  a=AC,\quad D_0=\operatorname{diag}(\sqrt c,1,1),\quad
  B=a^{-1} D_0 R^{2-A} H D_0,\qquad
  \mathcal H_j v=D_0 R^{2-j}D^2(R^j v)D_0
$$
in radial and orthonormal angular blocks. In particular $`B=I+O_*(R)`$. Set
$$
  U=u/(aR^A),\quad W=U-\lambda/a,\quad Z=\mathcal H_A W,\qquad
  \widetilde B=B+(\lambda/C)I+Z ,\qquad \widetilde Q=q+u .
$$
Then $`\widetilde B`$ is the corresponding end Hessian of $`\widetilde Q`$. Define the errors
$$
 \begin{split}
 E_1={}&S(\widetilde Q,\widetilde B)-S(q,B)
              -\{(1+\lambda/C)^{-2/5}-1\}I+\mathcal L Z,\\
 g_1={}& a R^A\{15[b(\widetilde Q,\widetilde B)-b(q,B)]
                                      +5\tau b(q,B)r_q\}.                \tag{10}
 \end{split}
$$
Here $`r_q`$ is always (1). In weak form on the open end,
$$
       \int \mathcal H_0\phi:\mathcal L Z
                    =\int \mathcal H_0\phi:E_1-\int\phi g_1 .             \tag{11}
$$
Indeed $`F(H)=a^{3/5}c^{-1/5}R^{A-3}F(B)`$, so changing to cylinder measure in the stress integral contributes the constant $`a^{-2/5}c^{-1/5}`$ with $`\mathcal H_0`$ on the test. The removed constant matrix in (10) has zero pairing by the model calculation of §2. Subtract the equations (1) using (7).

Here are scalar tests to bound $`\|e^{t/2}Z\|_2`$. With $`b_0=11/4`$ use the weak bound
$$
 \begin{split}
 \|e^{-b_0 t} e^{t/2} Z\|_2 &\le B_0,\\
 B_0&= \sup_{R,\theta}\frac{\|B\|_{\rm op}}
                {\sqrt{R_0^A a^{3/5}c^{-1/5}q^{-3}F(B)}}\,
              \frac{U_0}{\sqrt8}+\Lambda\sqrt{12\pi/A}.                  \tag{12}
 \end{split}
$$
In fact $`|Z+(\lambda/C)I|\le\|B\|_{\rm op}|D_q u|`$ by congruence, and the eight disjoint ends have identical energy. The second term is the norm of the constant matrix with weight $`e^{-At/2}`$.

Choose nonnegative numbers $`d_E,d_g,b_E,b_g`$ giving
$$
 \begin{split}
 \|e^{t/2} E_1\|_2 &\le d_E\|e^{t/2}Z\|_2+b_E,\\
 \|e^{t/2} g_1\|_2 &\le d_g\|e^{t/2}Z\|_2+b_g .
 \end{split}
$$
For these two estimates use only the indicated enclosures (3)–(4), (8)–(9), with $`\tau\in[0,1]`$. For example take a pointwise coefficient on $`|Z|`$ by differentiating $`S(\widetilde Q,\cdot)+\mathcal L`$ and $`15a R^A b(\widetilde Q,\cdot)`$ on the segment from $`B+(\lambda/C)I`$ to $`\widetilde B`$ wherever the segment is positive. Take suprema of these coefficients. The errors left at $`Z=0`$ in (10) are $`O(R)`$, using (4) and cancellation of the constant stress, and can be bounded in weighted $`L^2`$. Larger terms on a finite strip can alternatively use (12). Require
$$
       \frac94\left(\frac{21}4 d_E+7d_g\right)<1,\qquad
       L\ \ge\
       \frac{(9/4)\{ B_0+(21/4)b_E+7 b_g\}}
                   {1-(9/4)\{(21/4)d_E+7 d_g\}} .                        \tag{13}
$$
Then $`\|e^{t/2}Z\|_2\le L`$. All these norms are finite to begin with by (3). The proof follows.

## 4. Cylinder constants

Use (11) on the half-cylinder with test $`\phi=e^{t/2}\zeta`$. The left hand side becomes the pairing of $`\mathcal H_{-1/2}\zeta`$ with $`\mathcal L\mathcal H_5 W_1`$, where $`W_1=e^{t/2}W`$. Thus $`\mathcal H_5 W_1=e^{t/2}Z`$. First extend the two weighted right hand data by zero and solve on the full cylinder in the invariant class. Denote the resulting scalar by $`W_*`$. We have
$$
       \|\mathcal H_5 W_*\|_2
           \le (21/4)\|e^{t/2}E_1\|_2+7\|e^{t/2}g_1\|_2.                \tag{14}
$$
For details let $`l`$ be spherical harmonic degree, $`P=l(l+1)`$, $`v`$ the square of the real Fourier frequency $`\omega`$. Only $`l=0`$ and even $`l\ge4`$ occur by symmetry. The squared norms of the two operators on unit harmonics are
$$
 h_j=c^2(v+j^2)(v+(j-1)^2)+2c(v+(j-1)^2)P+
                   P(P-1)-2jP+2(v+j^2).
$$
Indeed use Note [D1](D1-Difference.md) (8) at exponent $`j-i\omega`$ with the two factors $`D_0`$. Images of orthogonal harmonics are orthogonal by the same integration by parts. By D1 (9) the squared modulus of the scalar symbol on the left is
$$
   D=\alpha^2 c^4\prod_{i=l,l+3}
      \{(m_i+v-b_0^2)^2+4v b_0^2\},\qquad
                         m_i=81/16+(7/2)i(i-2).
$$
In particular there are no zeros. One has $`h_5h_{-1/2}\le(21/4)^2D`$, $`h_5\le49D`$. These inequalities follow by expanding in $`v`$ at $`l=0`$, and in $`v,l-4`$ at $`l\ge4`$. To give the arithmetic, the largest ratios of corresponding coefficients to those of $`D`$ in the two expansions are respectively
$$
 \begin{array}{c|cc}
     &0&4+(l-4)\\\hline
 h_5 h_{-1/2}&216675/8192&101323945/21307392\\
 h_5&99225/2048&534835/47941632
 \end{array}
$$
with zero numerator where the denominator coefficient is absent. Equivalently subtract each left polynomial from its proposed bound times $`D`$ and check nonnegative coefficients. This proves (14) by Fourier division and Bessel's inequality on the tensor data. The resulting solution is in $`H^2`$ since $`h_5`$ is comparable to $`(1+P+v)^2`$.

On $`t>0`$ write $`X=\mathcal H_5 W_1`$ and let $`\mathcal D`$ be the closed span there of $`\mathcal H_5`$ applied to homogeneous solutions of the scalar equation in $`H^2`$ on the half-cylinder, in the same symmetry class. Thus the orthogonal projection $`X_\perp`$ off $`\mathcal D`$ satisfies $`\|X_\perp\|_2\le\|\mathcal H_5 W_*\|_2`$, using (11). Multiplication by $`T=e^{-b_0t}`$ has
$$
           \|TY\|_2\ge(4/9)\|Y\|_2 \qquad(Y\in\mathcal D).
$$
To see this, in degree zero the only decaying exponential has rate $`\sqrt{249}/4-b_0`$, giving the bound by integration. In each remaining degree the rates are $`r=\sqrt{m_l}-b_0,\ s=\sqrt{m_{l+3}}-b_0`$, by the four simple roots of D1 (9). The angular tensors of different degrees remain orthogonal even at different exponents. It suffices for arbitrary two coefficient vectors to check the matrix with diagonal $`k_0(2r),k_0(2s)`$ and off-diagonal $`k_0(r+s)`$ is positive semidefinite, where $`k_0(x)=1/(x+11/2)-16/(81x)`$. For $`l=4`$, $`r=3,\ 8.53<s<8.56`$ gives strict positivity by direct substitution or bounding the two terms in $`k_0`$ separately. For $`l\ge6`$, $`2r\ge13`$ and $`k_0`$ is positive and log convex there. Indeed
$`(\log k_0)''=x^{-2}+(x+11/2)^{-2}-(x-88/65)^{-2}\ge0`$.
These estimates pass to the closed span.

Finally $`\|X\|\le(9/4)(\|TX\|+\|X_\perp\|)`$. In fact if $`Y=X-X_\perp\ne0`$, test $`TX`$ against $`TY/\|TY\|`$. Moving $`T`$ across this unit vector gives a vector of norm at most one with component along $`Y`$ at least $`4/9`$. Thus $`(4/9)\|Y\|\le \|TX\|+\sqrt{1-(4/9)^2}\|X_\perp\|`$, yielding the assertion by Pythagoras. With (12) and (14) this proves (13)'s conclusion. No trace of a third derivative on a cross-section is needed.

## 5. Conversion to a pointwise Hessian bound

For every free center $`X_*`$ in a physical sector including its free boundaries, choose a ball in the following coordinates whose closure lies off the poles:
$$
 X=X_*+T_* z,\quad |z|<1,\qquad
 h=q(X_*),\quad T_*=\epsilon\sqrt h\,H(X_*)^{-1/2},\quad \epsilon>0 .
$$
Allow points of this ball outside the sector, using the same physical chart. Require the singular values of $`T_*/|X_*|`$ bounded above and bounded away from zero uniformly and $`|X|/|X_*|`$ likewise. Here $`X_*`$ is taken in a sector chart based at its largest coordinate in absolute value. Use local variables
$$
  Q=q(X)/h,\qquad V=u(X)/h,\qquad
  B=\epsilon^{-2}D_z^2Q,\quad J_0=\epsilon^{-2}D_z^2 V .
$$
Then $`B(0)=I,\ |J_0(0)|=|D_q u(X_*)|`$. On these balls bound the root mean square of $`J_0`$ by $`M_0`$ using (8), (9), (13). Specifically one may take
$$
  M_0=\frac{\sup\|B\|_{\rm op}}{\sqrt{|B_1|\inf(d\mu/dz)}}\, U_0 ,
$$
where $`|B_1|=4\pi/3`$. This follows from $`|J_0|\le\|B\|_{\rm op}|D_q u|`$. On balls entirely in an end, one can instead use
$$
 M_0=\sup\|B\|_{\rm op}\ \sup\|B_{\rm end}^{-1}\|_{\rm op}
          \left\{ L\sqrt{\frac{\sup(e^{-t}R^3)}{|B_1|\det T_*}}
                                      +\sqrt3\,\Lambda\right\}.           \tag{15}
$$
Indeed $`B_{\rm end}`$ is §3's matrix, and $`dt\,d\theta=R^{-3}dX`$ as positive measures. The constants can vary with the center.

Define on this ball
$$
 \begin{split}
 \mathcal B(z,Y)&=S(Q+V,B+Y)-S(Q,B)+\mathcal L Y,\\
 g_2&=\epsilon^2\{15[b(Q+V,B+J_0)-b(Q,B)]+5\tau b(Q,B)r_q\}.
 \end{split}
$$
Take uniform bounds over the data (3)–(4) and $`\tau\in[0,1]`$. Take $`Y`$ constant under $`z`$-derivatives, with $`|Y|\le d\sup_{B_1}\|B\|_{\rm op}`$, requiring $`B+Y>0`$ throughout. For nonnegative $`a_0,a_1,b_2`$ test
$$
     \|\partial_Y\mathcal B(z,Y)\|_{\rm op}\le
                     \alpha(a_0+a_1 |z|),\qquad
     |\operatorname{div}\operatorname{div}\mathcal B(z,Y)-g_2|
                                      \le \pi^2\alpha b_2 .              \tag{16}
$$
The two divergences are in $`z`$. They use up to second derivatives of $`V`$, even though the equation has order four. A bound on the derivative of $`B`$ and on the first derivative of $`V`$ can be used to pass from the center to the first estimate in (16). The norms of operators on matrices use the Frobenius norm on the domain and range.

Choose $`0<\kappa\le 1/2`$, let $`r_j=\kappa^j,\ D_\kappa=\kappa^{-3/2}`$, and starting from $`E_0=M_0`$ calculate
$$
 \begin{split}
       C_j&=(a_0+a_1 r_j) E_j+b_2 r_j^2,\\
       E_{j+1}&=(7/2)\kappa E_j+D_\kappa C_j .
 \end{split}                                                            \tag{17}
$$
Require
$$
 \boxed{
  (7/2)\kappa+D_\kappa a_0<1,\qquad
  M_0+\sum_{j\ge0}\left\{\tfrac{\sqrt{21}}2(1-\kappa^2)E_j+
                                            D_\kappa C_j\right\}<d .}    \tag{18}
$$
Use strict uniform margins, $`\kappa`$ fixed or in a compact subinterval of $`(0,1/2]`$, and uniformly bounded constants in (16)–(17). For a finite tail test, once $`(7/2)\kappa+D_\kappa(a_0+a_1 r_n)\le a'<1`$, one has $`\sum_{j=n}^\infty E_j\le (E_n+D_\kappa b_2 r_n^2/(1-\kappa^2))/(1-a')`$.

We prove this test. By constant affine change of physical variables in (7),
$$
    \alpha\Delta^2 (V/\epsilon^2)
      =\operatorname{div}\operatorname{div}\mathcal B(z,J_0(z))-g_2 .      \tag{19}
$$
Indeed the factor of the stress relative to the scalar term under the two derivatives is $`1/\epsilon^2`$, and $`\operatorname{div}\operatorname{div}\mathcal L(D^2 w)=\alpha\Delta^2 w`$.

On $`B_{r_j}`$, use mean square normalized by the ball volume. Write $`M_j'`$ for the matrix mean of $`J_0`$. We claim its root mean square deviation from this mean is at most $`E_j`$. This holds at zero index. Subtract the term $`\mathcal B(z,M_j')`$ inside the differentiated part in (19), adding its double divergence to the scalar part. The differentiated tensor after division by $`\alpha`$ then has root mean square at most $`(a_0+a_1 r_j)E_j`$, and the scalar part is bounded by $`\pi^2 b_2`$. The clamped solution $`w\in H^2_0(B_{r_j})`$ for the biharmonic operator with this right side has Hessian root mean square at most $`C_j`$. Indeed test by $`w`$, using $`\|D^2w\|_2=\|\Delta w\|_2`$ and $`\|w\|_2\le(r_j/\pi)^2\|\Delta w\|_2`$. The latter follows from the ball Poincaré inequality by integration by parts. Its gradient version follows by applying the interval inequality in each direction to $`R w(R\theta)`$. The Hilbert space solution exists by the same bounds.

Project $`J_0`$ in $`L^2`$ onto componentwise biharmonic matrices on the ball, a closed space by the distributional equation. Denote the projection by $`D_1`$. Since $`J_0-D^2w`$ belongs to this space, the remainder has root mean square at most $`C_j`$. Moreover $`D_1`$ has mean $`M_j'`$ and deviation at most $`E_j`$ on this ball. For a biharmonic function on a three-ball, contraction of radius by $`\kappa`$ multiplies the root mean square deviation by at most $`(7/2)\kappa`$. The mean moves by at most $`(\sqrt{21}/2)(1-\kappa^2)`$ times the old deviation. To see both statements, rescale to the unit ball and use spherical harmonics with radial factors $`R^l(a+b R^2)`$. These are the regular solutions of the separated biharmonic equation, by applying the Laplacian twice, using smoothness at the center. For degree zero the mean of $`R^2`$ is $`3/5`$ and its variance $`12/175`$. For $`l\ge1`$ the coefficient norm squared has Gram entries proportional to $`1/(2l+3),1/(2l+5),1/(2l+7)`$, in order of increasing powers. Projection onto $`(a,0)`$ along the second coordinate has norm $`(2l+5)/2`$. Thus $`(a,b)\mapsto\kappa^l(a,\kappa^2 b)`$ has norm at most $`\kappa^l(2l+5)/2\le(7/2)\kappa`$. Orthogonality gives both assertions also for the matrix.

Passing to the smaller ball costs at most $`D_\kappa`$ on the remainder. This proves the claimed deviation by (17), and bounds $`|M_{j+1}'-M_j'|`$ by the summand in (18). Since $`J_0`$ is continuous and $`|M_0'|\le M_0`$, (18) yields
$$
                  \|u\|_*\le d-\epsilon_0                                \tag{20}
$$
for a fixed $`\epsilon_0>0`$. In addition (17) gives decay $`E_j\le C r_j^\gamma`$ for some uniform $`\gamma>0`$, by the first strict bound in (18). This proves uniform interior Hölder control of the scaled Hessians, as made precise next.

## 6. Existence by continuation

Take $`\mathcal Y_4`$ to be the free density space of [F15](F15-TrialInverse.md) F2 with $`H^4`$ in place of $`L^2`$. Thus a density in the pairing with $`\phi\,dt\,d\theta`$ has the form $`R^{1/2} B_1,\ B_1\in H^4`$ on the ends. For (3), the free mapping $`u\mapsto\mathscr R(q+u)`$ is analytic from an open neighborhood in $`\mathcal X_8`$ to $`\mathcal Y_4`$. This follows by the argument of [F15](F15-TrialInverse.md) §4 and Note [A1](A1-Analytic.md) §6. On the ends, $`R^{2-A}D^2(q+u)`$ consists of the homogeneous leading matrix of coefficient $`C+\lambda`$ plus $`R^{1/2}H^6`$, using (3). The dimensionless stress has the same decomposition by the Sobolev multiplication algebra and the matrix power series on sufficiently far tails. Its leading stress has zero free double divergence. Applying the two derivatives in scaled coordinates leaves the stated density weight. The scalar term has overall factor $`R^A`$. On compact regions use the matrix power series locally near each uniformly positive Hessian in the $`H^6`$ algebra. Thus (7) is an analytic equation, with no mass in the range space.

We give the compactness details needed for continuing it. The conclusion of (17) controls mean square oscillations of $`D^2 u`$ on every compact free region, and of $`r^{2-A}D^2u(n+r y)`$ on fixed annuli $`1/2\le |y|\le 2`$ for small $`r`$. The root mean square oscillations are bounded by a constant times the radius to a common positive power in the respective coordinates. Indeed the balls of §5 are ellipsoids in the original coordinates with bounded eccentricity, their outer sizes comparable to $`|X_*|`$. For the claim on annuli restrict to sizes at most a fixed small fraction of $`|X_*|`$. Any sufficiently small round ball is covered by a concentric one of the tested ellipsoids with at most a fixed volume ratio. The constant linear changes from $`J_0`$ to the indicated Hessians are uniformly bounded by the trial bounds. Across sector seams in a compact free region one can change charts. The change on the Hessian is a smooth congruence with smooth scalar factor, uniformly bounded with derivatives on small overlap sets, by homogeneity. The Hessians themselves are bounded in these coordinates by (3). This proves the claimed oscillation estimates. They give a uniform Hölder bound, with exponent decreased into $`(0,1)`$ if needed. Indeed dyadic means differ by at most a geometric sequence of such bounds, and means at two centers can be compared on a ball of a fixed multiple of their separation.

All solutions in (3) are now smooth off the poles with uniform derivative bounds in the same normalization. Here are details for the annuli. Put $`P(y)=(p(n+r y)-1)/r^A,\ Q=1+r^A P,\ B=D_y^2P,\ W'=Q^{-3}(\det B)^{-4/5}`$. By (3)–(4) and the preceding estimates, $`P`$ has a uniform $`C^{2,\gamma}`$ bound on fixed enlarged annuli and $`B`$ is uniformly positive definite. The equation there is
$$
   \beta\operatorname{cof}(B):D_y^2 W'
        = 3 r^A b(Q,B)+(1-\tau)r^3\mathscr R(q)(r y),
        \qquad
   \log\det B=-(5/4)\log W'-(15/4)\log Q .                               \tag{21}
$$
This follows from the divergence-free cofactor of a Hessian. The trial term is $`O(r)`$ with every fixed derivative. The first equation gives an interior $`C^{2,\gamma}`$ estimate on $`W'`$, using its known supremum bound. Differentiate the second once. Its principal matrix on each $`P_i`$ is $`B^{-1}`$, giving a uniform $`C^{3,\gamma}`$ bound on $`P`$ on smaller sets. Differentiating and repeating gives all fixed bounds. These classical interior Schauder estimates apply initially to classical functions by $`H^8`$ regularity, decreasing $`\gamma`$ if necessary. At later steps one can use difference quotients on smaller sets, using the previous estimates on their right sides before taking limits. For a fixed number of derivatives use a fixed finite sequence of nested annuli. On compact free sets use the same equations with $`Q=P=p`$, omitting the rescaling factors and the subtraction of one. No boundary estimate is used.

The bound (13) gives uniform $`H^2`$ bounds for $`e^{t/2}W`$ in §3 on $`t\ge1`$. Indeed the annular Hessian bound is exactly the weighted $`L^2`$ estimate on $`\mathcal H_A W`$. The lower derivatives can be bounded by radial Hardy as in §2 applied to $`u-\lambda R^A`$, now with weight $`h=5`$ for its value and $`h=4`$ for its first derivatives. This is legitimate by (3), which gives the corresponding integrability before the estimate. The same $`H^2`$ bounds hold on a finite initial strip by (3)–(4) and (8)–(9), with the pointwise Hessian bound in (3).

In fact $`e^{t/2}W`$ is bounded in $`H^j`$ for each fixed $`j`$. On each enlarged annulus in (21) subtract the model $`P_0=(C+\lambda)|y|^A`$. Its equation, using $`Q_0=1+r^A P_0`$, has error $`O(r^A)`$ in every fixed derivative since the model with $`Q_0=1`$ has zero free double divergence. The difference has a linear fourth-order equation given by integrating the linearization on the segment. It has smooth uniformly bounded coefficients with all fixed derivatives by the preceding estimates, and is uniformly elliptic up to sign by the positive definite form in [F15](F15-TrialInverse.md) §4, with both endpoint Hessians uniformly positive. The forcing is $`O(r)`$ with all fixed derivatives. Interior Sobolev estimates as in Note [A1](A1-Analytic.md) §5 on a smaller annulus bound each $`H^j`$ norm by a constant times the enlarged $`L^2`$ norm plus $`O(r)`$. Multiply by $`r^{-1/2}`$, square and sum over dyadic annuli, using bounded overlap. This proves the assertion. It gives uniform bounds in $`\mathcal X_8`$, as well as an $`O_*(R^{1/2})`$ error in the dimensionless Hessian of $`p`$.

It follows that the set of parameters $`\tau\in[0,1]`$ admitting a solution in (3) is closed. Take a weakly convergent subsequence in $`\mathcal X_8`$ and use compact convergence of free derivatives on each compact free set to pass to (7), with the bound in (3).

For openness the derivative at each such solution is an isomorphism $`\mathcal X_8\to\mathcal Y_4`$. For clarity, (5) gives existence and uniqueness in $`\mathcal E`$ for any right side in $`\mathcal Y_4`$ by Hilbert space representation. The free pairing on compact tests is $`J''(p)`$. The right sides act continuously by the end weights, and the quadratic forms are continuous on $`\mathcal E`$ by (6). Invariance allows general compact tests by averaging. Interior regularity gives $`H^8`$ on the core and in the unweighted energy normalization on the tails by summing interior estimates on enlarged strips, exactly as in Note [A1](A1-Analytic.md) §5. In that normalization the weak unknown has factor $`R^{A/2}`$. The cylinder operator is a nonzero constant times the polynomial operator in [F15](F15-TrialInverse.md) §4 plus coefficients $`O_*(R^{1/2})`$, since the trial and the solution have the indicated expansions. The right density carries weight $`11/4`$. Cut the unknown off at the start of the end. Use successively the full-cylinder inverses at weights $`0,1/2,1,3/2,2,5/2,11/4`$. At each step the image under the polynomial operator is in the old and new weighted $`H^4`$ spaces by the coefficient gain and compact commutators. As in [F15](F15-TrialInverse.md) §4 the only crossed mode is the simple invariant root $`9/4`$, giving the arbitrary common $`R^A`$ coefficient. For the final step this term contributes $`O(R^{9/4+1/2})`$ in the energy normalization **with the needed square integrability** because the coefficient error in the dimensionless Hessian is $`R^{1/2}H^j`$ for every fixed $`j`$, as proved above. Thus the remainder has the required $`R^5 H^8`$ form. This proves surjectivity. Injectivity follows from (5) by density, and the bounded inverse theorem applies. By the implicit function theorem and (20) the parameter set is relatively open. Here $`\|\cdot\|_*`$ is continuous on $`\mathcal X_8`$ by Sobolev embedding on core and strips.

The set contains zero, hence contains one. For the solution at one the pressure distribution $`-J'(p)`$ is supported on the eight poles with equal positive masses by §2 and (9) applied to $`p`$ itself. The free stress is integrable since it is of order $`1/R`$ near each pole. The stationarity argument of [F15](F15-TrialInverse.md) §5 therefore applies, using Note [C4](C4-GaugeEquation.md) C2 with its scalar normalization. The last part of the criterion follows from [F14](F14-PressureError.md) F3 and [F15](F15-TrialInverse.md) F1. This proves the asserted implication for arbitrary global maximizing pairs.

## 7. Inputs and remaining obligations

* Note [F15](F15-TrialInverse.md), §§1–5. Trial gauges, energy test, analytic free mapping, linear inversion and transfer at a root. The small-error criterion (6) there is **not** assumed here.
* Note [F14](F14-PressureError.md), F1–3 and §§2–6. Full comparison with target weights, end scope and error estimate.
* Note [D1](D1-Difference.md), (4), (6)–(9). Frozen radial stress and cylinder polynomial.
* Note [A1](A1-Analytic.md), §§2,5–6. Area charts and weighted spaces, regularity and inversion on the ends.
* Note [C4](C4-GaugeEquation.md), C2 (2), (4) and §5. Pressure converse at the exact root.
* Robert Haslhofer, [PDE II — Schauder estimates](https://www.math.toronto.edu/roberth/pde2/schauder_estimates.pdf), Theorem 0.1, p. 1, retrieved PDF. Classical interior estimates on uniformly elliptic balls with uniformly Hölder coefficients in (21).

The inequalities (5), (13), (16)–(18) and the neighborhood comparison still require certified bounds on one trial. Sampling a finite set of centers, target weights or directions without covering the remaining data does not suffice. The procedure only needs qualitative constants in the final compactness and openness arguments. It supplies no pair of distinct maximizers and no verified trial meeting all the tests.

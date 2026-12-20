# Note F19. Explicit tolerances for the four-cube trial

## 1. Statement

Keep the original four-cube $`[-1,1]^4`$, generalized affine area and zero volume term. Note [F16](F16-TrialContinuation.md) uses local biharmonic comparison to pass from a weak estimate to a pointwise Hessian bound. Here we change that step by projecting at all dyadic scales and summing the differences of the projections. This permits much larger variation of the coefficients on individual balls. We give one explicit set of sufficient tolerances in terms of just the trial, apart from the two comparison tests. No trial is asserted to meet these inequalities.

Use all the notation and hypotheses on the trial $`q`$ in Note [F16](F16-TrialContinuation.md) §1. In physical charts $`q(X)=q(n+X)`$, $`A=9/2,\ R=|X|,\ H=D^2q,\ \widehat H=R^{2-A}H,\ a=AC`$, with $`C`$ the trial leading coefficient. Use
$$
   d=10^{-3},\quad m=.006,\quad e=10^{-12},\quad R_0=.08,\quad
          \alpha=4/5,\quad \beta=1/5 .
$$
Decimals in tests are exact.

**F1.** In F16, with its same weak, end and comparison hypotheses, one may replace the local iteration (17)–(18) by the following uniform bounds in its §5, using (16) there:
$$
          M_0\le .07d,\qquad a_0\le .006,\qquad
                    a_1\le .23,\qquad b_2\le .012d.                      \tag{1}
$$
This change also works with the solution-only coercivity of F17. We prove it in §2. For example in [F16](F16-TrialContinuation.md) (17) the coefficient of $`E_j`$ is at least $`7/4`$ at $`\kappa=1/2`$. The new test uses exactly that radius ratio.

**F2.** Here are concrete conditions implying the end bound and (1). Require [F16](F16-TrialContinuation.md) (5) with $`m,e`$ above, allowing its coercivity part to be replaced by Note [F17](F17-RayCoercivity.md) (4) at solutions with $`\sigma_0=.1`$ and any $`0<b_*<A`$. That choice gives at least the stated $`m`$ by [F17](F17-RayCoercivity.md) (6). Keep the weak residual estimate, for example by the trial ray integral of [F16](F16-TrialContinuation.md) §2. In addition require
$$
 \begin{split}
 .36&\le a\le .365,\qquad |8M(C)-kJ(q)|\le 10^{-9},\\
 \|B_{\rm end}-I\|_{\rm op}&\le .75 R^{3/2},\qquad 0\le q-1\le .1 R^A
                                             &&(R\le R_0),\\
 \left\|e^{t/2}R^A b(q,B_{\rm end})r_q\right\|_{L^2(dt\,d\theta)}
             &\le2\cdot 10^{-10} &&(t=\log(R_0/R)\ge0).                 \tag{2}
 \end{split}
$$
Here $`M(C),J,k`$ are from [F16](F16-TrialContinuation.md) §2, $`B_{\rm end}`$ is its §3 matrix, the sphere in the last norm is the full two-sphere at one pole, and $`r_q`$ is the trial pressure error [F16](F16-TrialContinuation.md) (1). Exponentials use the usual base.

Use every center $`X_*`$ in its physical sector of [F16](F16-TrialContinuation.md) §5, including free boundaries, with $`r=|X_*|>0`$. Select the row containing $`r`$, using the upper endpoint $`r_+`$ and excluding the lower endpoint. Choose
$$
    T_*=\ell r^{A/2}H(X_*)^{-1/2},\qquad
    X=X_*+T_* z,\quad |z|\le1,\qquad
    \epsilon=\ell r^{A/2}/\sqrt{q(X_*)}.
$$
Test at the center
$$
       \lambda_{\min}(\widehat H_*)\ge h,\qquad
       q(X_*)^{3/2}(\det\widehat H_*)^{3/20}\le V_*,
       \qquad \det\widehat H_*\le .28\quad\text{in row 1 only} .          \tag{3}
$$
Here and below star subscripts mean evaluation at the center when applied to a field. In (3) the first two tests apply in every row. On its full ball in that chart require
$$
 \begin{split}
 \frac{|\nabla q|}{q}&\le G\sqrt h\,r_+^{A-1},\qquad
           \frac{q-1}{q}\le\omega,\qquad R^A |r_q|\le10^{-8},\\
 R^{(j/2-1)A}\left|D^j q[(H^{-1/2})^{\otimes j}]\right|&\le C_j
                                                         \quad (j=3,4).  \tag{4}
 \end{split}
$$
The tensor norm is Frobenius, with $`H^{-1/2}`$ applied in every slot. The last row uses $`1.75`$ as an upper bound on $`\sqrt3`$.

|row|$`r_+`$|$`\ell`$|$`h`$|$`C_3`$|$`C_4`$|$`G`$|$`\omega`$|$`V_*`$|
|---|---|---|---|---|---|---|---|---|
|1|.15|.008|.3|7|50|.8|.00003|.9|
|2|.55|.006|.3|7.5|60|1|.02|1.1|
|3|1|.003|.21|9|83|1.5|.15|1.3|
|4|1.34|.001|.08|15|222|2.4|.32|1.3|
|5|1.75|.0005|.029|32|1040|2.1|.45|1.3|

Then a stationary gauge exists in the neighborhood [F16](F16-TrialContinuation.md) (3). For uniqueness of the global maximizer one still needs the separate global comparison of [F16](F16-TrialContinuation.md) §1 at such a stationary root. For instance one can use [F14](F14-PressureError.md) (2) with the full indicated target constraints at all stationary jets in the neighborhood. In particular (2)–(4) here alone are insufficient as hypotheses of this criterion.

## 2. Dyadic projections

Use [F16](F16-TrialContinuation.md) §5 with $`\kappa=1/2,\ r_j=2^{-j}`$, and abbreviate root mean square on $`B_{r_j}`$ by $`\|\cdot\|_j`$. Divide the Hessian field $`J_0`$ there by $`d`$, calling the result $`J_*`$ in this section only. Write $`P_j`$ for its orthogonal projection onto componentwise biharmonic fields on the ball and $`c_j=\|J_*-P_j\|_j`$. Denote its root mean square deviation from its own mean by $`e_j`$, referring here to $`J_*`$. The clamped comparison of F16 after (19) gives
$$
           c_j\le \delta_j e_j+.012\,4^{-j},\qquad
                          \delta_j=.006+.23\,2^{-j} .                          \tag{5}
$$
Indeed use the mean of the unscaled field in the constant matrix term of [F16](F16-TrialContinuation.md) (16). The biharmonic projection minimizes the error against the constructed clamped correction. Thus $`\|P_0\|_0\le .07`$, $`c_0\le .07\delta_0+.012`$.

Each increment $`P_j-P_{j-1}`$, $`j\ge1`$, is biharmonic on the smaller ball and has norm there at most $`D c_{j-1}`$, $`D=2.83>2^{3/2}`$. Indeed it is the projection of the preceding remainder on that ball. For a biharmonic field on a ball, the norm of evaluation at the center against root mean square is $`5/2`$, by the constant spherical mode $`a+bR^2`$ in [F16](F16-TrialContinuation.md) §5. Its deviation on a concentric subball of radius ratio $`\eta\le1/2`$ is bounded by $`(7/2)\eta`$ times the original deviation as proved there. Consequently with $`K_0=1,\ K_i=(7/2)2^{-i}`$ for $`i\ge1`$,
$$
 e_j\le c_j+K_j(.07)+D\sum_{i<j}K_{j-i-1} c_i .
$$
The projection estimate is used just once on each increment. In particular
$$
          |J_*(0)|\le(5/2)\{.07+D\sum_{i\ge0}c_i\}                       \tag{6}
$$
when the series converges. Indeed the norms of the projections at the center converge to the norm of the continuous Hessian there by the evaluation bound applied after subtracting the constant $`J_*(0)`$.

For details of the numerical bound set $`u_0=.07(.236)+.012`$, $`v_1=(7/4)(.07)+D u_0`$ and iterate for $`j\ge1`$
$$
        u_j=\frac{\delta_j v_j+.012\,4^{-j}}{1-\delta_j},\qquad
        v_{j+1}=v_j/2+D\{u_j+(5/4)u_{j-1}\}.                             \tag{7}
$$
By the preceding convolution $`c_j\le u_j,\ e_j\le u_j+v_j`$ for $`j\ge1`$. Direct substitution through $`j=9`$ gives $`\sum_{i=0}^9 u_i<.103,\ u_9<.00016,\ v_{10}<.014`$. For all $`j\ge10`$, with $`s_j=.7^{j-10}`$,
$$
        v_j\le .014s_j,\qquad u_j\le .0001 s_j.
$$
Indeed $`\delta_j<.0063`$ for $`j\ge10`$, giving the second bound from the first. Substituting it and the preceding $`u`$ bound in the second relation (7) gives the next first bound, also at $`j=10`$ with $`u_9<.00016`$. Hence (6) is strictly below .92 and the deviations decay geometrically. These are precisely the uniform strict bound and Hölder input needed in [F16](F16-TrialContinuation.md) §6. This proves F1.

## 3. On the ends

For the F16 continuation take $`U_0=e/m=10^{-9}/6`$ in (8) there. [F16](F16-TrialContinuation.md) (9) yields $`|\lambda|/C\le\Lambda=10^{-10}`$. Indeed $`8M(C)>60`$, and for $`|x|\le .001`$ the magnitude of the derivative of $`(1+x)^{-2/5}`$ exceeds .39. These bounds use (2), and we use (8) at the solutions selected as in F16 or F17.

Use $`W,Z,\mathcal H_A`$ of [F16](F16-TrialContinuation.md) §3 and here denote $`B_{\rm end}`$ by $`B`$. For any field $`Y`$ put $`[Y]=\|e^{t/2}Y\|_2`$, and write
$$
 J_p=[R^p]=R_0^p\sqrt{4\pi/(2p-1)}\quad(p>1/2),\qquad
                   [W]\le (7/40)[Z].                                    \tag{8}
$$
For the last bound $`Z_{00}=(2/7)(A-\partial_t)(A-1-\partial_t)W`$ in the radial slot. After the weight is applied the two factors have constants $`5,4`$. On the half-line $`\|(\ell-\partial_t)f\|_2\ge\ell\|f\|_2`$ for $`H^1`$ data and $`\ell>0`$, by integration by parts with a favorable boundary term at zero. Use [F16](F16-TrialContinuation.md) (3) and apply this twice. In particular with $`\widetilde Q=q+u,\ x=\lambda/C`$,
$$
                  [u]\le .082\Lambda J_A+(7/40)a R_0^A[Z].
$$

Here are bounds for $`d_E,d_g,b_E,b_g`$ of [F16](F16-TrialContinuation.md) §3. Use
$$
  \rho_0=.75 R_0^{3/2},\quad
  \rho=(1+d)(1+\rho_0)-1,\quad
  N=(1-\rho)^{-1},\quad D=(1+\rho)^{3/5},\quad q_0=.1(1+d) R_0^A,
  \quad P=(7/40)a R_0^A .
$$
Then one may take
$$
\begin{split}
 d_E&=(1+q_0)^3 N^{13/5}-1+3\sqrt3 DN P,\\
 d_g&=15 a R_0^A D(\beta\sqrt3 N+4P),\\
 b_E&=\Lambda\left\{3\sqrt3 DN(.082)J_A
         +\sqrt3 DN^2\big[.3J_A+(2+3\sqrt3\beta)N\sqrt3(.75)J_{3/2}\big]\right\},\\
 b_g&=15a\Lambda D(3\beta N J_A+4(.082)J_{2A})+5a(2\cdot10^{-10}).          \tag{9}
\end{split}
$$

To verify this, use $`S,b,\mathcal L`$ of [F16](F16-TrialContinuation.md) §1. For a matrix $`M`$ between $`(1-\rho)I`$ and $`(1+\rho)I`$, and scalar $`1\le Q\le1+q_0`$,
$$
 \begin{split}
  -\partial_M S &=Q^{-3}F(M)\mathcal A\mathcal L\mathcal A,\qquad
               \mathcal A Y=M^{-1/2}Y M^{-1/2},\\
   \|\partial_M S+\mathcal L\|&\le(1+q_0)^3 N^{13/5}-1,\qquad
   \|\partial_M S\|\le DN^2,\qquad
   \|\partial_M^2 S\|\le D(2+3\sqrt3\beta) N^3 .
 \end{split}                                                            \tag{10}
$$
These are operator norms for the Frobenius metric. The first bound uses $`\|\mathcal A-I\|\le N-1,\ \|\mathcal L\|=1`$ and the upper bound $`(1+q_0)^3N^{3/5}`$ on both $`Q^{-3}F(M)`$ and its reciprocal. For the last, writing $`M^{-1}=L`$, the operator $`\mathcal A\mathcal L\mathcal A`$ maps $`Y`$ to $`LYL-\beta(L:Y)L`$. Differentiate with $`\dot L=-L\dot M L`$ and include the derivative of $`F`$, which contributes at most $`\sqrt3\beta DN^3`$. Also
$$
 |\partial_Q S|\le3\sqrt3 DN,\qquad \|\partial_M b\|\le\beta\sqrt3 DN,
                          \qquad |\partial_Q b|\le4D .
$$
These bounds apply on all the needed segments, since $`B+xI`$ and $`\widetilde B=B+xI+Z`$ lie in the stated matrix range by [F16](F16-TrialContinuation.md) (3), and both gauged values are in $`[1,1+q_0]`$.

In $`E_1`$ of [F16](F16-TrialContinuation.md) (10), first separate the $`Z`$ change at $`\widetilde Q`$ using (10), then the scalar change at $`B+xI`$ using (8). The remaining term is
$$
       S(q,B+xI)-S(q,B)-S(1,I+xI)+S(1,I).
$$
Integrate the difference of matrix derivatives on the two parallel segments. Use (10) between their matrices and $`\|\partial_Q\partial_M S\|\le3DN^2`$ for the scalar change. The increment $`xI`$ has norm at most $`\sqrt3\Lambda`$, and $`|B-I|\le\sqrt3(.75)R^{3/2}`$. These give $`b_E`$. For $`g_1`$ apply the bounds for $`b`$ to the changes $`Z+xI`$ and $`u`$, using (2) for the error. This gives (9).

In [F16](F16-TrialContinuation.md) (12) one may take
$$
 B_0=\frac{(1+\rho_0)U_0}
       {\sqrt{8R_0^A a^{3/5}(7/2)^{1/5}(1+.1R_0^A)^{-3}(1-\rho_0)^{3/5}}}
                  +\Lambda\sqrt{12\pi/A}.
$$
Substitution gives
$$
  B_0<2.17\cdot10^{-8},\quad d_E<.0484,\quad d_g<.000023,\quad
  b_E<4.2\cdot10^{-11},\quad b_g<3.66\cdot10^{-10}.
$$
In particular [F16](F16-TrialContinuation.md) (13) holds with
$$
                          L=1.4\cdot10^{-7}.                              \tag{11}
$$

## 4. Ball sizes and coefficients

Use $`Q,V,B,J_0`$ in the ball coordinates of [F16](F16-TrialContinuation.md) §5, in particular $`B=H_*^{-1/2} H H_*^{-1/2}`$, $`Q=q/q(X_*)`$, $`V=u/q(X_*)`$. Derivatives in §§4–5 below are in $`z`$ unless marked otherwise. For a row of the table set
$$
 \begin{split}
   s&=\ell/\sqrt h,\qquad \xi=\ell C_3/(1-s)^{A/2},\qquad
   l=(1-\xi/2)^2,\quad b_+=(1-\xi/2)^{-2},\\
   N_1&=\xi b_+^{3/2},\quad N_2=\ell^2 C_4 b_+^2/(1-s)^A,\qquad
   P=\ell G r_+^A,\qquad E=\ell^2 r_+^A .
 \end{split}                                                            \tag{12}
$$
We have $`1-s\le R/r\le1+s`$, and $`\epsilon^2\le E`$. The ball conditions on the singular values in F16 hold, since $`T_*/r=\ell\widehat H_*^{-1/2}`$ with a lower eigenvalue bound on $`\widehat H_*`$ and a finite upper bound by the trial hypotheses. We claim
$$
 \begin{split}
  lI\le B\le b_+I,\qquad \|B-I\|_{\rm op}\le(b_+-1)|z|,\qquad
            |\nabla B|\le N_1,\qquad |D^2 B|\le N_2,\\
  |\nabla Q|\le P Q,\quad e^{-P|z|}\le Q\le e^{P|z|},\qquad
  |V|\le d\omega Q,\quad |\nabla V|\le d P Q,\quad |J_0|\le d b_+ .
 \end{split}                                                            \tag{13}
$$
In fact (4) gives $`\left|B^{-1/2}(\partial_e B)B^{-1/2}\right|\le \xi\sqrt{\|B\|_{\rm op}}`$ for unit $`e`$, by congruence and the length of $`T_* e`$ in the local Hessian metric. Integrating from $`B(0)=I`$ along a radius gives $`\|B\|_{\rm op}\le (1-\xi |z|/2)^{-2}`$ by the scalar differential inequality $`y'\le\xi y^{3/2}`$. For a fixed unit vector $`f`$, integrate $`|\partial_e \log(f^t B f)|\le \xi/(1-\xi |z|/2)`$ along the same radius. Together these give
$$
             (1-\xi|z|/2)^2 I\le B\le(1-\xi|z|/2)^{-2}I .                \tag{14}
$$
This also gives the linear deviation bound by convexity of the upper expression. The two derivative estimates follow by the same multilinear scaling, using all three or four factors with operator norm at most $`\sqrt{b_+}`$ after normalizing. The gradient estimate is (4) and $`\|T_*\|_{\rm op}\le\ell r/\sqrt h`$. For $`V`$ use [F16](F16-TrialContinuation.md) (4) and $`|\partial_{X_i}u|\le d|\partial_{X_i}q|`$ by mirror integration in the full chart. For $`J_0`$ use the relative bound [F16](F16-TrialContinuation.md) (3).

Put $`v=d\omega,\ Y_0=d b_+`$. For the first estimate in [F16](F16-TrialContinuation.md) (16) one can use
$$
 \begin{split}
  A(t)&=\alpha^{-1}\left\{e^{3Pt}(1-v)^{-3}
                  (1-Y_0-(b_+-1)t)^{-13/5}-1\right\},\\
  a_0&=A(0),\qquad a_1=A(1)-A(0) .                                      \tag{15}
 \end{split}
$$
Indeed $`B+Y`$ is positive definite with deviation at most $`Y_0+(b_+-1)|z|`$ from $`I`$ for symmetric $`Y`$ with $`|Y|\le Y_0`$. The scalar $`Q+V`$ and its reciprocal are at most $`e^{P|z|}/(1-v)`$. Use the first estimate in (10), and the chord bound for the convex $`A(t)`$ on $`[0,1]`$.

In the global energy estimate of [F16](F16-TrialContinuation.md) §5, $`\sqrt{d\mu/dz}=\ell^{3/2}r^{A/2}q(X)^{-3/2}(\det\widehat H_*)^{-3/20}(\det B)^{1/10}`$ by the change of variables, since $`A=9/2`$. Thus with $`V_3=\sqrt{4\pi/3}`$ one can use
$$
          M_0=\frac{b_+ e^{3P/2} l^{-3/10}V_* U_0}
                            {V_3\ell^{3/2} r^{A/2}} .                      \tag{16}
$$
In row 1 for $`r<.06`$ the ball stays in the end. Use instead, by [F16](F16-TrialContinuation.md) (15) and (11),
$$
         M_0=\frac{b_+}{1-\rho_0}
           \left\{\frac{L\sqrt{.06/R_0}\,(1+s)^2(.28)^{1/4}}
                             {V_3\ell^{3/2}}+\sqrt3\,\Lambda\right\}.       \tag{17}
$$
Here $`e^{-t}R^3=R^4/R_0`$ in F16's end coordinate and $`\det T_*=\ell^3r^3/\sqrt{\det\widehat H_*}`$.

## 5. The scalar term on a ball

It remains to check the second estimate of [F16](F16-TrialContinuation.md) (16). We give details to account for the differentiation with a constant symmetric $`Y`$, $`|Y|\le Y_0`$. In these paragraphs use
$$
 \begin{split}
 D&=b_++Y_0,\quad N=(l-Y_0)^{-1},\quad Q_m=e^{-P}(1-v),\quad F_*=D^{3/5}Q_m^{-3},\\
 j_*&=v/(1-v),\quad p_*=(1+d)P/(1-v),\quad p_1=d P/(1-v)+j_*p_*,\\
 T&=3p_*+\alpha\sqrt3 N N_1,\qquad
 W=3E\sqrt3 D/Q_m+3p_*^2+\alpha(N^2N_1^2+\sqrt3 N N_2)+T^2 .
 \end{split}
$$
For $`0\le\eta\le1`$ set $`U=Q+\eta V,\ M=B+\eta Y,\ P_i'=\partial_i\log U`$. The cofactor of $`M`$ is divergence free, since $`M`$ is a Hessian plus a constant. Hence
$$
 \begin{split}
  \operatorname{div}\operatorname{div}S(U,M)&= S(U,M):W_\eta,\\
  W_\eta&=-3\epsilon^2(B+\eta J_0)/U +3P'P'{}^t+\alpha D'
                                      +(3P'+\alpha t')(3P'+\alpha t')^t,\\
  t'_i&=\operatorname{tr}(M^{-1}B_i),\\
  D'_{ij}&=\operatorname{tr}(M^{-1}B_iM^{-1}B_j)-\operatorname{tr}(M^{-1}B_{ij}) ,
 \end{split}                                                            \tag{18}
$$
by differentiating $`U^{-3}(\det M)^{-\alpha}`$ twice and dividing by itself. Subscripts on $`B`$ indicate $`z`$-derivatives. Write dots for derivatives in $`\eta`$. From (13), $`|P'|\le p_*,\ |\dot P'|\le p_1,\ |V|/U\le j_*`$. Directly
$$
 \begin{split}
 |t'|&\le\sqrt3 NN_1,\quad |\dot t'|\le N^2N_1 |Y|,\\
 |D'|&\le N^2N_1^2+\sqrt3 NN_2,\qquad
 |\dot D'|\le(2N^3 N_1^2+N^2 N_2)|Y|.
 \end{split}
$$
Indeed $`|\partial_\eta M^{-1}|\le N^2 |Y|`$ and each tensor contraction uses the Frobenius bound. Thus $`|W_\eta|\le W`$ and
$$
     |\dot W_\eta|\le
           3E(Y_0+\sqrt3 D j_*)/Q_m+(6p_*+6T)p_1
             +\alpha(2N^3 N_1^2+N^2N_2+2T N^2N_1)Y_0=:W_1.
$$
Using (10)'s derivative formula, $`|S(U,M)|\le\sqrt3 F_*N,\ |\dot S|\le F_*(N^2 Y_0+3\sqrt3 N j_*)`$. For the difference of $`b`$'s in $`g_2`$, use $`B+\eta J_0`$ in place of $`M`$ and bound its derivative along this segment by $`F_*(\beta\sqrt3 N Y_0+4j_*)/Q_m`$. Finally $`\epsilon^2 |r_q|\le\ell^2(1-s)^{-A}10^{-8}`$ by (4). It follows by integrating the derivatives from zero to one in (18), and noting that $`\mathcal L Y`$ has zero double divergence, that one may take
$$
 b_2=\frac{F_*}{\pi^2\alpha}\left\{
   (N^2 Y_0+3\sqrt3 N j_*)W+\sqrt3 N W_1
     +\frac{15E(\beta\sqrt3 N Y_0+4j_*)+5\ell^2(1-s)^{-A}10^{-8}}{Q_m}
                              \right\}.                                  \tag{19}
$$

## 6. Arithmetic and scope of the criterion

The following upper bounds result from (12), (15)–(17), (19), using $`r=.06`$ in (16) for row 1 and the lower endpoint in the other rows, and taking the larger of (16) and (17) for row 1.

|row|$`M_0/d`$|$`a_0`$|$`a_1`$|$`b_2/d`$|
|---|---|---|---|---|
|1|.067|.0035|.223|.0085|
|2|.015|.0035|.174|.0052|
|3|.0026|.0040|.116|.0029|
|4|.0035|.0046|.089|.0026|
|5|.0052|.0051|.110|.0050|

For reproducibility, the following rules suffice to check both tables of estimates in §§3–6 by rational arithmetic.

* Use $`3.14<\pi<22/7`$ and for nonnegative $`x<1`$ use $`e^x\le1/(1-x),\ e^{-x}\ge1-x`$. In §3 use $`a=.36`$ in the denominator of $`B_0`$ and the upper bound .365 elsewhere.
* For every needed upper bound on a positive radical $`x^{m/n}`$ use the least $`j/10^{14}`$ with $`j^n\ge10^{14n}x^m`$ for integer $`m`$, positive integer $`n`$, positive rational $`x`$. Combine products and sums exactly between the indicated radicals. For $`B_0`$ take each inverse square root factor separately. For (12) substitute upper $`s,\xi`$ in $`l,b_+`$. In (15) bound $`a_1`$ from above using
$$
  \frac{(1-v)^{-3}}{\alpha}
       \left\{\frac{(2-b_+-Y_0)^{-13/5}}{1-3P}-(1-Y_0)^{-2}\right\},
$$
increasing in the upper inputs. Use $`Q_m\ge(1-P)(1-v)`$ in §5. In (16) use the upper factors $`1/(1-3P/2),\ l^{-3/10},\ \sqrt{3/(4\cdot3.14)},\ \ell^{-3/2},\ r^{-9/4}`$ for the corresponding exponential, $`l`$ power and reciprocal denominator.

Thus (1) holds. This completes the verification of F2 by F1, F16 and F17. The chosen numbers are sufficient tolerances. The hypotheses on the trial include uniform tests of derivatives on entire balls, of the pressure and of the weak error, as well as an energy comparison. Neither sampled derivatives nor a small residual alone proves these hypotheses. Forcing all global maximizers to coincide still requires the separate comparison with rival data.

## 7. Inputs

* Note [F16](F16-TrialContinuation.md) §§1–6. Trial and solution spaces, weak and end estimates, local projection and continuation.
* Note [F17](F17-RayCoercivity.md) §§1–3. Option to impose the derivative comparison only at solutions, with its remaining hypotheses.
* Note [F14](F14-PressureError.md) §§1–3 and §6. Global comparison and transfer at a stationary reference.

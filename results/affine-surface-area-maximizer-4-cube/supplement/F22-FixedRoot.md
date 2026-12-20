# Note F22. A certified stationary body in the original four-cube

## 1. Statement

Consider the generalized affine area of compact convex subsets of $`K=[-1,1]^4`$, with zero volume coefficient. Take exactly the trial $`q`$ in Note [F20](F20-AxisEnd.md) §2 and §8. Use Note [F16](F16-TrialContinuation.md) §§1–3, in particular its physical charts, $`N,\|\cdot\|_*`$ and the signed-permutation invariant class
$$
  \mathcal B=\{p=q+u:u\in\mathcal X_8,\ \|u\|_*\le d\},\qquad d=.001 .
$$
Thus $`\|\cdot\|_*`$ is the sup of the Frobenius norm of the relative physical Hessian, with the **trial** metric. Centers of the eight charts are the signed coordinate axes.

**F1.** The area functional on this class satisfies
$$
               -J''(p)[\psi,\psi]\ \ge\ .006\, N(\psi)^2                 \tag{1}
$$
for every $`p\in\mathcal B`$ and all invariant free tests, hence also for the invariant energy space. No pressure equation on $`p`$ is required.

**F2.** There is exactly one body stationary in the sense of Note [J1](J1-Stationary.md) (1) with gauge in $`\mathcal B`$. Writing its gauge as $`p_*`$, we have
$$
 \begin{split}
   N(p_*-q)&\le 1.287\cdot10^{-10},\\
   0\le J(p_*)-J(q)&\le 5\cdot10^{-23},\\
   J(p_*)-J(p)&\ge .003\, N(p-p_*)^2\qquad(p\in\mathcal B).
 \end{split}                                                             \tag{2}
$$
This body has zero positive index and zero nullity on the full fixed-wall energy space. It is a strict local maximum in Hausdorff distance among **all** compact convex subsets of the cube. No explicit Hausdorff radius is asserted. For use in the global test, the leading coefficient $`C_*`$ of $`p_*`$ also satisfies
$$
 J_0^{\rm mass}=\frac{32\pi}{7}\left(\frac{\sqrt{7/2}}{AC}\right)^{2/5},
 \qquad |J(p_*)-J_0^{\rm mass}|<2.03\cdot10^{-10},\qquad
                  |C_*/C-1|<2.1\cdot10^{-11}.                            \tag{2a}
$$

In particular any stationary competitor distinct from this one, including a distinct global maximizer if there is one, must violate the stated relative Hessian bound. The missing global comparison can be tested at this specific stationary root. Neither global optimality nor global uniqueness follows from (1)–(2).

Here is the structure of the proof. A change of radial curves gives a sufficiently small upper estimate for the cost of the test value in terms of its derivative. We prove one pointwise matrix inequality at the fixed trial. In the integrated estimate it controls the test value more strongly than the gradient. This allows transfer to the whole neighborhood by direct perturbation in the area Hessian, without testing moving jets.

## 2. Pointwise test and integration

Use $`A=9/2,\ \lambda=9/4,\ \alpha=4/5,\ \beta=1/5,\ k=12/5,\ a=1/5,\ \delta=2/25`$. Write $`a_q=AC`$ for the leading trial parameter in F20. Take the positive physical sector with coordinate zero set to one and $`X_i\in(0,1)`$ for $`i=1,2,3`$. Other sectors and octants follow by symmetry. Use F20, F21 notation $`R=|X|,\ \theta=X/R,\ s=\rho^2,\ n_i=\sqrt{z_i},\ y_i=s z_i,\ P=s^\lambda,\ X_i=\sqrt{s}\,n_i\sqrt{L_i}/\sqrt{1-P}`$. In this paper $`P`$ is a scalar. Denote the covariance of weights in F17 by $`P_w`$. Write $`H=D^2_X q,\ \widehat H=R^{2-A}H,\ f=(\det\widehat H)^{1/5}`$.

Keep $`n`$ fixed on each radial curve. Then $`0<s<s_*=(1+\max z_i)^{-1}\le3/4`$. By [F20](F20-AxisEnd.md) (7) and [F21](F21-TrialCheck.md) §3,
$$
 \begin{split}
  d\mu_q&=s^\lambda h(s,n)\,d\log s\,dn,\quad
      h=\tfrac12 q^{-3} f U_0^{A-3}\det J_0,\\
  h&=\tfrac12 g^{-3}\mathfrak D^{1/5}(\bar a\lambda^3)^{3/5}
             (1-P)^{-3/10}\prod_i(1-y_i)^{3/4}/\sqrt{\prod_i L_i},\\
  v_i&=\partial_{\log s}\log X_i=
         \tfrac12(\eta_i^{-1}+\lambda P/(1-P)).
 \end{split}                                                             \tag{3}
$$
Here $`dn`$ is sphere area, $`U_0=R/\rho,\ J_0=dX/d(\sqrt{y_i})_i`$. Use $`g,\bar a,\mathfrak D,\eta_i`$ from [F21](F21-TrialCheck.md) §§2–3. The velocity formula follows from $`F_i/F_i'=\sqrt{y_i}\eta_i`$.

Use [F17](F17-RayCoercivity.md) (3) at **$`q`$**, the solution for parameter zero in that paper. Take its $`\mathcal Q`$, the second derivative of [F14](F14-PressureError.md) (5) at equality in independent weight and inverse Hessian changes $`\dot w,\dot L`$. Write $`H_1=-V\dot w'`$ for the vector called $`H`$ in [F17](F17-RayCoercivity.md) (3), where $`V=U+aP_w^{-1},\ L=V^{-1},\ U^{-1}=P_w+\operatorname{diag}(X)H\operatorname{diag}(X)/q`$. Put
$$
  \Gamma=H_1^t U^{-1}(U^{-1}-P_w)^{-1}U^{-1} H_1,\qquad
  B=(v^t U^{-1}H_1/P)^2,\qquad D=H_1^t(U^{-1}-L)H_1 .
$$
The following pointwise tests are proved in §§4–6:
$$
          3/2\le h\le5/2,\qquad
          \mathcal Q\ \ge\ .135\,(\Gamma+B/8)
                     \qquad\text{for all }\dot w,\dot L.                 \tag{4}
$$
This uses a different $`B`$ from F17, with a different factor. In the forced-equation calculation of [F17](F17-RayCoercivity.md) §2 at parameter zero, put $`\zeta=\psi/q`$. For the changes induced by $`\psi`$, $`\Gamma=q(\nabla\zeta)^tH^{-1}\nabla\zeta`$, $`0\le D\le\Gamma`$, and $`B=(\partial_{\log s}\zeta/P)^2`$ by the logarithmic gradient identity there. For the upper bound on $`D`$ use $`0<U^{-1}-P_w\le U^{-1}`$.

For a test zero near the pole apply Cauchy–Schwarz on the curve:
$$
 \zeta(t)^2\le\frac{t^\lambda}{\lambda}
        \int_0^t s^{-\lambda}|\partial_{\log s}\zeta|^2\,d\log s .
$$
Integrating in $`t`$ by (3), interchanging the integrals and using (4) gives
$$
  \int\zeta^2 d\mu_q\le
   \frac{5(3/4)^{2\lambda}}{3\cdot2\lambda^2}\int B\,d\mu_q
                                \le .05\int B\,d\mu_q .                  \tag{5}
$$
Indeed the integral of $`t^{2\lambda}h(t,n)`$ in $`d\log t`$ from $`s`$ to $`s_*`$ is at most $`(5/2)s_*^{2\lambda}/(2\lambda)`$. This choice of exponent leaves a finite nonzero bound at $`s=0`$ in the normalized test (4).

Define
$$
 \begin{split}
 Z&=\int\zeta^2d\mu_q,\quad G=\int\Gamma d\mu_q,\qquad
 T_q=\int\{\beta |D_q\psi|^2-\beta^2(\operatorname{tr} D_q\psi)^2\}\,d\mu_q,
 \quad E_q=-J''(q)[\psi,\psi].
 \end{split}
$$
In all integrals on the full sphere the eight sectors are counted once. The two identities [F17](F17-RayCoercivity.md) (7) and (8) at $`q`$ are
$$
 E_q=\int\{\mathcal Q-r_q[(1+k)\zeta^2+D]\}\,d\mu_q
    = T_q-1.2(G+Z)-3\int r_q\zeta^2\,d\mu_q .                             \tag{6}
$$
Since $`.135/(8\cdot.05)>.30`$, (4)–(6) imply
$$
             T_q\ge 1.335 G+1.50 Z-.00061 N(\psi)^2 .                   \tag{7}
$$
We give the pressure error details next. Strict numerical estimates with a factor $`N^2`$ refer to $`N>0`$, with equality allowed for the zero test.

Use the F19 center tests verified in F21, in particular $`\widehat H\ge .029 I,\ f\le 1.3^{4/3} q^{-2}<1.42`$, and
$$
 \sup\|\widehat H\|_{\rm op} q^{3/2}/\sqrt f
       \le 1.3^6/.029^2<5800.
$$
For the last inequality bound the largest eigenvalue by the determinant divided by the product of the other two. By [F21](F21-TrialCheck.md) §3 the same supremum using $`\theta^t\widehat H\theta`$ in the numerator is at most $`3.021`$. With $`d\omega=d\log R\,d\theta,\ N=N(\psi)`$, radial Hardy as in [F21](F21-TrialCheck.md) §3 gives
$$
       \|R^{-A/2}\psi\|_2\le1.08 N,\qquad
       \|R^{1-A/2}\nabla\psi\|_2\le106 N
               \quad\text{in } L^2(d\omega).
$$
For the second, apply the first step of Hardy to the physical gradient and use
$$
 |D_X^2\psi\,\theta|^2\le
 R^{2A-4}\|\widehat H\|_{\rm op}(\theta^t\widehat H\theta)|D_q\psi|^2,
 \qquad (4/5)^2\cdot5800\cdot3.021<106^2 .
$$
Moreover $`R|\nabla\log q|\le3`$, since $`q\ge1`$ and every coordinate derivative has magnitude at most one by the unit intercepts. Use $`R^A |r_q|\le10^{-9}`$ by [F20](F20-AxisEnd.md) (2) and [F21](F21-TrialCheck.md) §2, including $`s>S`$. Since $`d\mu_q=q^{-3} f R^A d\omega,\ R\le\sqrt3`$, we get
$$
 \begin{split}
 \int |r_q|\zeta^2\,d\mu_q
     &\le10^{-9}\cdot1.42\cdot3^{A/2}(1.08)^2 N^2<3\cdot10^{-8}N^2,\\
 \int |r_q|\Gamma\,d\mu_q
     &\le10^{-9}(1.42/.029)(106+3\cdot1.08)^2N^2
                                                     <.00060N^2 .
 \end{split}                                                             \tag{8}
$$
In the second line use $`q\nabla\zeta=\nabla\psi-\psi\nabla\log q`$. This suffices for (7), with the coefficient $`3-(1+k)=-.4`$ from (6).

## 3. Transfer to every gauge in the enclosure

Take $`p=q+u\in\mathcal B`$. Write $`Y=D_q\psi,\ B=I+D_q u,\ \ell=d\mu_p/d\mu_q`$ in this section. Then $`1-d\le p/q\le1+d`$ and $`(1-d)I\le B\le(1+d)I`$. By [F16](F16-TrialContinuation.md) (1)–(4)
$$
 \ell_-\le\ell\le\ell_+,\qquad
 \ell_-=(1+d)^{-3}(1-d)^{3/5}>.9964,\qquad
 \ell_+=(1-d)^{-3}(1+d)^{3/5}<1.0037 .
$$
The Hessian $`D_p\psi`$ is orthogonally congruent to $`B^{-1/2}YB^{-1/2}`$. The norm with square $`\beta |Y|^2-\beta^2(\operatorname{tr}Y)^2`$ is between $`\sqrt{.08}|Y|`$ and $`\sqrt{.2}|Y|`$. After diagonalizing $`B`$, the Frobenius change from $`Y`$ to $`B^{-1/2}YB^{-1/2}`$ is at most $`d|Y|/(1-d)`$. Thus with notation as in (6),
$$
         T_p\ge\ell_-(1-\sqrt{2.5}\,d/(1-d))^2 T_q\ge .993 T_q .
$$

For the remaining terms use [F16](F16-TrialContinuation.md) (6) directly. The eigenvalues of $`\ell(q/p)B^{-1}`$, and also $`\ell(q/p)^2`$, are in $`[1-.0057,1+.0057]`$, since the lower and upper bounds are $`\ell_-/(1+d)^2,\ell_+/(1-d)^2`$. Use the exact endpoints here, in particular $`(1+d)^3<(1.0057)^5(1-d)^{25}`$. Hence
$$
 \begin{split}
 E_p&\ge E_q-.007 T_q-.012\,N\sqrt Z-.0684 Z\\
    &\ge .993 T_q-1.2G-1.3484 Z-(.00045+10^{-7})N^2 .
 \end{split}
$$
Indeed the change in the mixed term is bounded by $`6\beta\sqrt3\cdot.0057\,N\sqrt Z`$, using $`\operatorname{tr}D_p\psi=\operatorname{tr}(B^{-1}Y)`$. Use $`.012 N\sqrt Z\le .08 Z+.00045 N^2`$, then (6) and (8). Now $`1.2<.9\cdot1.335,\ 1.3484<.9\cdot1.50`$, so (7) gives
$$
 E_p\ge \big(.093\cdot.08-.9\cdot.00061-.00045-10^{-7}\big)N^2
                                                     >.006N^2              \tag{9}
$$
for $`N>0`$. The left hand form extends continuously by [F16](F16-TrialContinuation.md) (6), by the trial energy bounds and by metric and density comparison. Thus F1 follows by density.

By [F21](F21-TrialCheck.md) F1–3 we now have all the hypotheses of [F19](F19-TrialTolerances.md) F2, with (1) for the first part of [F16](F16-TrialContinuation.md) (5). This gives a stationary gauge $`p_*\in\mathcal B`$, with stationarity among all competitors as in [F16](F16-TrialContinuation.md) §6. Apply (1) along straight segments in this convex class. Its differences lie in the invariant energy space. Along such segments differentiation of the area twice is valid by domination, since both the Hessian increments in the trial metric and the relative gauge increments are bounded, and the density is dominated by $`\ell_+ d\mu_q`$. The segments are feasible by [F16](F16-TrialContinuation.md) (3)–(4). The first derivative from $`p_*`$ toward any other member is nonpositive by stationarity, since the Hausdorff displacement is at most a constant times the parameter by the gauge bounds. This gives the last line of (2) and rules out any other stationary body there by interchanging endpoints.

For the first line take the difference of the endpoint first derivatives in the direction $`p_*-q`$ and use (1) and the weak bound in F21. The first derivative at $`q`$ is the free pairing by the zero values at the poles or by cutoff as in [F16](F16-TrialContinuation.md) §2. Thus $`N(p_*-q)\le (7.72\cdot10^{-13})/.006`$. The same initial derivative bound and (1) give $`J(p_*)-J(q)\le(7.72\cdot10^{-13})^2/(2\cdot.006)`$, proving the middle line. For (2a), $`J_0^{\rm mass}=8M(C)/k>25`$ by [F16](F16-TrialContinuation.md) §2 and [F21](F21-TrialCheck.md) (1), with $`M(C)`$ the size of one point mass. The scalar discrepancy in [F21](F21-TrialCheck.md) (1), divided by $`k`$, together with (2) proves the stated area bound. Note [J1](J1-Stationary.md) J2 gives $`C_*/C=(J(p_*)/J_0^{\rm mass})^{-5/2}`$. On $`[.999,1.001]`$ the absolute derivative of this power is at most $`2.51`$.

The full nonnegative spectral space at $`p_*`$ is invariant pointwise under the symmetry group by Note [J2](J2-Critical.md) J1. The energy norms in that statement and here are equivalent by the positive free Hessians and common power at the eight axes, as in [F16](F16-TrialContinuation.md) §2. Since (1) excludes every nonzero nonnegative direction in the invariant subspace, both index and nullity vanish. Note [J2](J2-Critical.md) J2 with zero moments now gives the asserted strict local maximality for arbitrary compact convex competitors. Finally every stationary gauge differs from $`q`$ by a member of $`\mathcal X_8`$ by Note [J1](J1-Stationary.md) J1–2 and [F20](F20-AxisEnd.md) F1. Indeed after removing the leading term its remainder divided by $`R^5`$ and its cylinder derivatives are $`O(R^{1/2})`$. Thus every other stationary gauge must have $`\|p-q\|_*>.001`$. This proves F2 subject to (4).

## 4. Evaluation of the pointwise test

We give details to identify the precise algebraic calculation. The trial has [F21](F21-TrialCheck.md) (14) tensors. Put $`t_i=f_{(i)}`$ there, and use the velocity $`v_i`$ of (3) above. Define
$$
 \begin{split}
 W_i&=\eta_i t_i/g,\quad \omega=\sum z_i W_i,\quad
 w_i=P z_i W_i\ (i=1,2,3),\quad w_0=1-P\omega,\quad d_i=n_i W_i,\\
 M&=\operatorname{diag}(W)-Pdd^t,\qquad
 R_1=\operatorname{diag}(\eta)T^{(2)}\operatorname{diag}(\eta)/g .
 \end{split}
$$
These weights equal $`X_i q_i/q`$ with the omitted weight $`w_0`$ supplied by homogeneity. Applying congruence by $`\operatorname{diag}(1/(\sqrt P\, n_i))`$ to $`P_w`$ and $`U^{-1}-P_w`$ gives $`M,R_1`$ respectively, by [F21](F21-TrialCheck.md) (14). Thus the ratio variables $`r_i=\dot w_i/w_i`$ and the congruent image $`E`$ of $`\dot L`$ range over $`\mathbb R^3`$ and symmetric matrices. Under that same fixed congruence put
$$
 \begin{split}
 D_1&=\operatorname{diag}(W_i r_i)-P\{d b^t+b d^t\},\quad
      b=\operatorname{diag}(d) r,\qquad
 J_1=(1+a)I+a R_1 M^{-1},\\
 \Gamma&=P(J_1 b)^t R_1^{-1}J_1 b,\qquad
 B=\big((n_i v_i)_i^t J_1 b\big)^2 .                                     \tag{10}
 \end{split}
$$
In fact $`D_1`$ is the image of $`\dot P_w`$, and $`U^{-1}H_1=-(I+a U^{-1}P_w^{-1})\dot w'`$. These identities give (10).

Write
$$
 \begin{split}
 G_1&=M^{-1}=\operatorname{diag}(1/W_i)+(P/w_0)nn^t,\\
 V_1&=(1+a)G_1+aG_1R_1G_1,\qquad V_2=aG_1+(1+a)R_1^{-1},\\
 L_1&=(M-V_1^{-1})/a,\quad
 Q=\alpha V_1-\beta V_2-(\alpha+3a/5)G_1,\qquad
 Q'= -a\alpha V_1+(1+a)\beta V_2 .
 \end{split}
$$
The image of $`L`$ is $`L_1=M((1+a)M+aR_1)^{-1}(M+R_1)`$. Hence $`V_1,V_2`$ are the inverses of $`M-a L_1,(1+a)L_1-M`$ respectively.

For the F14 correction denote $`A_l/\widehat\Phi`$ by $`A_l'`$, the normalized exponentials by $`\xi_l`$, and $`K''(1)=\theta_0=(152/875)(19/21)`$. Use $`l=0,1,2,3`$ for the four labels. With $`b_l^*=((4\delta+\kappa+2)\xi_l-\delta-2)/(7/10),\ \kappa=3/19`$, put
$$
 \begin{split}
 t_0'&=\sum z_i W_i r_i/\omega,\quad
       D_0'(C)=n^t C n/\omega,\\
 t_i'&=-w_i r_i/(1-w_i),\quad
       D_i'(C)=P z_i C_{ii}/(1-w_i)\quad(1\le i\le3).
 \end{split}
$$
For $`S_V(T)=\operatorname{tr}(VTVT)`$, the form in (4) is
$$
 \begin{split}
 \mathcal Q={}&
 \alpha S_{V_1}(D_1-aE)+\beta S_{V_2}((1+a)E-D_1)
       -(\alpha+3a/5) S_{G_1}(D_1)\\
 &-(Q:D_1+Q':E)^2+2P\,b^t(Q-kQ')b\\
 &+\theta_0\sum_{l=0}^3 A_l'\left\{(t_l')^2
       [b_l^*+k(w_l-1/4)-2D_l'(L_1)]+2t_l'D_l'(E)\right\}.              \tag{11}
 \end{split}
$$
This follows either by log determinant differentiation or by congruence in [F17](F17-RayCoercivity.md) §4 before minimization. In the correction use $`\dot d_l=t_l'`$ and $`D_l'(E)`$ for the diagonal variation divided by $`1-w_l`$ from [F14](F14-PressureError.md) (5). All matrices paired with $`E`$ here include both symmetric off-diagonal entries.

Here are formulas for the correction coefficients. With $`\kappa=3/19`$ put
$$
 \begin{split}
 N_i&=(L_i/(1-P))^{5/7}(W_i/w_0)^{2/7},\quad
 N_0=\sum_i z_i N_i,\quad t=s^{19/14},\quad v_0=1+t N_0,\\
 \xi_0&=1/v_0,\qquad \xi_i=t z_i N_i/v_0 .
 \end{split}
$$
Indeed $`\xi_i/\xi_0=X_i^{10/7}(w_i/w_0)^{2/7}`$ as in [F17](F17-RayCoercivity.md) §1. Put $`\varphi(y)=y^\beta(1-y)^\alpha,\ c_*=\varphi(7/19)\varphi(1/7)^2 a_q^{12/95}`$, the [F15](F15-TrialInverse.md) (14) normalization. Then
$$
 \begin{split}
 \mathcal F&=\frac{a^{3/5}(1+a)^{12/5}(\det R_1)^{1/5}(\det M)^{4/5}}
                       {\det((1+a)M+aR_1)},\\
 A_0'&=\frac{c_*}{\mathcal F}
      \left(\frac{\prod_i(N_i/W_i)}{w_0}\right)^\delta
                N_0^\kappa v_0^{-(4\delta+\kappa+2)},\\
 A_i'&=A_0' s^{5/2}(z_i N_i)^2
                  \left(\frac{1+t(N_0-z_i N_i)}{N_0}\right)^\kappa .
 \end{split}                                                             \tag{12}
$$
To see the first line take the generalized eigenvalues $`\eta`$ of $`R_1`$ relative to $`M`$. F14's $`\Pi`$ has eigenvalues $`a\eta/(1+a+a\eta)`$, so $`\mathcal F=\mathfrak f(\Pi)`$. Now substitute into [F14](F14-PressureError.md) (5) with $`\widehat\Phi=(\prod_l w_l)^\delta\mathcal F`$. The powers of $`s`$ in $`A_0'`$ cancel. In the last line $`t^{2-\kappa}=s^{5/2}`$.

## 5. The small end

We prove (4) for $`0<s\le S=2^{-24}`$ by comparison to its limit. In (3) use $`3.3<\det J_0<3.5`$, $`1.49<U_0<1.51,\ 1\le q\le1.001,\ .15<\det\widehat H<.18`$, by [F20](F20-AxisEnd.md) §§5–6. These give the density bounds in (4).

Write $`m_0=a_q\lambda^{9/4}\in(2.23,2.24)`$, $`\epsilon=10^{-5}`$. In this section scale $`M,R_1,L_1,D_1,E,W_i,\omega,d,b`$ by division by $`m_0`$ and $`G_1,V_1,V_2,Q,Q'`$ by multiplication by $`m_0`$, indicating these scaled quantities with a tilde. This leaves the trace and square terms in (11) unchanged, while its term $`2P b^t(Q-kQ')b`$ gains a factor $`m_0`$ when expressed in tildes. Put $`x=|r|,\ y=|\widetilde E|`$, using Euclidean and Frobenius norms. At the limit use the data
$$
 \widetilde M^0=I,\quad R^0=I+\tfrac52 nn^t,\quad
 D^0=\operatorname{diag}(r),\quad e=n^tD^0n,
 \quad \widetilde W_i^0=1,\quad \widetilde\omega^0=1 .
$$
Thus $`\widetilde V_1^0,\widetilde V_2^0`$ have entries $`19/10,19/35`$ on the radial line $`n`$, and both have transverse entries $`7/5`$. Define $`\mathcal Q_0`$ by using these limit data in (11) in scaled variables, dropping the term with factor $`2P`$, and using just the limiting correction
$$
                  \theta_0\{-l_r e^2+2e\, n^t\widetilde E n\},
                  \qquad l_r=45/19.
$$
Indeed $`A_0'\to1,\ A_i'\to0`$ for $`1\le i\le3`$, $`b_0^*+3k/4\to l_r,\ D_0'(L_1)\to l_r`$. In (12) substitute $`N_i\to\lambda^{5/7}m_0^{2/7}`$; the powers of $`a_q,\lambda`$ cancel at the limit.

Here are explicit perturbation bounds for all angles. Use operator norm for coefficients, except when stated otherwise. We claim
$$
 \begin{split}
 |\mathcal Q-\mathcal Q_0|&\le 55\epsilon(x+y)^2,\qquad
 \Gamma\le10^{-12}x^2,\qquad B\le5e^2+10^{-5}x^2 .                      \tag{13}
 \end{split}
$$
For details, $`P\le2^{-54},\ t<2^{-32},\ 1-10^{-7}\le L_i/\lambda\le1,\ 1\le\eta_i\le1+10^{-7}`$. Also $`1\le q\le1+10^{-12}`$ by F20. From [F20](F20-AxisEnd.md) (10), undoing the two radial factors in $`B_{\rm end}-I`$,
$$
 \|\widehat H/a_q-I-\tfrac52\theta\theta^t\|_{\rm op}\le 7.7\cdot10^{-6}.
$$
Integrating the diagonal difference from the mirror $`X_i=0`$ at fixed other coordinates gives $`|q_i/(a_q R^{5/2} X_i)-1|\le7.7\cdot10^{-6}`$, since $`s`$ is nondecreasing in each absolute coordinate by the equation of [F20](F20-AxisEnd.md) §2. Use
$$
 \begin{split}
 \widetilde W_i&=\frac{q_i}{a_q R^{5/2} X_i}
       \frac{L_i}{\lambda}\frac{(U_0/\sqrt\lambda)^{5/2}}{(1-P)q},\\
 \widetilde R_1&=\frac{(U_0/\sqrt\lambda)^{5/2}}{(1-P)q}
    \operatorname{diag}(\sqrt{L_i/\lambda})\ (\widehat H/a_q)\
                       \operatorname{diag}(\sqrt{L_i/\lambda}).
 \end{split}
$$
Since $`|\theta-n|<10^{-7}`$, these give
$$
 \max_i|\widetilde W_i-1|\le .9\epsilon,\quad
 \|\widetilde M-I\|_{\rm op},\ \|\widetilde R_1-R^0\|_{\rm op}\le\epsilon,\qquad
       |\widetilde D_1-D^0|\le\epsilon x .
$$
Use $`\widetilde M=\operatorname{diag}(\widetilde W)-P m_0\widetilde d\widetilde d^t`$, and likewise in $`D_1`$. In the following list the changes from the limiting matrices are bounded in operator norm by $`\epsilon`$ times the indicated numbers:
$$
 \begin{array}{c|rrrrrr}
       &\widetilde G_1&\widetilde V_1&\widetilde V_2&
                    \widetilde Q&\widetilde Q'&\widetilde L_1\\ \hline
       &1.01&3&1.5&4&1&13 .
 \end{array}
$$
For example $`\|(\widetilde R_1)^{-1}-(R^0)^{-1}\|\le\epsilon/(1-\epsilon)`$ in operator norm. The change in $`\widetilde G_1\widetilde R_1\widetilde G_1`$ is bounded by $`((3.5+\epsilon)2.021+1)\epsilon`$. For the last column use $`5(1+3/(1.4(1.4-3\epsilon)))<13`$. Also $`\|J_1-J_1^0\|_{\rm op}\le\epsilon`$ and $`|v_i-1/2|<10^{-7}`$. Thus the signed quantity squared in $`B`$ differs from $`.95m_0 e`$ by at most $`4\epsilon x`$. These estimates and (10) imply the last two bounds of (13). For $`B`$ use $`(u+v)^2\le1.05u^2+21v^2`$.

To check the first bound of (13), the changes in the first three terms of (11) together cost at most $`22\epsilon(x+y)^2`$. Indeed for $`S_V(T)`$ bound the difference by
$$
 \|V-V^0\|_{\rm op}(\|V\|_{\rm op}+\|V^0\|_{\rm op}) |T|^2
       +\|V^0\|_{\rm op}^2 (|T|+|T^0|)|T-T^0| .
$$
Use $`1.001,1.2,1.001`$ times $`x+y`$ for the respective upper bounds on $`|T|`$, and $`\epsilon x`$ for each change of $`T`$. The squared linear form costs at most $`9\epsilon(x+y)^2`$. In fact $`|\widetilde Q^0|<.51,\ |\widetilde Q'{}^0|<.24`$ in Frobenius norm. Each linear form is bounded by $`.52(x+y)`$ and its change by $`8\epsilon(x+y)`$. The term with $`2P`$ costs at most $`10^{-12}x^2`$.

For (12), $`|\log(N_i/(\lambda^{5/7}m_0^{2/7}))|\le .31\epsilon`$ and the same holds for $`N_0`$. The log change of $`\mathcal F`$ is bounded by $`6.1\epsilon`$, since the three relative matrix changes for its determinants have operator norm at most $`\epsilon,\epsilon,\epsilon`$ after normalization by the corresponding limit metrics. For the third use $`(1+a)+a=1.4`$ and the smallest limiting eigenvalue $`1.4`$. Thus $`|A_0'-1|\le7\epsilon`$, $`A_i'<10^{-14}`$ for the other labels. Moreover
$$
 |t_0'-e|\le 2.1\epsilon x,\quad
 |D_0'(E)-n^t\widetilde E n|\le1.1\epsilon y,\quad
 |D_0'(L_1)-l_r|\le16\epsilon .
$$
The bracket multiplying $`(t_0')^2`$ changes by at most $`33\epsilon`$. Inserting in (11), the correction changes by at most $`15\epsilon(x+y)^2`$, using $`\theta_0<.158`$. For instance the $`(t_0')^2`$ term before multiplying by $`\theta_0`$ costs at most $`(7\cdot2.38+4.21\cdot2.38+33)\epsilon x^2`$, the mixed term at most $`21\epsilon xy`$, and the other labels have $`|t_i'|\le10^{-14}x`$. This proves (13).

It remains to bound the limiting form, uniformly in the angle. Rotate to the basis with first vector $`n`$, writing $`r,t`$ in subscripts for radial and transverse entries in this paragraph. Use $`D^0`$ in this basis, so $`D^0_{rr}=e,\ |D^0|=x`$. Write $`V_i,U_i`$ for the corresponding diagonal values of $`\widetilde V_1^0,\widetilde V_2^0`$ above. As in [F17](F17-RayCoercivity.md) §4 put
$$
 \begin{split}
 R_i&=-a\alpha V_i+(1+a)\beta U_i,\qquad
 p_{ij}=\alpha V_i V_j,\quad q_{ij}=\beta U_i U_j,\\
 W_{ij}&=a^2p_{ij}+(1+a)^2 q_{ij},\quad
 N_{ij}=(a p_{ij}+(1+a)q_{ij})/W_{ij},\\
 B_{ij}&=p_{ij}q_{ij}/W_{ij}-.92,\quad
 \gamma=1-\sum_i R_i^2/W_{ii},\\
 c&= B_{rr}-R_r\theta_0/W_{rr},\quad
 C=B_{rr}+\theta_0(2N_{rr}-l_r)-\theta_0^2/W_{rr},\quad
 b_*=c e+B_{tt}\sum_{i\ne r}D^0_{ii}.
 \end{split}
$$
Direct rational substitution gives
$$
\begin{gathered}
 (W_{rr},W_{rt},W_{tt})=(6137/30625,38/125,392/625),\quad
 (N_{rr},N_{rt},N_{tt})=(55/17,2,5/4),\\
 (B_{rr},B_{rt},B_{tt})=(-6/85,18/125,3/50),\quad
 \gamma=344/425,\quad c=586/8925,\quad C=84506/187425 .
\end{gathered}
$$
The two transverse directions give the same $`tt`$ entries also for an off-diagonal pair. In particular $`|b_*|^2/\gamma\le(c^2+2B_{tt}^2)x^2/\gamma<.015 x^2`$ for $`x>0`$, and $`|b_*|\le .15\gamma x`$.

Complete squares as in [F17](F17-RayCoercivity.md) (9), now with correction $`-\theta_0 l_r e^2+2\theta_0 e\,\widetilde E_{rr}`$. The minimum of $`\mathcal Q_0`$ over $`\widetilde E`$ equals
$$
             C e^2+\sum_{(i,j)\ne(r,r)} B_{ij}(D^0_{ij})^2-b_*^2/\gamma .
$$
It is attained at
$$
 (E_*)_{ij}=N_{ij}D^0_{ij}-\mathbf1_{\{i=j=r\}}\theta_0 e/W_{rr}
                   +\mathbf1_{\{i=j\}}\frac{b_*R_i}{\gamma W_{ii}} .
$$
Here $`|E_*|\le4x`$, using $`0<\theta_0/W_{rr}<.8,\ \sum_i R_i^2/W_{ii}^2<1`$. The excess at $`\widetilde E`$ is at least $`\gamma\min W_{ij}|\widetilde E-E_*|^2`$, by Cauchy–Schwarz on the squared linear form in diagonal entries. It follows that
$$
  \mathcal Q_0-.135(5e^2/8)\ \ge\ .045 x^2+.16|\widetilde E-E_*|^2 .
$$
By (13), the loss in passing to $`\mathcal Q-.135(\Gamma+B/8)`$ is at most
$$
       55\epsilon(50x^2+2|\widetilde E-E_*|^2)
                  +.135(10^{-12}+10^{-5}/8)x^2 .
$$
The coefficients on the error terms are respectively below $`.028`$ and $`.002`$. This proves (4) on the small end.

## 6. The remaining panels

Use the sixteen closed panels of [F21](F21-TrialCheck.md) §2. Their union includes all required data with $`s\ge S`$, up to a transverse permutation. We test on entire panels, with no omission based on correlations or the sector inequalities. We give the computation in §8. All arithmetic tests use the exact coefficients in F20. They use no approximation of a stationary body or sampling hypothesis.

### Inputs to the quadratic form

Use the Chebyshev algebra, order changes and rounding of [F21](F21-TrialCheck.md) §6, including the identical integer multiplication and conversion routines. At each panel use its functions **geom**, **dyn**, **recjet** with order cutoffs $`(55,75,94,105,114)`$ and EXTRA zero. Only enclosures for $`s,z_i,L_i,\eta_i,P,\ t_i,\ T^{(2)},\ g,\mathfrak D`$ are used subsequently. Drop to order zero, pruning the last four fields or lists at 45 bits first and using 54 bits thereafter except at the final Bernstein conversion. Every dropped term is charged as in F21. The mask in class **V** stores the parity of the powers of $`n_i`$ as in [F21](F21-TrialCheck.md) (14). A product replaces $`n_i^2`$ by $`z_i`$ for each repeated bit. Only equal masks are added, except for exact zeros.

The code **vfield** and **vars22** evaluate (3) and the coefficients of (10)–(12), with $`w,\mathtt{w0}`$ in the returned list denoting $`w_0,\omega`$, respectively. In (12) one may use
$$
 \det M=w_0\prod W_i,\qquad
 \det R_1=\mathfrak D\frac{(1-P)^2}{\bar a^2 g^3}
                                \prod_i \frac{\eta_i^2}{L_i},\qquad
 \det((1+a)M+aR_1)=\det V_1(\det M)^2 .
$$
Indeed the determinant of $`\widehat G`$ in [F21](F21-TrialCheck.md) (14) is $`(1-P)/\bar a`$, and (3) of that paper uses a row factor $`L_i`$. The first identity is the rank-one determinant formula. For clarity the common factor called **phi** before multiplication by the power of $`v_0`$ is
$$
 \frac{c_*}{a^{3/5}(1+a)^{12/5}}\,
    \det V_1\,g^{3/5}\bar a^{2/5}\mathfrak D^{-1/5}(1-P)^{-2/5}
             w_0^{28/25}\prod_i W_i^{28/25}L_i^{1/5}\eta_i^{-2/5}N_i^{2/25}.
$$
Thus **A0** is this factor times $`v_0^{-(4\delta+\kappa+2)} N_0^\kappa`$. The leading parameter $`a_q`$ is computed from [F20](F20-AxisEnd.md) (6) by **normpole** in F21, which returns an enclosure of $`1/(\lambda m_0)`$, and $`m_0=a_q\lambda^{9/4}`$.

### Powers and reciprocals

For the additional fractional powers **powr**, let the input be $`f=c(1+d)`$ with $`c`$ the stored constant Chebyshev coefficient. Check positivity of $`c`$ including its error and $`\rho=\|d\|<19/20`$ using the order-zero norm including uncertainty. For exponent $`x`$ use the binomial polynomial in $`d`$, evaluated by grouping the terms into equal length blocks, allowing a shorter last block, and applying Horner in the block power. For first omitted index $`i`$ use
$$
     r=\rho\max\{1,|(x+1-i)/i|\}<1,\qquad
     \left\|\text{tail}\right\|\le
           \left|\binom xi\right|\rho^i/(1-r).
$$
Indeed the successive ratios for the binomial coefficients in absolute value after that term are bounded by the maximum in this formula. All comparisons are rational. Enclose $`c^x`$ by the integer root routine of F21 with two units of $`1/K`$ allowed, $`K=2^{256}`$. For reciprocals, any candidate polynomial $`Y`$ for input $`X`$ is accepted only from a calculated bound $`t\ge\|1-XY\|`$ including the uncertainty of $`X`$, with $`t<1/2`$. The error bound is $`\|Y\|t/(1-t)`$. The positive mean test including the input error proves positivity when combined with nonvanishing on the connected panel.

### Matrix blocks and sign checks

Use the symmetric matrix basis $`B_{kl}`$, $`k\le l`$, with ones at $`kl,lk`$ and zeros elsewhere, a single one on a diagonal. Put
$$
       D_i=W_i e_i e_i^t-Pd_i(e_i d^t+d e_i^t).
$$
In this paragraph $`D_i`$ is the coefficient of $`r_i`$ in the first equation of (10). For each symmetric coefficient $`A'`$ the routine **block** evaluates
$$
  \operatorname{tr}(A'D_i A'D_j),\qquad
  \operatorname{tr}(A'D_i A'B_{kl}),\qquad
  \operatorname{tr}(A'B_{ij} A'B_{kl})
$$
by expanding the indicated products, with the last block omitted for $`G_1`$. These give the first three terms of (11). The routine **hv** adds the squared linear form with negative sign, the term with factor $`2P`$, and the four corrections, and subtracts $`.135(\Gamma+B/8)`$ from the ratio block. For the latter use
$$
      J_1^t R_1^{-1}J_1=(1+a)^2 R_1^{-1}+a(1+a)G_1+aV_1 .
$$
The cross block is stored as the upper right rectangle of a symmetric quadratic form. For example its first two terms are $`-a\alpha`$ and $`-(1+a)\beta`$ times the corresponding middle blocks above.

Eliminate each of the six $`E`$ variables in order by its one-dimensional Schur complement. Every pivot has a certified reciprocal with positive mean as above. The resulting symmetric three by three matrix has no remaining parity factors. Prune at 19 bits and convert all six upper entries to Bernstein coefficients with the **same three degrees**, the componentwise maximum over their retained Chebyshev lists, by [F21](F21-TrialCheck.md) (19). At a common control index let $`B'`$ denote the symmetric matrix of downward rounded coefficients in units $`2^{-26}`$, with $`e_{ij}`$ the total error bounds in those units including the rounding. Use
$$
                      B'-\operatorname{diag}\left(\sum_j e_{ij}\right)_i .
$$
Positivity of these matrices implies positivity of the exact matrix everywhere. Indeed the error quadratic form is bounded by the diagonal correction by $`2|x_i x_j|\le x_i^2+x_j^2`$, and the Bernstein weights are common, nonnegative and sum to one. The routine **positive** checks the leading minors by integer arithmetic. The conversion stores bounded coefficients in signed 64-bit arrays after checking magnitude, then uses Python integers for the error subtraction and determinants. This proves positive definiteness on all nine variables, hence (4) on the remaining sectors.

For $`h`$ use its constant coefficient minus the absolute sum of all other coefficients and the error as lower bound, and the full norm as upper bound. The minimum displayed lower bound over the panels is $`1.822`$, and the maximum upper bound is $`2.276`$. This verifies both density inequalities in (4) and finishes the proof.

## 7. Inputs and limits

The nine inputs are listed below. Each is used only for the original unit-inradius four-cube and zero volume term.

* Note [J1](J1-Stationary.md), Stationary, (1) and J1–2 on the full stationary class.
* Note [J2](J2-Critical.md), Critical, J1–2 on the full energy space and all nearby competitors at the original wall.
* Note [F14](F14-PressureError.md), PressureError, §2 (4)–(5) and the shift $`1/5`$.
* Note [F15](F15-TrialInverse.md), TrialInverse, (7) and (14), normalization of the correction.
* Note [F16](F16-TrialContinuation.md), TrialContinuation, §§1–3,6 for the class and continuation to a stationary gauge.
* Note [F17](F17-RayCoercivity.md), RayCoercivity, §§1,2,4 identities at parameter zero and square completion.
* Note [F19](F19-TrialTolerances.md), TrialTolerances, §1 F2 including the five rows.
* Note [F20](F20-AxisEnd.md), AxisEnd, §§1–3,5–6,8 for the exact dyadic trial, coordinates and small end.
* Note [F21](F21-TrialCheck.md), TrialCheckR, F1–3 including §§2–3 for the pointwise pressure bound and $`K_*`$, §§4–6 for the tensors and verified arithmetic operations, §8 for the two arithmetic files.

In the transfer it is important to use the exact density endpoints. Using $`1.0037/(1-d)^2`$ as an upper bound would miss $`1.0057`$. The algebraic test on independent changes in (4) is at equality. For the global comparison of [F14](F14-PressureError.md) (2) one still needs the sign with a quantitative margin at all the indicated rival data of a stationary reference. No bound on $`J(p)`$ for arbitrary $`p`$ outside the stated local conclusions or count of all stationary bodies is obtained here.

## 8. Running the computation

Use a fresh directory, the [F20](F20-AxisEnd.md) §8 JSON as **axis48-v1.json**, exactly 82008 bytes without final LF. Take **cert.cc** and **cert.py** from [F21](F21-TrialCheck.md) §8, with their final LFs. Save **cert.py** as **trial.py**, unchanged. Their respective hashes are and. The comment at the top of **force.py** refers to these files, identical in F21. Use the same platform and build command as [F21](F21-TrialCheck.md) §8 for **cert.so** and run Python 3.12 with assertions enabled on the absolute path of **force.py** below. No previously computed coefficients except the JSON enter the calculation.

The eight entries in each output row give panel number starting at zero, lower and upper bounds on $`h`$ rounded outward after multiplication by $`10^3`$, the minimum lower bound on the six pivot **means** rounded down after multiplication by $`10^5`$, the three Bernstein array sizes (degrees plus one), and the maximum entry error in units $`2^{-26}`$. The pivot reciprocals and determinant signs are checked in the calculation. The sharper bounds on $`h`$ used in (4) are read directly from the output.

**force.py**

```python
# Note F22 arithmetic. trial.py and cert.cc from Note F21.
import trial
from trial import *
QPREC=54
def choose(n):
    trial.lowmode()
    par=PAR[n]
    inp=geom(par)
    out=dyn(par,inp)
    T1,B,T,R=recjet(par,inp,out)
    s,u,v,z,y,l,eta,bL,iy,P,V=inp
    t=[*T1,*[B[i] for i in cwr(I,2)],out[1],out[5]]
    trial.LEVELS=(QPREC,75,94,105,114)
    y=[s,u,v,*z,*l,*eta,P,*[h.degree(0).prune(45) for h in t]]
    return [h.degree(0).prune(QPREC) for h in y]

def const(c=1):return C.rat(F(c).numerator,F(c).denominator,0)
def fr(c,px,py):
    # positive rational raised to px/py
    v=ceilroot_frac(F(c)**px,py,K)
    t=v*K
    assert t.denominator==1
    return C.mon(0,t.numerator,2,0)
def powr(a,m,n):
    if n==1 and m>=0:return a**m
    v=a.z[0]
    assert v>a.e
    d=a.scale(K,v)-1
    assert 20*d.norm<19*K
    # binomial tail. first omitted and all subsequent powers
    ratio=F(d.norm,K)
    x=F(m,n);term=F(1);terms=[const()]
    for i in range(1,600):
        h=(x+1-i)/i
        term*=h
        q=max(ratio,ratio*abs(h))
        if q<1 and (1<<(QPREC-6))*abs(term)*ratio**i<1-q:
            tail=ceil(K*(abs(term)*ratio**i/(1-q)).numerator,(abs(term)*ratio**i/(1-q)).denominator)
            break
        terms.append(term)
    else:raise ValueError
    # blocked Horner
    terms[0]=F(1)
    step=isqrt(len(terms))+1
    pw=[const(),d]
    for j in range(2,step+1):
        pw.append(pw[j//2]*pw[(j+1)//2])
    s=C(d=0)
    for k in range((len(terms)-1)//step,-1,-1):
        if s.norm:s=s*pw[-1]
        for x,h in zip(pw,terms[k*step:(k+1)*step]):
            s=s+x.scale(h.numerator,h.denominator)
    return C(s.z,s.e+tail,0)*fr(F(v,K),m,n)

def vfield(values,pr=True):
    s,u,v=values[:3];z=values[3:6];l=values[6:9];eta=values[9:12]
    P=values[12];d=values[13:16];t=values[16:22];g,det=values[22:]
    assert len(t)==6
    ig=recip(g)
    W=[eta[i]*d[i]*ig for i in I]
    RR=[t[k]*eta[i]*eta[j]*ig for k,(i,j) in enumerate(cwr(I,2))]
    w0=sum((z[i]*W[i] for i in I),C())
    w=1-P*w0
    ii=[recip(a) for a in eta]
    iP=recip(1-P)
    vel=[(h+(P*iP).scale(9,4)).scale(1,2) for h in ii]
    return s,u,v,z,l,eta,P,g,det,W,RR,w0,w,vel

def recip(x):
    d=x.d;m=x.z.get(0,0);H=x.norm0()
    assert m>x.e
    y=C.rat(K,m,d) if H*3<5*m else C.rat(3*K,2*H,d)
    cap=trial.keep(d);b=x.core()
    best=None
    for j in range(24):
        p=min(cap,30 if j==0 else max(30,good+36))
        defect=1-b.mul(y,p)
        good=J-defect.norm.bit_length()
        if p==cap:
            t=defect.norm+ceil(x.e*y.norm,K)
            if t<K//2 and (best is None or t<best[0]):best=(t,y)
            if best and (t>=best[0]*2 or good>=cap-16 or j>=12):
                t,y=best;return C(y.z,ceil(y.norm*t,K-t),d)
        pp=min(cap,max(35,good*2+32))
        if pp>p+3:
            defect=1-b.mul(y,pp)
        y=(y+y.mul(defect.core(),pp)).core().prune(pp).core()
        assert y.norm<K<<30
    if best:
        t,y=best;return C(y.z,ceil(y.norm*t,K-t),d)
    raise AssertionError('reciprocal failure')
class V:
    __slots__=('a','m')
    z=[]
    def __init__(self,a,m=0):
        self.a=a if type(a)==C else const(a)
        self.m=m
    def __neg__(self):return V(-self.a,self.m)
    def __add__(self,q):
        if type(q)!=V:
            if type(q)==int and q==0:return self
            q=V(q)
        if not self.a.norm:return q
        if not q.a.norm:return self
        assert self.m==q.m
        return V(self.a+q.a,self.m)
    __radd__=__add__
    def __sub__(self,q):return self+(-q)
    def __rsub__(self,q):return q+(-self)
    def __mul__(self,q):
        if type(q)!=V:
            if type(q) in (int,F):
                return V(self.a.scale(q.numerator,q.denominator),self.m)
            assert type(q)==C
            return V(self.a*q,self.m)
        r=self.a*q.a
        overlap=self.m&q.m
        for i in I:
            if overlap&(1<<i):r=r*V.z[i]
        return V(r,self.m^q.m)
    __rmul__=__mul__
    def inv(self):
        assert self.m==0
        return V(recip(self.a))
    def pw(self,i,n):
        assert self.m==0
        return V(powr(self.a,i,n))
    def __truediv__(self,q):
        if type(q)==V:return self*q.inv()
        return V(self.a.scale(q.denominator,q.numerator),self.m)
def times(a,b):
    v=V(1)
    for t in (a,b):v=v*t
    return v
def rprod(v):
    r=V(1)
    for y in v:r=r*y
    return r
def sym(fn,n=3):
    ret=[[None]*n for _ in range(n)]
    for i in range(n):
        for j in range(i,n):
            ret[i][j]=ret[j][i]=fn(i,j)
    return ret
def dot(x,y):return sum(u*v for u,v in zip(x,y))
def mv(A,y):return [dot(x,y) for x in A]
def sandwich(A,B):
    r=[mv(B,x) for x in A]
    return sym(lambda i,j:dot(A[i],r[j]))
def mix(A,c,B,d):return sym(lambda i,j:A[i][j]*c+B[i][j]*d)
def diag3(A):return [A[i][i] for i in I]
def nom(A):
    return [A[i][j].a for i,j in cwr(I,2)]
def adj3(A):
    return sym(lambda i,j:minor(A,i,j))
def det3(A,co=None):
    if co==None:co=adj3(A)
    return dot(A[0],co[0])
def finiteinv(A,idet=None):
    co=adj3(A)
    if idet==None:idet=det3(A,co).inv()
    return sym(lambda i,j:co[i][j]*idet)
def powerconst(x,p,q):
    return V(fr(F(x),p,q))
def vars22(vals,pr=True):
    s,u,v,z,l,eta,P,g,det,W,RR,w0,w,vel=vfield(vals,pr)
    V.z=z
    s,P,g,det,w0,w=map(V,[s,P,g,det,w0,w])
    Z,l,eta,W,vel=[[V(h) for h in y] for y in [z,l,eta,W,vel]]
    n=[V(1,1<<i) for i in I]
    pair=dict(zip(cwr(I,2),RR))
    R=sym(lambda i,j:V(pair[i,j],(1<<i)^(1<<j)))
    d=[n[i]*W[i] for i in I]
    M=sym(lambda i,j:(W[i] if i==j else 0)-P*d[i]*d[j])
    mG=P/w
    G=sym(lambda i,j:(W[i].inv() if i==j else 0)+mG*n[i]*n[j])
    U=finiteinv(R)
    Vv=mix(G,F(6,5),sandwich(G,R),F(1,5))
    B=mix(G,F(1,5),U,F(6,5))
    Q=mix(mix(Vv,F(4,5),B,F(-1,5)),1,G,F(-23,25))
    Zr=mix(Vv,F(-4,25),B,F(6,25))
    # L = (M− V^{-1})/a since V=(M-a L)^{-1}
    dV=adj3(Vv)
    detV=det3(Vv,dV)
    iv=detV.inv()
    L=sym(lambda i,j:5*(M[i][j]-iv*dV[i][j]))
    # densities
    abar=(1-P)+F(9,4)*P*dot(Z,eta)
    rho=F(1,2)*det.pw(1,5)*(abar*F(729,64)).pw(3,5)*(1-P).pw(-3,10)
    rhol=rprod([(1-s*t).pw(3,4)*a0.pw(-1,2) for t,a0 in zip(Z,l)])
    rho=rho*rhol*rprod([g.inv()]*3)
    m1=(1-P).pw(-5,7)*w.pw(-2,7)
    N=[t.pw(5,7)*x.pw(2,7)*m1 for t,x in zip(l,W)]
    T=s.pw(19,14)
    T2=s.pw(5,2)
    m=dot(Z,N)
    S=[Z[i]*N[i] for i in I]
    v0=1+T*m
    ze=[v0.inv()];ze.extend([ze[0]*T*t for t in S])
    # det f(Pi)=.2^.6*1.2^2.4 detR^.2 detM^.8 / (detV detM²)
    # A0 = c0 * (prod(N/W)/w)^.08 * m^k / (detf v0^2.478)
    # detR=prod(eta²/L)*det*(1-P)^2/abar²/g³
    # input a0=AC determines the constant of the correction
    ac=V(normpole()).inv()*F(4,9)*powerconst(F(4,9),9,4)
    pi1=F(7,19);pi2=F(1,7)
    gt=(pi1*pi2**2*(1-pi1)**4*(1-pi2)**8)/(F(1,5)**3*F(6,5)**12)
    c0=powerconst(gt,1,5)*ac.pw(12,95)
    phi=c0*detV*g.pw(3,5)*abar.pw(2,5)*det.pw(-1,5)*(1-P).pw(-2,5)
    phi=phi*w.pw(28,25)*rprod([w1.pw(28,25)*q.pw(1,5)*t.pw(-2,5) for w1,q,t in zip(W,l,eta)])
    # prod N^.08
    phi=phi*rprod([x.pw(2,25) for x in N])
    t0=phi*v0.pw(-2*25*19-8*19-3*25,25*19)
    A0=t0*m.pw(3,19)
    Ai=[t0*T2*x*x*(1+T*(m-x)).pw(3,19) for x in S]
    b=[((F(8,25)+F(3,19)+2)*x-F(52,25))*F(10,7) for x in ze]
    return s,Z,n,W,P,w,w0,d,M,R,G,U,Vv,B,Q,Zr,L,vel,A0,Ai,b,rho

pairs=list(cwr(I,2))
cf=[1 if i==j else 2 for i,j in pairs]
def block(A,r,P,W,d):
    y=mv(A,d)
    q=dot(y,d)
    t=[P*x for x in d]
    # D_i=W_i e_i e_i^t - t_i(e_i d^t+d e_i^t)
    diag=sym(lambda i,j:W[i]*W[j]*A[i][j]*A[i][j]-2*A[i][j]*(W[i]*t[j]*y[i]+W[j]*t[i]*y[j])+2*t[i]*t[j]*(q*A[i][j]+y[i]*y[j]))
    c=[[cf[x]*(W[i]*A[i][k]*A[i][l]-t[i]*(A[i][k]*y[l]+A[i][l]*y[k])) for x,(k,l) in enumerate(pairs)]for i in I]
    def double(x,h):
        i,j=pairs[x];k,l=pairs[h]
        u=A[i][k]*A[j][l]
        if k!=l:u=u+A[i][l]*A[j][k]
        return cf[x]*u
    v=sym(double,6) if r else None
    return diag,c,v
def hv(nf,A,pr=True):
    s,Z,n,W,P,w,w0,d,M,R,G,U,Vv,B,Q,Zr,L,vel,A0,Ai,b,rho=A
    qw=mv(Q,d)
    lin=[W[i]*Q[i][i]-2*P*d[i]*qw[i] for i in I]
    e=[cf[t]*Zr[i][j] for t,(i,j) in enumerate(pairs)]
    A1,C1,E1=block(Vv,True,P,W,d)
    A2,C2,E2=block(B,True,P,W,d)
    A3,_,_=block(G,False,P,W,d)
    # ratio variables
    m1=F(12,5)
    T=mix(Q,1,Zr,-m1)
    H=sym(lambda i,j: A1[i][j]*F(4,5)+A2[i][j]*F(1,5)-A3[i][j]*F(23,25)-lin[i]*lin[j]+2*P*d[i]*d[j]*T[i][j])
    C=[[F(-4,25)*C1[i][x]-F(6,25)*C2[i][x]-lin[i]*e[x] for x in range(6)] for i in I]
    E=sym(lambda x,y:F(4,125)*E1[x][y]+F(36,125)*E2[x][y]-e[x]*e[y],6)
    # corrections
    consth=F(152,875)*F(19,21)
    f0=A0*consth
    iw0=w0.inv()
    rv=[Z[i]*W[i]*iw0 for i in I]
    v0=[cf[k]*n[i]*n[j]*iw0 for k,(i,j) in enumerate(pairs)]
    L0=dot(n,mv(L,n))*iw0
    q0=f0*(b[0]+m1*(w-F(1,4))-2*L0)
    for i in I:
        for j in range(i,3):
            H[i][j]=H[j][i]=H[i][j]+q0*rv[i]*rv[j]
        for j in range(6):
            C[i][j]=C[i][j]+f0*rv[i]*v0[j]
    for i in I:
        we=P*Z[i]*W[i]
        fac=(1-we).inv()
        v=P*Z[i]*fac
        dd=-we*fac
        f=Ai[i]*consth
        q=f*(b[i+1]+m1*(we-F(1,4))-2*v*L[i][i])
        H[i][i]=H[i][i]+q*dd*dd
        j=pairs.index((i,i))
        C[i][j]=C[i][j]+f*dd*v
    # J=(1+a)I+a R G, Jt R^-1 J=(1+a)^2 U+2a(1+a)G+a^2 G R G
    # a^2 G R G=a V−a(1+a)G
    GA=mix(mix(U,F(36,25),G,F(6,25)),1,Vv,F(1,5))
    light=[n[i]*vel[i] for i in I]
    gv=mv(G,mv(R,light))
    bvec=[d[i]*(6*light[i]+gv[i])/5 for i in I]
    sig=F(27,200)
    H=sym(lambda i,j:H[i][j]-sig*(P*d[i]*d[j]*GA[i][j]+bvec[i]*bvec[j]/8))
    return H,C,E
def schur(rr,k):
    H,C,E=rr
    assert len(E)==k
    v=E[0][0]
    iv=v.inv()
    tb=[r[0] for r in C]
    te=E[0][1:]
    u=[f*iv for f in tb]
    b=[f*iv for f in te]
    h=sym(lambda i,j:H[i][j]-u[i]*tb[j])
    r=[[C[i][j+1]-u[i]*te[j] for j in range(k-1)] for i in I]
    m=sym(lambda i,j:E[i+1][j+1]-b[i]*te[j],k-1)
    return (h,r,m),v

def togroup(v,p):
    z=[h.degree(0).prune(p) for h in v]
    shape=[1+max((unpack(k)[j] for a in z for k in a.z),default=0) for j in I]
    def make(a):
        y=np.zeros(shape,dtype=object)
        den=K
        for k,u in a.z.items():y[unpack(k)]=u
        for i,n in enumerate(shape):
            mat,mden=convert(n-1)
            den*=mden
            y=np.swapaxes(y,i,-1)
            y=np.swapaxes(y@mat.T,i,-1)
        peak=max(abs(y.min()),abs(y.max()))*unit//den
        assert peak<1<<45
        return ((y*unit)//den).astype(np.int64),ceil(a.e*unit,K)+1
    return [make(a) for a in z]
def positive(z):
    (a,p),(b,q),(c,r),(d,t),(e,u),(f,v)=z
    a=a.astype(object)-(p+q+r)
    d=d.astype(object)-(q+t+u)
    f=f.astype(object)-(r+u+v)
    b=b.astype(object);c=c.astype(object);e=e.astype(object)
    assert all(type(u.flat[0]) is int for u in (a,b,c,d,e,f))
    if min(a.min(),d.min(),f.min())<=0:return False
    t=a*d-b*b
    if t.min()<=0:return False
    return (t*f+2*b*c*e-d*c*c-a*e*e).min()>0

def verify(n):
    r=vars22(choose(n))
    rho=r[-1].a
    lo=rho.z[0]-rho.posnorm()
    hi=rho.norm
    assert lo>=K and hi<=4*K
    v=hv(n,r)
    piv=[]
    for i in range(6):
        v,f=schur(v,6-i)
        assert not f.m and f.a.z[0]>f.a.e
        piv.append(f.a.z[0]-f.a.e)
    h=v[0]
    assert all(not h[i][j].m for i,j in pairs)
    group=togroup(nom(h),19)
    assert positive(group)
    print(n,lo*1000//K,ceil(hi*1000,K),min(piv)*10**5//K,
          *(group[0][0].shape),max(e for a,e in group),flush=True)
if __name__=="__main__":
    for n in range(16):verify(n)
```

**first.log**

```text
0 2159 2160 5156 1 3 3 16
1 2159 2160 5156 1 3 3 47
2 2159 2160 5156 1 3 3 144
3 2159 2161 5155 2 3 3 231
4 2160 2161 5154 2 3 3 304
5 2160 2162 5148 2 3 3 368
6 2160 2164 5132 2 3 4 810
7 2161 2171 5083 3 4 4 869
8 2161 2190 4937 4 4 4 1375
9 2155 2230 4539 5 4 5 1570
10 2074 2276 3986 6 4 5 2210
11 1844 2179 6087 7 7 8 7315
12 1829 1942 11162 5 8 9 5125
13 1822 1918 15204 5 8 8 7419
14 1839 1938 19752 5 7 7 7793
15 1879 2053 25386 6 7 6 72937
```

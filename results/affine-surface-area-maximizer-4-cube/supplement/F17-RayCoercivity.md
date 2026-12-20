# Note F17. Coercivity on the pressure equation from a three by three test

## 1. Statement

Use only the original four-cube $`[-1,1]^4`$, generalized affine area and zero volume term. Note [F16](F16-TrialContinuation.md) reduces comparison of arbitrary global maximizers to tests on one trial. One requirement, [F16](F16-TrialContinuation.md) (5), bounds the area Hessian at all changes of the trial with a prescribed relative Hessian bound. We show that its coercivity part can instead be tested at solutions of the forced equation [F16](F16-TrialContinuation.md) (7). We give a pointwise test there requiring only values, first and second derivatives of the changed gauge and the prescribed forcing. In particular it involves no unknown third derivative. It gives the explicit coercivity constant (6) below. We also verify the test on ends of sufficiently small neighborhoods and in a specified central range. Coverage of the rest and the other numerical hypotheses of F16 remain open.

Use all the notation of [F16](F16-TrialContinuation.md) §§1–3, in particular $`A=9/2,\ \beta=1/5,\ \alpha=4/5,\ k=12/5`$. Write $`q`$ for the invariant trial, $`p=q+u,\ u\in\mathcal X_8,\ \|u\|_*\le d<1`$. Here $`p`$ denotes a gauge throughout, not a dual coordinate. Put $`c_p=C+\lambda`$ for its leading coefficient. Use
$$
  \mathscr R(p)=(1-\tau)\mathscr R(q),\qquad 0\le\tau\le1,\qquad
  \ell_-=(1+d)^{-3}(1-d)^{3/5},\quad
  \ell_+=(1-d)^{-3}(1+d)^{3/5}.                                          \tag{1}
$$
As in F16, $`\mathscr R`$ is the free Euler density, and $`r_q=-\mathscr R(q)/b(q,D^2q)`$.

Take a positive physical sector with its largest coordinate, numbered $`j`$, set to one. Write $`X=R\theta\in(0,1)^3`$ for the remaining coordinates, $`R_*=(\max\theta_i)^{-1}`$. Let $`\mu_q`$ denote trial area measure and $`\rho_q(R,\theta)=R^3 q^{-3}F(D^2 q)`$ its density in $`dR\,d\theta/R`$, using $`F(B)=(\det B)^\beta`$ here. Fix $`0<b_*<A`$. For nonnegative $`f`$ define
$$
 \begin{split}
 C_f(R,\theta)&=
 \frac{\int_R^{R_*} t^{b_*} f(t,\theta)\rho_q(t,\theta)\,dt/t}
                         {b_* R^{b_*}\rho_q(R,\theta)},\\
 c_1&=(\ell_+/\ell_-)C_{1},\quad
 c_2=((1+d)/\ell_-) C_{|r_q|},\quad
 c_3=((1+d)/\ell_-) |r_q| .                                              \tag{2}
 \end{split}
$$
Thus all three scalar costs use the trial.

At the gauge $`p`$ form the weights $`w`$ and matrices $`P,U,V,L`$ of [F15](F15-TrialInverse.md) (7) and [F14](F14-PressureError.md) §2. Explicitly
$$
 \begin{split}
 w_i&=X_i p_i/p\ (i\ne j),\quad w_j=1-\sum_{i\ne j} w_i,\quad
 w'=(w_i)_{i\ne j},\qquad P=\operatorname{diag}(w')-w'w'^t,\\
 U^{-1}&=P+\operatorname{diag}(X)D^2p\operatorname{diag}(X)/p,\qquad
 V=U+aP^{-1},\quad L=V^{-1},\quad a=1/5 .
 \end{split}
$$
Use any weight change $`\dot w`$ of sum zero, $`\dot w'=(\dot w_i)_{i\ne j}`$. Define
$$
 \begin{split}
 H&=-V\dot w',\qquad
 \Gamma=H^t U^{-1}(U^{-1}-P)^{-1}U^{-1}H,\qquad
 D=H^t(U^{-1}-L)H,\quad
 B=(\mathbf1^t U^{-1}H)^2 .
 \end{split}                                                            \tag{3}
$$
In this paper $`H`$ is a vector. Take $`\mathcal Q(\dot w,\dot L)`$ to be the second derivative of the corrected comparison $`\mathcal G`$ of [F14](F14-PressureError.md) (5) in the target variables at equality, using the *independent* symmetric change $`\dot L`$ of the target matrix. Use the normalization in [F15](F15-TrialInverse.md) (14) with coefficient $`c_p`$. Thus the dual exponentials $`z_i/z_j=X_i^{1/(a+1/2)}(w_i/w_j)^{a/(a+1/2)}`$ are fixed in the differentiation. This derivative is well defined since the reference weight lies in the open simplex and the matrix lies in the open curvature interval. Formula (9) below reduces its use to a three by three condition.

**F1.** Suppose for some $`\sigma_0>0`$ that at every solution of (1) in the specified neighborhood, almost everywhere in the sectors, one has
$$
 \boxed{
 \mathcal Q(\dot w,\dot L)\ge
     \sigma_0(\Gamma+c_1 B)+c_3 D+
            (1+k+3\sigma_0/(6\beta))c_2 B
        \quad\text{for all }\dot w,\dot L .}                              \tag{4}
$$
It suffices to check this for all possible data under the enclosures in [F16](F16-TrialContinuation.md) (3)–(4), including $`|\lambda|\le d C`$, without imposing (1). In physical charts one can also use
$$
                        |u_i(X)|\le d\,q_i(X)\qquad (i\ne j)               \tag{5}
$$
on the positive sector, by integrating $`|u_{ii}|\le d q_{ii}`$ from a mirror, with subscripts denoting derivatives.

Use (4) in place of the first part of [F16](F16-TrialContinuation.md) (5), keeping the weak residual estimate there and **all** the other tests of the criterion, with
$$
               m=\frac{\ell_-}{(1+d)^2}
                         \frac{\beta(1-3\beta)\sigma_0}{6\beta+\sigma_0}. \tag{6}
$$
Then the conclusions of F16 hold. In particular a stationary gauge in the neighborhood exists even without the final rival comparison. With that comparison, every globally maximizing compact convex subset of the cube equals that body.

**F2.** For any fixed trial, fixed $`b_*,\sigma_0`$ in the above ranges, (4) holds near all poles for all sufficiently small $`d>0`$, uniformly for the changes satisfying [F16](F16-TrialContinuation.md) (3), without (1). There is also the following central test. At $`X=(1,1,1)`$, suppose $`0<c_p\le2/9,\ c_3\le1/10`$ and the eigenvalues of $`P^{1/2} U P^{1/2}`$ are in $`[7/20,19/50]`$. Then (4) holds strictly for nonzero changes with $`\sigma_0=1/10`$. The latter hypotheses are conditions on the data, with no assertion that every stationary body satisfies them.

## 2. Hessian comparison

Take an invariant smooth free test $`\psi`$, and set $`z_*=\psi/p`$. In the log support of the gauge $`p`$ take the variation induced by $`p+s\psi`$ at $`s=0`$. The support variation is $`h=-z_*`$ after composition with the map to weights. Its gradient in the independent weight variables equals $`H`$ of (3) for the induced velocity at fixed dual coordinate, by [F15](F15-TrialInverse.md) (8). Then
$$
        \Gamma=p(D_X z_*)^t(D_X^2p)^{-1} D_X z_*,
        \qquad B=(R\partial_R z_*)^2 .
$$
Indeed $`D_{\log X}h=U^{-1}H`$ by [F15](F15-TrialInverse.md) (7), giving both identities using (3). The differentiations in [F15](F15-TrialInverse.md) (9) give
$$
 -J''(p)[\psi,\psi]=
       \int\{\mathcal Q-r_p[(1+k)z_*^2+D]\}\,d\mu_p .                    \tag{7}
$$
The scalar simplex pressure in that identity equals (1)'s dimensionless pressure $`r_p`$ in the physical variables. This follows by the first variation against compact free tests, since the simplex pressure pairs with $`h=-\psi/p`$ against area and the physical free density pairs with $`\psi`$. Tests can be localized in the open sector and averaged.

For clarity, (7) is local in the data on the support of the variation, apart from the leading coefficient. For a solution of (1) in $`\mathcal X_8`$ the free data are smooth by the local equations [F16](F16-TrialContinuation.md) (21) and ordinary interior bootstrapping, initially using $`H^8`$. The uniform estimates of [F16](F16-TrialContinuation.md) §6 are not needed for this individual regularity. To use the precise trial hypothesis in F15 replace $`p`$ by $`1+c_p R^A`$ sufficiently far out on each end, interpolating with a smooth cutoff on one cylinder strip. The unused remainder and its first two cylinder derivatives are $`O(R^5)`$ by [F16](F16-TrialContinuation.md) (3), so this keeps positive free Hessians and the intercepts. This gives a trial of F15. In particular the log support assumptions of F14 follow there by the same mirror inversion and exact leading model as in [F15](F15-TrialInverse.md) §2 and [F14](F14-PressureError.md) (1). On a free compact region gradients $`p_i/X_i`$ extend positively to the mirrors, and [F15](F15-TrialInverse.md) (7) gives the strict normalized Hessian bounds. On the replaced ends the radial weights satisfy $`1-w_j=A c_p R^A/(1+c_p R^A)`$, $`w_i/(1-w_j)=\theta_i^2`$, giving the expansion directly. Apply F15 to the unchanged variation where the cutoff is absent. This proves (7) with the actual coefficient $`c_p`$.

A second identity follows by using the test $`p z_*^2`$ at $`p`$. With $`D_p`$ defined as in [F16](F16-TrialContinuation.md) (2),
$$
 2\beta\int z_*\operatorname{tr} D_p\psi\,d\mu_p
     =\int \{(3+3\beta-r_p)z_*^2-2\beta\Gamma\}\,d\mu_p .
$$
Indeed $`D^2(pz_*^2)=2z_*D^2\psi-z_*^2D^2p+2p Dz_*\otimes Dz_*`$, and the free first variation is $`-\int r_p z_*^2d\mu_p`$. Inserting in [F16](F16-TrialContinuation.md) (6) gives
$$
 \begin{split}
 -J''(p)[\psi,\psi]&=
   \int\{\beta |D_p\psi|^2-\beta^2(\operatorname{tr}D_p\psi)^2
            -6\beta(\Gamma+z_*^2)-3r_p z_*^2\}\,d\mu_p .                 \tag{8}
 \end{split}
$$

Now $`\ell_-\le d\mu_p/d\mu_q\le\ell_+`$ and $`r_p\,d\mu_p=(1-\tau)(p/q)r_q\,d\mu_q`$ by (1). For each ray,
$$
           z_*(t)^2\le\frac{t^{b_*}}{b_*}
                       \int_0^t R^{-b_*} B(R)\,dR/R
$$
by Cauchy–Schwarz. Hence $`\int f z_*^2 d\mu_q\le\int C_f B\,d\mu_q`$ by changing order of integration. It follows that $`\int z_*^2 d\mu_p\le\int c_1 B\,d\mu_p`$, $`\int |r_p| z_*^2 d\mu_p\le\int c_2 B\,d\mu_p`$ and $`|r_p|\le c_3`$. Consequently (4) and (7) give
$$
 -J''(p)[\psi,\psi]\ge
 \sigma_0 \int \{\Gamma+z_*^2+(3/(6\beta))|r_p|z_*^2\}\,d\mu_p .
$$
Multiply this by $`6\beta/\sigma_0`$ and add (8). The trace inequality gives the coercivity bound (6) times $`N(\psi)^2`$, using $`|D_p\psi|\ge |D_q\psi|/(1+d)`$ pointwise. We have proved this at solutions only.

## 3. Continuation using the bound at solutions

The proof of F16 used (5) there also on straight segments to obtain (8) there. Make the following change, which proves F1. As in F16 take $`U_0=e/m`$. Form the set of parameters $`\tau`$ admitting a solution in the neighborhood with
$$
           N(u)\le\tau U_0,\qquad
                   0\le J(p)-J(q)\le\tau e U_0 .
$$
This set contains zero. At each such solution all the bounds of [F16](F16-TrialContinuation.md) (8) hold by construction, so (9) there and all subsequent end and local estimates of F16 apply. Thus these solutions satisfy the uniform strict bound [F16](F16-TrialContinuation.md) (20). The compactness proof of [F16](F16-TrialContinuation.md) §6 gives closedness of the parameter set. Indeed $`N`$ is weakly lower semicontinuous and the area converges by free compact convergence and domination by $`\ell_+\,d\mu_q`$.

At each of these solutions §2 supplies the coercivity needed for the isomorphism in [F16](F16-TrialContinuation.md) §6, hence for a local differentiable solution curve. For all sufficiently close parameters on the curve the relative Hessian bound is still strict, so §2 applies there as well even before testing the last two displayed bounds. Write a dot here only for differentiation in $`\tau`$. Differentiating (1) gives
$$
       m N(\dot u)^2\le -J''(p)[\dot u,\dot u]
                                  =\int \mathscr R(q)\dot u\le e N(\dot u),
       \qquad
       \frac{d}{d\tau}J(p)=(1-\tau)\int \mathscr R(q)\dot u .
$$
Use density of invariant free tests for the energy equation, as in F16. In particular $`N(\dot u)\le U_0`$ and the area derivative lies in $`[0,e U_0]`$. Integrating toward larger $`\tau`$ preserves the two bounds defining the set. Closedness and this right extension give the whole interval, by taking the supremum of initial intervals. At one the conclusions now follow as in F16. This use of infinitesimal data (4) requires the full indicated derivative test. Merely checking $`\mathcal G`$ at some paired weights would not justify (4).

## 4. Explicit three by three test

The following formula avoids evaluating (4) on independent matrix directions in the case of a positive curvature block. Choose a real matrix $`A_1`$ taking $`P`$ to $`I`$ by congruence and $`L`$ to $`\operatorname{diag}((a+t_i)^{-1})_{i=1}^3`$ by the same congruence. Write $`Z=A_1\dot w'`$, $`E=A_1\dot L A_1^t`$ and $`D_1=A_1\dot P A_1^t`$. Define three-vectors $`v_l`$, $`1\le l\le4`$, by $`\dot w_l=\sqrt{w_l}\,v_l^t Z`$, using $`\sum\dot w_l=0`$. Their Gram matrix is $`I-\sqrt w\sqrt w{}^t`$, and $`\sum_l v_l v_l^t=I`$, by $`P=\operatorname{diag}(w')-w'w'^t`$. Thus
$$
 \begin{split}
 D_1&=\sum_l(\dot w_l/w_l)v_l v_l^t,\quad
 \dot L_l=w_l v_l^t E v_l,\quad
 \Gamma=\sum_i\frac{(a+t_i)^2}{t_i(1-t_i)} Z_i^2,\quad
 D=\sum_i\frac{a(a+t_i)}{t_i} Z_i^2,\quad
 B=w_j\left(\sum_i v_{j,i}(1+a/t_i) Z_i\right)^2 .
 \end{split}
$$
The covariance formula for $`D_1`$ follows by differentiating the variance of a fixed vector at weights $`w`$, using its centered values there. Equivalently differentiate $`P`$ directly. Here $`L_l`$ is the corresponding diagonal of the full four-coordinate covariance form in [F14](F14-PressureError.md) (5), using the zero row sums to supply the omitted entries.

Use $`Q_i=Q(t_i),\ R_i=R(t_i)`$ as in [F14](F14-PressureError.md) §2, $`m_i=Q_i-kR_i`$, and
$$
 \begin{split}
 p_{ij}&=\alpha\frac{(a+t_i)(a+t_j)}{t_i t_j},\qquad
 q_{ij}=\beta\frac{(a+t_i)(a+t_j)}{(1-t_i)(1-t_j)},\\
 W_{ij}&=a^2 p_{ij}+(1+a)^2 q_{ij},\quad
 N_{ij}=\frac{a p_{ij}+(1+a)q_{ij}}{W_{ij}},\quad
 B_{ij}=\frac{p_{ij}q_{ij}}{W_{ij}}-\alpha-(3/5)a,\quad
          \gamma=1-\sum_i R_i^2/W_{ii} .
 \end{split}
$$
In subscripts $`i,j`$ of these three by three arrays use the spectral indices, independently of the earlier omitted index. Use $`s_l=1-w_l,\ d_l'=-\dot w_l/s_l,\ \theta_l=K''(1) A_l/\widehat\Phi`$ from [F14](F14-PressureError.md) (5), and define
$$
 H_1=\sum_l\theta_l d_l'(w_l/s_l)v_l v_l^t,\qquad
 H_2=\sum_l \theta_l(d_l')^2[b_l^*+k(w_l-1/4)-2L_l/s_l].
$$
If $`\gamma>0`$, the left side in (4) may be replaced by the following quadratic form in $`Z`$:
$$
 \begin{split}
  \min_{\dot L}\mathcal Q={}&2\sum_i m_i Z_i^2+H_2\\
   &+\sum_{ij}\{B_{ij}(D_1)_{ij}^2+
          2(H_1)_{ij}N_{ij}(D_1)_{ij}-(H_1)_{ij}^2/W_{ij}\}\\
   &-\gamma^{-1}\left(\sum_i B_{ii}(D_1)_{ii}-
                             \sum_i R_i(H_1)_{ii}/W_{ii}\right)^2 .       \tag{9}
 \end{split}
$$
Indeed the first line of [F14](F14-PressureError.md) (5) has second derivative
$$
 \sum_{ij}W_{ij}(E_{ij}-N_{ij}(D_1)_{ij})^2+
 \sum_{ij} B_{ij}(D_1)_{ij}^2+2\sum_i m_i Z_i^2-
              \left(\sum_i Q_i(D_1)_{ii}+R_i E_{ii}\right)^2 ,
$$
where the last parenthesis sums both terms. This is the log determinant differentiation in Note [F11](F11-ShiftedDual.md) (15), an algebraic identity also at the present shift. One can differentiate along the straight chord in $`Z_*`$ of F14 because the comparison has zero first derivative at equality. The correction contributes $`H_2+2H_1:E`$ by $`K(1)=K'(1)=0`$. Completing squares now uses $`Q_i+R_i N_{ii}=B_{ii}`$ and the inverse of the one rank subtraction on the diagonal variables. In detail change variables to $`\sqrt{W_{ij}}(E_{ij}-N_{ij}(D_1)_{ij}+(H_1)_{ij}/W_{ij})`$. The changed terms to minimize are the squared norm minus the square of a constant plus a linear form, the latter having squared coefficient norm $`1-\gamma`$. Their minimum is minus the squared constant divided by $`\gamma`$. This gives (9).

## 5. Checks near the poles and at the center

First take the joint limit $`R\to0,\ d\to0`$ in (3) of F16. All estimates are uniform up to positive coordinates tending to a free mirror. The changed weights satisfy $`w_i=(AC+o(1))R^A\theta_i^2`$ for $`i\ne j`$, using (5) and the trial expansion with mirror division. Thus $`s=1-w_j\asymp R^A`$. The chamber variable $`y=w'/s`$ may tend to any point of the closed angular simplex. The normalized trial data of [F14](F14-PressureError.md) (4) have the same limits as the vertex model there, using $`p`$ in place of $`q`$. Indeed the changes of $`w_i/w_i(q)`$ for $`i\ne j`$ are $`O(d)`$ from one, the normalized physical Hessian change is $`O(d)`$, and $`c_p/C\to1`$. In the normalization of [F14](F14-PressureError.md) (4), $`U^{-1}-P`$ is obtained from the physical Hessian by multiplying on each side by $`\operatorname{diag}(X_i/\sqrt{w_i})`$ and the normalizing factors there, then dividing by $`p`$. Hence $`T`$ tends to the model $`T_0`$ uniformly. Similarly $`z_i/z_j=X_i^{1/(a+1/2)}(w_i/w_j)^{a/(a+1/2)}`$ gives the same uniform relative limit for those ratios and their sum. In particular $`A_j/\widehat\Phi\to1`$ and the other three ratios tend to zero as in [F14](F14-PressureError.md) §4.

In the target variables $`r_i=\bar w_i/w_i`$ for $`i\ne j`$ and $`Y`$ of [F14](F14-PressureError.md) (4), the comparison therefore converges with two derivatives near equality to [F14](F14-PressureError.md) (14), with its varying angular vector. This follows directly by the substitutions of [F14](F14-PressureError.md) §4, since $`d_j=\sum_{i\ne j}y_i r_i`$ there stays bounded below near equality. By [F14](F14-PressureError.md) §5 the model has a uniform positive quadratic lower bound in these six matrix and three ratio changes. Hence $`\mathcal Q\ge c_0\sum_{i\ne j}(\dot w_i/w_i)^2`$ for some uniform $`c_0>0`$, independently of $`\dot L`$, with strict positivity on pure nonzero matrix changes.

The normalized spectra stay in a compact subinterval of $`(0,1)`$. By (3) or §4 the forms $`\Gamma,D`$ are bounded by $`O(s)\sum_{i\ne j}(\dot w_i/w_i)^2`$, and $`B`$ by $`O(s^2)`$ times that sum, since $`|v_j|^2=s`$. On the trial $`\rho_q\asymp R^A`$ and $`|r_q|=O(R^{1-A})`$ by [F16](F16-TrialContinuation.md) (1) and §2. Therefore $`c_1+c_2=O(R^{-A-b_*})`$, $`c_3=O(R^{1-A})`$. With $`b_*<A`$, the right hand side of (4) is little-oh of the same ratio sum in the sense of quadratic forms. This proves the end assertion.

At the central direction, all weights and normalized exponentials equal $`1/4`$. By full permutation symmetry all $`t_i`$ are equal to a common $`t`$, since a matrix commuting with coordinate permutations is scalar on the zero-sum subspace. Write $`B',N',W',m'`$ for the corresponding constant entries of the arrays or list in (9). Put $`\theta'=\theta_l,\ b'=(3/19-6)/(4(a+1/2))`$. Directly $`D_1=2\sum_l(v_l^t Z)v_l v_l^t`$ has trace zero and $`|D_1|^2=2|Z|^2`$. Also
$$
 H_1=-(\theta'/9)D_1,\qquad
 H_2=(4\theta'/9)(b'-1/(2(a+t)))|Z|^2 .
$$
Indeed $`L_l/s_l=1/(4(a+t))`$. Both radial costs $`c_1,c_2`$ vanish at the end of each physical ray. Thus (9) divided by $`2|Z|^2`$ for $`Z\ne0`$ is
$$
         B'+m'+(2\theta'/9)(b'-1/(2(a+t)))
                  -2\theta' N'/9-(\theta')^2/(81 W') .                  \tag{10}
$$

Here are bounds for $`7/20\le t\le19/50`$. One has $`W'>.26,\ N'<2.4,\ |R_i|<.06,\ \gamma>.95`$ by substitution. Also $`m'\ge .08`$ since $`S(t)<0`$ in [F14](F14-PressureError.md) §2. We have $`B'\ge .07`$, since
$$
     .16(a+t)^2-.99\{.032(1-t)^2+.288 t^2\}
$$
is concave and positive at both endpoints. The factor $`A_l/\widehat\Phi`$ is at most $`1/8`$: in [F14](F14-PressureError.md) (5) the powers of the products of weights and of exponentials cancel. The coefficient $`(A c_p)^{12/95}`$ is at most one by hypothesis. The numerator factors $`f`$ are at most $`.61`$ by their maximum at $`1/5`$, and $`f(\pi(t))\ge .55`$ since $`1/5\le\pi(t)\le1/4`$. Finally $`z_l^2=1/16`$. Hence $`0<\theta'\le .02`$ by $`K''(1)<.16`$. Since $`b'-1/(2(a+t))>-3.1`$, (10) is greater than $`.12`$. Meanwhile $`\Gamma\le1.5|Z|^2,\ D\le .32 |Z|^2`$ by §4, giving (4) strictly. At $`Z=0`$ use the positive curvature block. This proves F2.

## 6. Inputs and limits

* Note [F16](F16-TrialContinuation.md), §§1–6. Trial and relative Hessian neighborhood, residual continuation, end and interior estimates and global transfer.
* Note [F15](F15-TrialInverse.md), §§1–5. Gauge variation and pressure calculation (7)–(9), analytic isomorphism and spectral premise.
* Note [F14](F14-PressureError.md), §§1–6. Shift, matrix correction, vertex model (14) and global comparison.
* Note [F11](F11-ShiftedDual.md), §4 (15). Algebraic Hessian calculation only, with the shift and sign tests here specified anew.

The three by three bound concerns the derivative at equality. The global comparison remains a separate condition for all relevant rivals. The central calculation applies at the stated jets only. Neither an exact trial nor the numerical hypotheses for the cube are certified here.

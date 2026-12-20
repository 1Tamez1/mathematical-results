# Note F23. A bounded algebraic test against all rivals of the stationary four-cube reference

## 1. Scope and conclusions

Keep the original cube $`[-1,1]^4`$, generalized affine area, and zero volume coefficient. Take as reference $`M`$ the stationary body of Note [F22](F22-FixedRoot.md) F2. More generally the results below hold at any first-order stationary body of Note [J1](J1-Stationary.md) (1) in this same cube. All assumptions on the reference are then available by Note [F14](F14-PressureError.md). In its comparison (5) the target is paired at the same dual coordinate. The task is to force the comparison for **every** possible global maximizer. For this it suffices to check a smaller collection of statements than a quantitative inequality for the full algebraic test.

Here we change the target variables, remove one side of the ratio bounds when desired, and bound the log comparison explicitly. There is no implicit optimizing scale to solve for. All matrix tests below involve three by three matrices computed from the weights and reference, with no free target matrix.

**F1.** With the one-sided target bounds (1) the new target domain is a simplex in a fixed bounded set, given by four explicit vertices. The data $`T,L,\Psi`$ in (4) below extend continuously to the compact closure specified in §3. At the end $`t=0`$ corresponding to unbounded weight ratios the affine minimum $`m`$ in (5) satisfies
$$
                               m\ge 1/6 .
$$
This holds also over the vertex of the reference simplex, for the symmetrized matrix in (4). Equality is possible as a limit. Thus the first test of F2 below passes for all sufficiently small $`t>0`$. No effective threshold is asserted.

**F2.** At any strictly ordered reference point and admissible positive target weights, either test (6) or test (8) below suffices for $`\mathcal G>0`$ in Note [F14](F14-PressureError.md) (5) for every target matrix. The scale $`s>0`$ of (8) may be chosen at each point, for instance $`1`$ or $`1+\Psi`$ when positive. The estimates include an explicit second-order calculation at equality in §5. No pressure or maximizing hypothesis on the target enters these algebraic tests.

**F3.** Suppose at every strictly ordered reference point one of those two tests passes for every positive target vector **different from the reference weights** and satisfying Note [F14](F14-PressureError.md) (2)'s ratio bounds. Then $`M`$ is the unique global maximizer among all compact convex subsets of the cube. One may instead use the larger one-sided domain of F1, or prove strict positivity of $`\mathcal G`$ by other means on parts of the domain. This implication does not require a uniform quadratic margin. The sign is needed at the actual stationary reference. Verification of this global sign remains open.

## 2. Bounded variables

Use the constants and formulas Note [F14](F14-PressureError.md) §2, including $`a=1/5,\ \delta=2/25,\ B=7/10,\ k=12/5,\ \alpha=4/5,\ \beta=1/5`$. Denote the normalized exponentials there by $`\xi_i`$, and relabel so that $`\xi_0>\xi_1>\xi_2>\xi_3`$. Use weight vectors $`w`$ for the reference and $`\bar w`$ for the target. For positive target weights of sum one require only
$$
                  \frac{\bar w_i}{\bar w_{i-1}}
                 \le(\xi_i/\xi_{i-1})^{7/12}\qquad (1\le i\le3).          \tag{1}
$$
These bounds hold for $`w`$ too by [F14](F14-PressureError.md) §6, which uses just symmetry and the supporting inequality for this step. Put
$$
 \begin{split}
 r_i&=\bar w_i/w_i,\qquad
 t=(1-4\delta+\delta\textstyle\sum_i r_i)^{-1},\qquad x_i=t r_i,\\
 t&=w\cdot x,\qquad (1-4\delta)t+\delta\textstyle\sum_i x_i=1,\qquad
 c_i^{\,w}=\delta+(1-4\delta) w_i .
 \end{split}                                                              \tag{2}
$$
Then $`x_i\le1/\delta,\ 0<t\le1/(1-4\delta)`$. Define $`a_i=(w_i/w_{i-1})(\xi_{i-1}/\xi_i)^{7/12}\le1`$ for $`i>0`$. The inequalities are $`x_{i-1}\ge a_i x_i`$. For $`0\le j\le3`$, let $`e^{(j)}_i=\prod_{l=i+1}^j a_l`$ for $`i\le j`$, zero otherwise. The closed domain is the convex hull of $`e^{(j)}/(c^{\,w}\cdot e^{(j)})`$. Indeed the nonnegative coefficients of the unnormalized rays are the successive differences $`x_i-a_{i+1}x_{i+1}`$ and $`x_3`$. Retain $`x_i>0`$ for the positive domain.

Omit label zero. Write $`w'=(w_i)_{i=1}^3,\ P=1-w_0,\ g_i=\sqrt{w_i/P}`$ for $`i>0`$. Thus $`g`$ is a unit column vector. In these sections $`P`$ is a scalar. Define
$$
 \begin{split}
 J&=I-Pgg^t,\quad v_0=-\sqrt P g,\qquad v_i=J^{1/2} e_i\quad(i>0),\\
 s_i&=1-w_i,\quad F_i=(w_i/s_i)v_i v_i^t,\quad
 H_i=(t-w_i x_i)/s_i,\quad d_i=H_i/t,\\
 z&=\sum_i\sqrt{w_i}x_i v_i,\qquad
 N=\sum_i x_i v_i v_i^t-zz^t/t .
 \end{split}                                                              \tag{3}
$$
Here $`e_i`$ is the ordinary coordinate vector. In particular $`F_0=w_0 gg^t`$ and $`H_0=\sum_{i>0}g_i^2 x_i`$. We have $`v_i^tv_j=\mathbf1_{i=j}-\sqrt{w_iw_j}`$, $`\sum_i\sqrt{w_i}v_i=0,\ \sum_i v_i v_i^t=I`$.

Use $`\Pi,\widehat\Phi,\mathfrak f,l,A_i,b_i^*,K`$ of [F14](F14-PressureError.md) §2, so $`\mathfrak f(Y)=\det(Y)^\beta\det(I-Y)^\alpha,\ l(Y)=(aI+Y)/(a(1+a))`$. Set
$$
 \begin{split}
 S&=\beta\Pi^{-1}-\alpha(I-\Pi)^{-1},\quad c_i=A_i/\widehat\Phi,\qquad
 B_i=b_i^*+k(\bar w_i-1/4),\\
 E&=\sum_i\frac{c_i K'(d_i)}{a(1+a)}F_i,\qquad
 T=\operatorname{sym}((S+E)N),\\
 \Psi&=-\frac1t z^t S\big(\Pi+(a+ka(1+a))I\big) z\\
 &\quad+\sum_i c_i\big\{t K(d_i) B_i+
         K'(d_i)\operatorname{tr}\big(l(\Pi) F_i(N-H_i I)\big)\big\},\\
 L&=1+\Psi-\Pi:T .
 \end{split}                                                              \tag{4}
$$
Symmetrization means averaging with the transpose. The affine minimum used in the tests is
$$
          m=L+\sum_{j=1}^3\min(0,\lambda_j(T)).                            \tag{5}
$$
To test $`m>m_0`$ set $`b=L-m_0`$. Equivalently $`b,b+\operatorname{tr}T`$ are positive and so are both matrices $`bI+T,(b+\operatorname{tr}T)I-T`$, by taking all subset sums of the three eigenvalues.

The first test is
$$
              m>t^{1-4\delta}(\textstyle\prod_i x_i)^\delta
                                   \mathfrak f(\beta I)/\mathfrak f(\Pi).
                                                                            \tag{6}
$$
To state the second, define $`p(y)`$ to be the unique $`q\in(0,1)`$ with
$$
 \frac{\beta-q}{q(1-q)}=y,\qquad
      y p(y)=\tfrac12\big\{1+y-\sqrt{1+1.2 y+y^2}\big\}.
$$
Thus $`p(0)=\beta,\ p(S)=\Pi`$, using spectral evaluation. For a chosen $`s>0`$ put
$$
 \begin{split}
 D_s(u)&=\frac{(u-s)^2(7s+8u)}{3(s^2+6su+3u^2)},\qquad
 U=T-s S,\qquad V=T+\tfrac52 s I,\\
 W&=L+\operatorname{tr}(T p(T/s))-s,\\
 \chi&=\Psi+(1-4\delta)D_s(t)+\delta\sum_i D_s(x_i)
                             -\operatorname{tr}\big(\Pi U V^{-1}U\big).
 \end{split}                                                              \tag{7}
$$
The test is
$$
 \boxed{\quad V>0,\quad m>0,\quad m-W>0,\qquad
                       (2m-\max(0,W))\chi>W^2 .\quad}                     \tag{8}
$$
The $`D_s`$ terms at positive arguments can be replaced individually by $`u-s-s\log(u/s)`$. This loses the purely algebraic form of the test but can give a stronger lower bound.

## 3. Compact closure

Take the closure of the ordered reference and target data
$$
           (w,\xi,g,\Pi,S,(a_i)_{i>0},(c_i)_{i\ge0},x)
$$
from positive weights as above. This retains angular data at the vertex and successive ratios at the sides without requiring ratios of two zeros to have a single value. All entries are bounded by [F14](F14-PressureError.md) §§1,4 and (1)–(2). The projections onto $`x`$ over limiting reference data are still given by the four vertices, by continuity and approximation of the closed simplex by positive weights. We prove that $`T,\Psi,L`$ have continuous extensions, without requiring $`E`$ itself to extend.

Uniformly over the reference, $`\xi_i/\xi_1\le Cg_i^2`$ for $`i>0`$. Indeed off the vertex regions $`\xi_i\asymp w_i`$ and $`g_1^2\ge 1/3`$, while near vertex zero, $`\xi_i/\xi_0\asymp P^{38/63}g_i^2`$ by [F14](F14-PressureError.md) §4. Thus
$$
        \bar w_i/(1-\bar w_0)\le C g_i^{7/6}\quad(i>0).
                                                                            \tag{9}
$$
Also $`\bar w_i\to0`$ whenever $`w_i\to0`$, by comparison to label zero. As $`t\to0`$,
$$
             z/\sqrt t=\sum_i\sqrt{\bar w_i x_i}\,v_i\longrightarrow0
$$
since every positive limiting $`x_i`$ has $`w_i\to0`$. This handles $`N`$ and the first term of $`\Psi`$. For $`i>0`$ we have $`1/2\le d_i\le2`$. At $`t=0`$ all the corresponding $`K,K'`$ terms in (4) tend to zero. Indeed $`H_i\to0`$, and $`F_iN`$ tends to zero since either $`w_i\to0`$ or every limiting $`v_j`$ with $`x_j>0`$ is orthogonal to $`v_i`$.

For label zero, put $`h=(g_i x_i)_{i>0}`$. Directly from (3),
$$
 N=J^{-1/2}\big(\operatorname{diag}(x_i)_{i>0}-Phh^t/t\big)J^{-1/2},
 \qquad
 F_0 N=\sqrt{w_0}\,\bar w_0\,g h^t J^{-1/2}.
$$
Thus $`\|F_0 N\|\le C H_0`$, since $`g_i x_i/H_0=\bar w_i/((1-\bar w_0)g_i)\le Cg_i^{1/6}`$. Recalling $`\sigma=2/21,\ R_r=-152/875`$, we have
$$
 \begin{split}
 t K(d_0)&=R_r\{(t^{1-\sigma}H_0^\sigma-t)/\sigma-(H_0-t)\},\\
 K'(d_0)F_0 N&=R_r\{t^{1-\sigma}H_0^\sigma F_0 N/H_0-F_0 N\}.
 \end{split}
$$
There are continuous extensions even when $`t`$ or $`H_0`$ is zero, likewise for $`K'(d_0)H_0 F_0`$. For the product with $`B_0`$ the only extra issue is $`t=0,\ H_0>0`$. This forces $`w_0=1`$ in the limit since $`t\ge P H_0`$. Then $`\bar w_0\to1`$, so $`B_0\to l_r=45/19`$ by [F14](F14-PressureError.md) §4. This proves the claimed continuity.

At $`t=0`$ let $`X=\operatorname{diag}(x_i)_{i>0}`$ on the limiting triple. We have $`x_0=0,\ \operatorname{tr}X=1/\delta,\ N=X`$ since any surviving column $`v_i`$ with positive $`x_i`$ is the corresponding coordinate vector. At a nonvertex $`H_0=0`$ and the limiting matrices $`\Pi,S`$ on the inactive coordinate block are $`I/7,(7/15)I`$ by [F18](F18-FaceReduction.md) §3. Hence $`\Psi=0,\ T=(7/15) X`$ and $`m=1-1/(15\delta)=1/6`$. Such limits occur by approaching a nonvertex face with one vanishing label and choosing $`\bar w_i`$ proportional to $`\xi_i^{7/12}`$, which makes the corresponding $`r_i`$ diverge.

At the vertex $`w_0=1`$, put $`D=gg^t,\ d=g^t Xg`$. Then $`F_0=D,\ c_0=1,\ \Pi=\pi_r D+\pi_t(I-D)`$ and $`S=R_r D/(a(1+a))+(7/15)(I-D)`$ by [F14](F14-PressureError.md) §4. The trace term with $`D(X-dI)`$ vanishes. It follows for $`d>0`$ that
$$
           \Psi=-R_r l_r d,\qquad T=(7/15)\operatorname{sym}((I-D)X).
$$
The same formulas hold at $`d=0`$ since then $`DX=0`$. The symmetric matrix $`\operatorname{sym}((I-D)X)+dD/4`$ equals $`(I-D/2)X(I-D/2)`$, positive semidefinite. Thus the sum of negative eigenvalues of $`T`$ is at least $`-7d/60`$, as seen by tracing on the negative spectral subspace. Since $`\Pi:T=(1/\delta-d)/15`$, we conclude
$$
                  m\ge 1/6+(-R_r l_r+1/15-7/60)d\ge1/6 .
$$
The right hand side of (6) tends uniformly to zero as $`t\to0`$, by boundedness and the spectral bounds for $`\Pi`$. Compactness proves F1.

## 4. Removing the target matrix

Use $`A,B_*,Q,R`$ as in [F14](F14-PressureError.md) (4)–(5), evaluating $`Q,R`$ on the reference matrix called $`T`$ there. Thus here
$$
  t\bar P^\#=tB_*B_*^t=N,\qquad A(\bar u-u)=z/t,\qquad
  R=a(1+a)S,\qquad Q+R/(1+a)+S\Pi=\delta I .
$$
The covariance identities follow from the formula with $`h`$ in §3 and $`z=\sqrt P\,J^{-1/2}(h-tg)`$. For a normalized covariance $`C`$, the physical $`i`$-th diagonal divided by $`s_i`$ is $`F_i:C`$, since the rows of $`A^{-1}`$ are $`\sqrt{w_i}v_i^t`$ for $`i>0`$ and their negative sum is $`\sqrt{w_0}v_0^t`$. Hence for the target matrix $`Y`$ of F14,
$$
 \begin{split}
 t\mathcal G&=L+D:Y
            -t^{1-4\delta}(\textstyle\prod_i x_i)^\delta
                                       \mathfrak f(Y)/\mathfrak f(\Pi),\\
 D&=t B_*^t(S+E)B_* .
 \end{split}                                                             \tag{10}
$$
Indeed $`t\bar L^\#=N/(1+a)+t B_*YB_*^t/(a(1+a))`$, while $`L^\#`$ in F14 is $`l(\Pi)`$. For the constant terms use
$$
       \operatorname{tr}N=\sum_i x_i-t-|z|^2/t,\qquad
        t(1-3\delta)+\delta(\operatorname{tr}N+|z|^2/t)=1 .
$$
Adding $`\Pi:T`$ to those terms leaves $`1+\Psi`$. In the $`i`$-th correction this uses the trace with $`l(\Pi)F_i N`$, with no commutation of $`F_i,N`$ assumed.

The symmetric $`D`$ has the spectrum of $`(S+E)N`$ by similarity. In an orthonormal basis the latter matrix is upper triangular with these eigenvalues on the diagonal, by induction starting with a real unit eigenvector. The same diagonal therefore occurs for $`T`$ in that basis. First take $`Y`$ in a matching eigenbasis of $`D`$. Keeping only its diagonal preserves the affine part and can only increase $`\mathfrak f`$, by the determinant bound by products of diagonal entries for both $`Y,I-Y`$. Move that diagonal to the triangularizing basis. This shows it suffices to prove (10) positive with $`D`$ replaced by $`T`$. The minimum of the new affine part is $`m`$. Since $`f(q)=q^\beta(1-q)^\alpha`$ is maximized at $`\beta`$, (6) suffices. For (8) the endpoints with singular $`Y`$ or $`I-Y`$ are covered by $`m>0`$.

For interior matrices take the log ratio of the affine part to the determinant term, multiplied by $`s>0`$. To minimize the portion depending on $`Y`$, use
$$
 s\log u=s\log s+\inf_{\theta\in\mathbb R}
                         (e^\theta u-s-s\theta)\qquad (u>0),
 \qquad G(y)=\min_{0<q<1}\{yq-\log f(q)\}.
$$
The scalar minimizer is $`p(y)`$, so $`G'=p`$. For each $`\theta`$ the matrix minimization reduces to diagonal $`Y`$ in a $`T`$-eigenbasis by the same determinant bound. The resulting objective, apart from constants, is
$$
              F(\theta)=e^\theta L-s-s\theta+
                             s\operatorname{tr}G(e^\theta T/s).
$$
Writing $`j(y)=y p(y)`$ we have $`0<j'<1`$ on the line directly from the radical formula. Consequently $`F'(0)=W`$ and $`F''(\theta)\ge m e^\theta`$, by using $`j'>0`$ on positive eigenvalues, $`j'<1`$ on negative ones. If $`W<m`$ then
$$
 \begin{split}
 \inf_\theta F(\theta)&\ge
    F(0)+\inf_\theta\{W\theta+m(e^\theta-1-\theta)\}\\
 &=F(0)-m\{(1-W/m)\log(1-W/m)+W/m\}\\
 &\ge F(0)-W^2/(2m-\max(0,W)).
 \end{split}                                                            \tag{11}
$$
For $`W\le0`$ use the second derivative of $`(1-y)\log(1-y)+y`$ on $`y\le0`$, bounded by one. For $`0<W<m`$ use $`\log(1-y)\le -2y/(2-y)`$ on $`0<y<1`$, by differentiation.

For $`c=5/2`$ the map $`v\mapsto G(1/v-c)`$ is convex on $`v>0`$. Indeed for $`y=1/v-c`$ this asks for $`2p+(y+c)p'\ge0`$, equivalent by the slope equation to
$$
             \frac{\beta}{p}+\frac{\alpha(1+p)}{(1-p)^2}-c
                      =\frac{(2-p)(5p-1)^2}{10p(1-p)^2}\ge0 .
$$
For each eigenvalue $`b>-c`$ of $`S`$ the scalar tangent inequality in $`v`$ gives
$$
 G(y)\ge G(b)+p(b)(y-b)-p(b)(y-b)^2/(y+c).
$$
The displayed inequality holds also for $`b\le-c`$ and $`y>-c`$, since the sum of the last two terms is $`p(b)(y-b)(b+c)/(y+c)\le0`$ and $`G`$ is increasing. Multiply by squared overlaps between the two orthonormal eigenbases, with $`y`$ running over eigenvalues of $`T/s`$, and sum. This proves
$$
          s\operatorname{tr}G(T/s)\ge s\operatorname{tr}G(S)
                            +\Pi:U-\operatorname{tr}(\Pi U V^{-1}U).
$$
Here $`V>0`$ is exactly the required condition on $`y`$, and
$`\operatorname{tr}G(S)=\Pi:S-\log\mathfrak f(\Pi)`$.

Insert this last inequality into (11), restoring $`s\log s`$ and the target-independent determinant factors in (10). By (2) the lower bound for the scaled log ratio is
$$
 \Psi+(1-4\delta)D_s^*(t)+\delta\sum_i D_s^*(x_i)
         -\operatorname{tr}(\Pi U V^{-1}U)-W^2/(2m-\max(0,W)),
 \qquad D_s^*(u)=u-s-s\log(u/s).
$$
For $`u>0,\ D_s^*(u)\ge D_s(u)`$. Scale to $`s=1`$, where the difference vanishes at one with derivative
$`(u-1)^5/[u(3u^2+6u+1)^2]`$. This proves F2.

## 5. Equality and the implication for maximizers

For clarity we record the behavior at equality for the choice $`s=1`$. Use $`u=x-\mathbf1`$ here, with $`c^{\,w}\cdot u=0`$. Set
$$
 \begin{split}
 b&=w\cdot u,\quad h_i=(w_i/s_i)(b-u_i),\quad
 N_1=\sum_i u_i v_i v_i^t,\quad
 E_1=\frac{K''(1)}{a(1+a)}\sum_i c_i h_i F_i,\quad
 U_1=\operatorname{sym}(S N_1)+E_1 .
 \end{split}
$$
The coefficients of $`h_i`$ are bounded even at the vertex, since
$`b-u_i=\sum_{j\ne i}w_j(u_j-u_i)`$. Exactly $`t=1+b,\ H_i=t+h_i,\ z=\sum_i\sqrt{w_i}u_i v_i,\ N=I+N_1-zz^t/t`$. Hence $`U=U_1+O(|u|^2)`$ and
$$
 \begin{split}
 \Psi&=\Psi_2+O(|u|^3),\\
 \Psi_2&=-z^t S(\Pi+(a+ka(1+a))I) z\\
 &\quad+K''(1)\sum_i c_i\big\{h_i^2(b_i^*+k(w_i-1/4))/2
              +h_i\operatorname{tr}\big(l(\Pi)F_i(N_1-(b+h_i)I)\big)\big\}.
 \end{split}
$$
Indeed $`K(1)=K'(1)=0,\ d_i-1=h_i/t`$. Uniformly near equality,
$$
 \begin{split}
 W&=\operatorname{tr}(S p'(S)U_1)+O(|u|^2),\\
 \chi&=\Psi_2+\tfrac12\big\{(1-4\delta)b^2+\delta\sum_i u_i^2\big\}
            -\operatorname{tr}\big(\Pi U_1 (S+\tfrac52 I)^{-1}U_1\big)
              +O(|u|^3).
 \end{split}                                                            \tag{12}
$$
For $`\chi`$ require $`S+\tfrac52 I`$ uniformly positive definite. The formula for $`W`$ has the following global version at $`s=1`$,
$$
 -\tfrac5{16}\operatorname{tr}U^2
       \le W-\Psi-\operatorname{tr}(S p'(S)U)\le0 .
$$
This follows from $`-5/8\le j''\le0`$ in the scalar Taylor formula, again summing with squared overlaps. Thus (8) can be tested using quantities vanishing to the corresponding orders at equality.

To prove F3 let $`N`$ now denote any global maximizing body. By [F14](F14-PressureError.md) §§1,6 such bodies exist, are references, and their paired weights obey the two-sided constraints there. At strictly ordered reference points, $`\mathcal G`$ is nonnegative also when $`\bar w=w`$, by continuity in positive weights for each fixed target matrix. Indeed the feasible two-sided set at the point is convex, being cut out by linear inequalities, and contains at least two distinct positive vectors, for example the normalized first and second powers of $`\xi`$. Strict positivity away from equality follows by hypothesis and F2. Ties in the reference dual coordinates are null. In [F14](F14-PressureError.md) (8) the pressure error is zero by stationarity. Therefore
$$
             0\ge(\Omega(M)-\Omega(N))/\Omega(M)
                  =\int \rho v_*\,\mathcal G\,du\ge0
$$
in that notation. Both density factors are positive. Thus the paired weights agree almost everywhere, hence everywhere in dual space by continuity and the change of variables of [F14](F14-PressureError.md) §3.

The gradients of the two shifted log supports on the open simplex therefore agree. Their difference is constant, zero by continuity and unit intercepts at the vertices. Equality of log supports determines the bodies. Indeed the coordinatewise logarithms of positive points of either body form a relatively closed downward closed convex set in $`\mathbb R^4`$, by unconditionality, convexity and the coordinatewise arithmetic-geometric mean inequality. Its separating covectors are nonnegative, so they can be normalized to the closed probability simplex. The support at a boundary weight is the continuous extension from positive weights, by approximation using any one finite point near the supremum for the lower bound and nonpositive log coordinates for the upper bound. This gives equality by separation, then closure and symmetry in the original coordinates.

## 6. Inputs and limits

* Note [J1](J1-Stationary.md) (1) and J1, stationary class in the original cube.
* Note [F14](F14-PressureError.md) §§1–4,6, reference properties, formula, exact identity, limits and ratio bounds.
* Note [F18](F18-FaceReduction.md) §§2–3, nonvertex inactive block of the reference.
* Note [F22](F22-FixedRoot.md) F2, existence of a reference stationary in the specified neighborhood.

The two tests are sufficient. Failure at a point need not give a feasible maximizing rival. This paper does not verify either test over the entire remaining compact region, nor infer global optimality or uniqueness for the enclosed root.

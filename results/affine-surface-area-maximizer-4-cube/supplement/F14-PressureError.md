# Note F14. An upper comparison with a prescribed weight and a pressure error bound

## 1. Question and statements

Take $`K=[-1,1]^4`$ and $`A_*=\max_{N\subseteq K}\Omega(N)`$ over all nonempty compact convex subsets, with generalized affine area zero on thin sets and no volume term. We give a sufficient uniqueness test using one reference. It can be applied also to trial bodies which do not solve the pressure equation. The condition to be proved in the remaining region uses only the first two derivatives of a log support. In contrast with the local construction of Note [F13](F13-CapFlux.md) it has no cutoff to choose.

Write $`w`$ for the open probability simplex of four weights. In a chart omitting $`w_j`$ let $`u`$ be the remaining triple, $`e=(1,1,1)^t,\ x=u-e/4,\ s=1-w_j=e\cdot u,\ y=u/s`$. Use
$$
  \alpha=4/5,\quad \beta=1/5,\quad b=3/5,\quad k=4b,\qquad
  a=1/5,\quad B=a+1/2=7/10,\quad \delta=\beta-ba=2/25.
$$
This shift $`a`$ is outside the range used for the sign estimates in Note [F11](F11-ShiftedDual.md) and F12. The needed comparisons at this shift are proved below.

A **reference** is an unconditional body $`M`$ with unit intercepts, invariant under coordinate permutations. Write
$$
 F(w)=\max_{X\in M,\ X_i>0}\sum_i w_i\log X_i,\quad H=\sum_i w_i\log w_i,\quad
 U=F'',\quad G=H'',\quad P=G^{-1}=\operatorname{diag}u-uu^t .
$$
Use the following assumptions, with fixed bounds for uniform assertions.

* There is $`c>0`$ such that $`cG\le U\le (1-c)G`$. The function $`F-H/2`$ is $`C^4`$ through all faces away from the vertices, with bounds on closed regions outside the chosen vertex neighborhoods.
* Near each vertex, in the chart omitting its coordinate, for some fixed $`0<\nu\le2/9`$ and a bounded constant $`c_M`$ common to the three entries and all vertices,
$$
              \partial_i F=\tfrac12\log u_i-\tfrac5{18}\log s
                                    +c_M+O_*(s^\nu).                      \tag{1}
$$
The bound holds under up to three $`s\partial_s`$ and angular derivatives in the ordinary $`y`$-simplex variables, up to its sides. The vertex neighborhoods have fixed size. One may require the free and vertex bounds on overlapping sets.

All first-order stationary bodies in Note [J1](J1-Stationary.md) (1), including every global maximizer, are references with uniform bounds by Note [J1](J1-Stationary.md), J2, Q4 and the expansions Note [F11](F11-ShiftedDual.md) (10)–(11). The target $`N`$ in the exact identity can be any unconditional body with unit intercepts. Bars refer to this target. Pair at the same dual coordinate $`p=d_x(F+aH)`$, with $`p_j=0`$ understood when listing four entries.

**F1.** The gap $`A_*-\Omega(M)`$ can be tested using the exact comparison (8) below. Its first term uses an explicit algebraic comparison $`\mathcal G`$ at the paired data, and its second term is linear in the weight displacement with coefficient determined by the error in the pressure equation of $`M`$. The pressure term vanishes for stationary $`M`$. The comparison before including this error is affine in the target Hessian minus a determinant product.

**F2.** Uniformly on the reference caps $`1-\max_i w_i\le\epsilon`$ for sufficiently small $`\epsilon>0`$, one has $`\mathcal G\ge c_0\mathcal D`$ for the discrepancy (4), with $`c_0>0`$. This holds for all the target weights above with the full target matrix interval, also for nonstationary references. No transition annulus is needed.

**F3.** Suppose for some $`0<\gamma\le1`$ the reference passes the following test throughout the simplex, or just on its remaining region after decreasing $`\gamma`$ to at most $`c_0`$,
$$
 \boxed{\quad
       \mathcal G\ge\gamma\mathcal D,\qquad
       (z_i/z_l)^{7/12}\le\bar w_i/\bar w_l\le (z_i/z_l)^{7/2}
          \quad\text{whenever }z_i>z_l,\qquad 0\le Y\le I .
       \quad}                                                            \tag{2}
$$
Here $`z_i`$ are the four normalized exponentials in §2. Require the inequality for every point with strictly ordered $`z_i`$, every interior target weight vector satisfying the listed constraints, and every indicated independent target matrix $`Y`$. It then follows for **every** global maximizing $`N`$ that
$$
       0\le A_*-\Omega(M)\le C\eta^2/\gamma,\qquad
                         d_H(M,N)\le C\eta/\gamma .                       \tag{3}
$$
Here $`\eta`$ is the sup norm of the radial primitive in (7), bounded by $`C\sup_w(1-\max_i w_i)^{1-\nu}|r(w)|`$ for the interior pressure error $`r`$. Constants $`C`$ depend only on the fixed reference bounds and the original cube.

Thus one stationary reference passing (2), or even any sequence of uniformly controlled references passing (2) with $`\eta/\gamma\to0`$, suffices for uniqueness. No proof that such references exist is given. The quantifiers in (3) use the full global maximization problem.

## 2. Formula for the test

Set
$$
      V=U+aG,\quad \psi=(F+aH)^*\ \text{in }x,\quad
      v=e^{-k\psi},\quad x=d_p\psi,\quad L=d_p^2\psi=V^{-1},\qquad
      z_i=\frac{\exp(p_i/B)}{\sum_l\exp(p_l/B)} .
$$
Here $`z`$ denotes the normalized exponentials, different from the argument of $`\Phi`$ in Note [F13](F13-CapFlux.md). Use $`Z_*=(x,L-kxx^t)`$ for that argument, so that
$$
              \Phi(Z_*)=(\det P)^{-\alpha-ba}
                           \det(P-aL)^\alpha\det((1+a)L-P)^\beta .
$$
Use (2) of Note [F13](F13-CapFlux.md) with the present $`a,\delta`$,
$$
 \pi(t)=\frac{a(1-t)}{a+t},\quad l(q)=\frac{a+q}{a(1+a)},\quad
 S(t)=\frac{\beta(1+a)}{1-t}-\frac{\alpha a}t,\quad
 Q(t)=\delta-S(t),\quad R(t)=(a+t)S(t).
$$
Subscripts $`r,t`$ denote values corresponding to $`t_r=2/9,\ t_t=1/2`$. Thus $`\pi_r=7/19,\ \pi_t=1/7,\ l_r=45/19,\ R_r=-152/875`$. Write $`f(q)=q^\beta(1-q)^\alpha,\ \mathfrak f(Y)=\det f(Y)`$.

Omit a largest weight of $`M`$. Put $`D_u=\operatorname{diag}\sqrt u,\ J=I-\sqrt u\,\sqrt u{}^t,\ A=J^{-1/2}D_u^{-1}`$, using componentwise vector roots. Denote congruence with $`A`$ by a superscript $`\#`$. We have $`P^\#=I`$. Take
$$
 \begin{split}
   T&=(L^\#)^{-1}-aI,\qquad \Pi=\pi(T),\qquad
                 \widehat\Phi=(\prod_i w_i)^\delta\mathfrak f(\Pi),\\
   r_i&=\bar w_i/w_i,\quad X=\operatorname{diag}(r_i)_{i\ne j},\qquad
   B_* =J^{-1/2}X^{1/2}\bar J^{1/2},\\
   \bar P^\#&=B_* B_*^t,\qquad \bar L^\#=B_*l(Y)B_*^t,\quad 0\le Y\le I,\\
   \mathcal D&=\frac{\sum_{i=1}^4 (r_i-1)^2+\|Y-\Pi\|^2}{1+\sum_{i=1}^4 r_i}.
 \end{split}                                                            \tag{4}
$$
Matrix norms are Frobenius. The test allows the entire interval $`\bar P/(1+a)\le\bar L\le\bar P/a`$. Directly $`\Phi`$ equals $`\widehat\Phi`$ times a positive constant depending only on $`a`$.

Set
$$
 \begin{split}
  \mu&=1-2\delta=21/25,\qquad \sigma=\delta/\mu=2/21,\qquad
  K(d)=R_r\{(d^\sigma-1)/\sigma-(d-1)\},\\
  c_*&=f(\pi_r)f(\pi_t)^2\exp(-3\delta c_M/(a+2/9)),\qquad \kappa=3/19,\\
  A_j&=c_* \left(\prod_i z_i\right)^\delta z_j^2(1-z_j)^\kappa,\qquad
  b_j^*=\big[(4\delta+\kappa+2)z_j-\delta-2\big]/B .
 \end{split}
$$
For each $`j`$ evaluated in its own chart put $`s_j=1-w_j,\ \bar s_j=1-\bar w_j,\ d_j=\bar s_j/s_j,\ L_j=e^t L e,\ \bar L_j=e^t\bar L e`$. These last entries use the covariance matrices in that chart, transformed linearly from the chart of (4). Our comparison is
$$
 \begin{split}
  \mathcal G={}& 1+d\log\Phi(Z_*)[\bar Z_*-Z_*]-\Phi(\bar Z_*)/\Phi(Z_*)\\
  &+\sum_{j=1}^4\frac{A_j}{\widehat\Phi}
       \left\{K(d_j)\big[b_j^*+k(\bar w_j-1/4)\big]
          +d_j K'(d_j)\left(\frac{\bar L_j}{\bar s_j}-\frac{L_j}{s_j}\right)
       \right\}.
 \end{split}                                                            \tag{5}
$$
The first line equals
$$
  1-3\delta+Q(T):\bar P^\#+R(T):\bar L^\#
       +(Q(T)-kR(T))[A(\bar u-u),A(\bar u-u)]
       -(\prod_i r_i)^\delta\mathfrak f(Y)/\mathfrak f(\Pi)
$$
by differentiation, as in Note [F12](F12-WeightTest.md) (6). In particular (2) uses only algebraic operations and rational powers of the data $`w,z,T,c_*`$ and target variables, allowing positive matrix roots. For testing plain nonnegativity in (5) at fixed paired weights the scalar elimination of Note [F12](F12-WeightTest.md) §4 applies with updated affine coefficients. The quadratic remainder in (2) is an additional requirement.

## 3. Pressure error and exact identity

Use the normalized area law $`\rho\,du`$ of $`M`$, and define
$$
 \begin{split}
 \Omega(M)\rho&=16 e^{k(F-x\cdot dF)}(\det P)^\beta
                                  \det U^\alpha\det(G-U)^\beta,\\
 R_0&=\alpha U^{-1}-\beta(G-U)^{-1},\qquad
 b_0=kx+\rho^{-1}\operatorname{div}(\rho R_0),\\
 r&=k+\rho^{-1}\operatorname{div}(\rho b_0).
 \end{split}                                                            \tag{6}
$$
The divergence of a matrix acts row by row. The displayed scalar $`r`$ is distinct from the ratios $`r_i`$. Split the open simplex by its largest entry and omit that entry. Along $`u=s y`$ in its piece, let
$$
      s_*(y)=(1+\max_i y_i)^{-1},\qquad
      D(s,y)=\frac{\displaystyle\int_s^{s_*(y)} t^2\rho(t y)r(t y)\,dt}
                      {s^2\rho(s y)},\qquad \eta=\sup |D(s,y)| .         \tag{7}
$$
A tie of largest entries is null. Put $`v_*=\bar v/v`$. The identity is
$$
      \boxed{\quad \frac{\Omega(M)-\Omega(N)}{\Omega(M)}
            =\int \rho v_* \{\mathcal G+D(s,y)y^t V(\bar u-u)\}\,du .
              \quad}                                                     \tag{8}
$$

Here are pressure and boundary details. The area formula in (6) and $`16v\Phi\,dp=\Omega(M)\rho\,du`$ follow as in Note [F11](F11-ShiftedDual.md) §2 and [F12](F12-WeightTest.md) §2 from Note [Lat-L1](Lat-L1-LogBlocks.md) (66)–(67). This change of variables works also on the target using a.e. Hessians. In fact both log supports are continuous on the closed simplex, between $`H`$ and zero, and the Hessian bounds $`0\le U\le G`$ hold locally a.e. with locally Lipschitz first derivatives. The shift $`aH`$ makes the maps onto dual space by the inward entropy derivative, and locally bi-Lipschitz in the interior. This justifies inversion and (4). In particular $`4^{-k}\le v_*\le4^k`$.

For smooth $`h`$ vanishing at all vertices we claim
$$
    \int\rho\{k(h-x\cdot dh)+R_0:h''\}\,du=\int \rho r h\,du,\qquad
                |r|\le C s^{\nu-1}\quad(w_j\text{ largest}).             \tag{9}
$$
At a vertex (1) gives
$$
 \begin{split}
   (R_0)_{il}&=r_t^0 u_i{\bf1}_{i=l}
          +(u_i u_l/s)\{r_r^0-r_t^0+O_*(s^\nu)\},\\
   \rho&=c'_M s^{-2}(y_1 y_2 y_3)^{-1/2}(1+O_*(s^\nu)),\\
   (b_0)_i&=y_i\{r_r^0-3r_t^0/2+O_*(s^\nu)\},
   \qquad r_t^0=6/5,\quad r_r^0=117/35 .
 \end{split}                                                            \tag{10}
$$
Here $`c'_M`$ is bounded above and below by positive constants, and the star errors allow two derivatives in the first two lines and one in the last. To verify the first line, $`sU`$ is $`\operatorname{diag}(1/(2y_i))-(5/18)ee^t+O_*(s^\nu)`$, with the opposite rank-one term for $`s(G-U)`$. Factor out the diagonal singularity on one side before inversion. The remaining matrix is uniformly invertible even on the sides by the rank-one formula. Subtracting the inverse of the pure diagonal leaves terms with a factor $`y_i y_l`$, by the resolvent identity twice. Inverting the constant rank-one perturbations gives the displayed coefficients.

For the density, (1) and the vertex value zero give $`F-x\cdot dF`$ equal to $`(\sum_i\log u_i)/8-(5/24)\log s`$ plus a constant and $`O_*(s^\nu)`$. Indeed the terms in $`F-u\cdot dF`$ are $`O_*(s)`$, by radial integration of (1). The determinants after multiplication by $`\prod_i u_i`$ have positive constant limits with $`O_*(s^\nu)`$ errors by the same rank-one calculation. This proves the second line of (10). The normalizing area is bounded below using the central region and the matrix bounds, and above by $`A_*`$. For the divergence, the diagonal part contributes $`r_t^0(1-y_i)/2`$ and the rank-one term contributes $`(r_r^0-r_t^0)y_i`$. The constant cancels against $`-k/4`$. Differentiating the errors leaves the factor $`y_i`$ as in (10), since differentiation hitting $`u_l`$ or its inverse square-root density in the $`l`$ direction uses only that factor. The leading field $`\rho_{\rm lead} y`$ has zero divergence because $`\rho_{\rm lead}`$ is homogeneous of degree $`-2`$. The remaining divergence divided by $`\rho`$ is $`O(s^{\nu-1})`$.

On free faces away from the vertices the same diagonal factorization gives $`(R_0)_{il}=r_t^0 u_i{\bf1}_{i=l}+u_i u_l O(1)`$ with bounded derivatives of the coefficient through order two, omitting a coordinate bounded below. The density there is $`(\prod_{i=1}^3 u_i)^{-1/2}`$ times a positive function with two bounded derivatives and uniform positive lower bound. Again $`r_t^0/2=k/4`$ gives $`(b_0)_i=u_i O(1)`$ with one derivative of the coefficient. Thus $`r`$ is bounded there. This also proves uniformly on each largest-weight piece
$$
       s^2\rho(sy)\asymp (y_1 y_2 y_3)^{-1/2}.
$$
It implies the bound for $`\eta`$ after (3).

Integrate twice by parts outside fixed small vertex caps, first truncating free faces. The normal rows and components just estimated give vanishing face terms by the integrated inverse square roots. The caps have boundary area element a constant times $`s^2 dy_1dy_2`$. Their flux terms vanish as $`s\to0`$ by (10), since $`R_0=O(s),\ b_0=O(1)`$ and $`h=O(s)`$. This proves (9). For stationary $`M`$, compactly supported interior tests give $`r=0`$ by Note [F11](F11-ShiftedDual.md) (8).

For a general target use $`h=(v_*-1)/k`$ pulled back to the reference simplex. The proof of Note [F12](F12-WeightTest.md) §3 works at the present shift, as can be checked as follows. In differences of dual entries we have
$`p_i-p_l=\log(X_i/X_l)+a\log(w_i/w_l)`$
for the optimizing point with $`w_i\le X_i\le1`$, and likewise on the target. Near vertex $`j`$ use (1) and $`(1+a)\log\bar w_i\le p_i-p_j`$ to obtain
$$
       \bar w_i\le C s^{19/54} y_i^{7/12}\quad(i\ne j).
                                                                         \tag{11}
$$
Off the vertex regions use $`\bar w_i\le C w_i^{7/12}`$ by the free-face bounds. Thus $`B_0=1+\sum_i r_i`$ is integrable against $`\rho`$, uniformly, by (10) and the exponents $`19/54>0,\ 7/12>1/2`$. The function $`h`$ tends to zero at the vertices by the two optimizing inequalities for the Legendre transforms. As in [F12](F12-WeightTest.md) (5), using $`d_*=\bar u-u`$,
$$
 \begin{split}
 dh&=-v_* V d_*,\\
 -k^{-1}(\log v_*)''&=V(\bar L-L)V+(\partial V)d_*,\\
 |dh|+\|P^{1/2}h''P^{1/2}\|&\le C B_0 .
 \end{split}                                                            \tag{12}
$$
Indeed $`V=B\operatorname{diag}(1/u_i)+O(1/s)`$ with first derivative $`O(1/s^2)`$ of the remainder by (1), and with smooth remainder off the vertex regions. For this formula $`B`$ is the scalar shift plus $`1/2`$. Also $`\bar P\le B_0 P`$ by the minimum formula for variances, and $`d_*^t P^{-1}d_*\le B_0`$. This yields (12), including the gradient square with the $`P`$ normalization. Contract toward the center and smooth as in [F12](F12-WeightTest.md) §3. The integrable majorants use $`s^{19/54-7/12}\sum u_i^{7/12-1}`$ near vertices, stable under these displacements, and the boundary values at the vertices converge to zero. Subtract the affine vertex interpolant before using (9) and pass to the limit by local $`L^1`$ convergence of derivatives and the common majorants, also using $`r\in L^1(\rho\,du)`$. This proves (9) for $`h`$.

The perspective derivative in direction $`\bar v-v`$, divided by $`\Omega(M)`$, is the left integrand in (9) minus $`\operatorname{div}(\rho L dh)`$, by the local change of variables Note [F11](F11-ShiftedDual.md) (9). This uses no stationarity of $`M`$. The last field equals $`-\rho v_*d_*`$. Its flux through $`w_i=\epsilon`$ tends to zero. Off vertices use $`O(\epsilon^{7/12-1/2})`$, and near vertices the bound is a constant times
$`\epsilon^{7/12-1/2}\int_\epsilon^1 s^{19/54-7/12-1/2}\,ds=o(1)`$
as in Note [F12](F12-WeightTest.md) §3. The differential is integrable by the matrix bounds and (12), since its increments of $`P,L`$ are $`\bar P-P+d_*d_*^t,\ \bar L-L-kd_*d_*^t`$ when differentiating along the affine chord in $`Z_*`$.

Consequently, using only the first line of (5) for now, the normalized area difference is its integral against $`\rho v_*`$ minus $`\int\rho r h`$. Integrate $`h(s y)`$ from zero using (12) along the segments in (7). Fubini gives
$$
            \int \rho r h=-\int \rho v_* D(s,y)y^t V d_* .
$$
Absolute integrability follows by the same bound on (7) with $`|r|`$ and (12). This gives (8) up to the extra terms in (5), which have zero integral by §4.

## 4. No cutoff and the vertex limit

In the chart omitting $`j`$, $`\partial_e\log A_j=b_j^*`$. Indeed $`\partial_e\log z_i=z_j`$ divided by $`B`$ for $`i\ne j`$, and $`\partial_e\log z_j=-(1-z_j)/B`$. Thus the $`j`$-th summand on the second line of (5), multiplied by $`\bar v\widehat\Phi`$, is
$$
                        \operatorname{div}_p(\bar v A_j K(d_j)e).          \tag{13}
$$
As at Note [F13](F13-CapFlux.md) (3), this uses the local a.e. chain rule.

We verify that $`A_j/\widehat\Phi`$ is uniformly bounded. Near vertex $`j`$, let $`\theta=(a+2/9)/B=38/63`$. By (1), uniformly up to the sides,
$$
         z_i/z_j=e^{c_M/B}s^\theta y_i(1+O(s^\nu))\quad(i\ne j).
$$
Also $`T=T_0+O(s^\nu)`$ in (4), with $`T_0=t_r nn^t+t_t(I-nn^t),\ n=\sqrt y`$, by congruence in (1). Thus $`A_j/\widehat\Phi\to1`$, since $`(3\delta+\kappa)\theta=3\delta`$ and $`(3\delta+\kappa)/B=3\delta/(a+2/9)`$. On this cap $`A_i/A_j=O(s^{\theta(2-\kappa)})`$ for $`i\ne j`$. Off all caps $`z_i\asymp w_i`$ by the free-face estimates. This proves boundedness. Both the vector in (13) and its divergence are integrable, since $`|K|+d|K'|\le C(1+d)`$, $`L_j/s_j,\bar L_j/\bar s_j\le1/a,\ d_j\le\max_i r_i`$, and $`\bar v\widehat\Phi\,dp`$ is comparable to $`\rho\,du`$. Cut off at infinity to obtain zero integral. This completes F1.

In the same vertex $`j`$ limit,
$$
       b_j^*+k(\bar w_j-1/4)\longrightarrow 3\delta l_r+3k/4=l_r .
$$
Write $`E=nn^t,\ d=d_j=n^t Xn,\ \bar n=X^{1/2}n/\sqrt d,\ q=\bar n^tY\bar n`$. Exactly $`\bar L_j/\bar s_j=(1-\bar s_j)l(q)`$ and $`L_j/s_j\to l_r`$. In (4), replacing $`B_*`$ by $`X^{1/2}`$ in its two congruences costs $`O((s+\bar s_j)\operatorname{tr}X)`$, while $`|A d_*|^2\le C(s+\bar s_j\operatorname{tr}X)`$. This is the calculation of Note [F13](F13-CapFlux.md) §3. Hence
$$
      \mathcal G=\mathcal H+o(1+\operatorname{tr}X),\qquad
 \begin{split}
 \mathcal H={}&1-3\delta+\delta d+l_r K(d)+R_r d^\sigma(l(q)-l_r)\\
          &+\operatorname{tr}((I-E)W)
                     -(\det X)^\delta\mathfrak f(Y)/\mathfrak f(\Pi_0),\\
 W={}&X^{1/2}C(Y)X^{1/2},\qquad
 C(q)=\delta\{(1+2a)l(q)-1\}=(1+35q)/75,\qquad
 \Pi_0=\pi(T_0).
 \end{split}                                                            \tag{14}
$$
Here $`Q_r+R_r l_r=\delta,\ S_t=2\delta,\ R_r+K'=R_r d^{\sigma-1}`$ combine the terms as in [F13](F13-CapFlux.md) (10), and $`3\delta<1`$. This estimate uses (11) and holds uniformly for all the allowed $`\bar w,Y`$. Indeed all contributions $`i\ne j`$ in (13) after normalization are $`o(1)`$, since $`s_i,\bar s_i\to1`$.

The difference in (14) also tends to zero with its first two derivatives in independent diagonal $`X`$ and symmetric $`Y`$ on a small fixed neighborhood of $`I,\Pi_0`$. There $`d`$ stays bounded away from zero, $`\bar s_j=sd`$, and $`A d_*=\sqrt s\,J^{-1/2}(X-I)n`$. The ratios $`\bar L_i/\bar s_i`$ for $`i\ne j`$ have uniformly bounded derivatives there by expressing $`\bar L`$ in the $`j`$ chart and transforming linearly. This proves the claimed convergence by smoothness of the remaining factors.

## 5. Strict quadratic lower bound in (14)

We give the model argument at full strength of the correction. The uncorrected Hessian shortcut of Note [F13](F13-CapFlux.md) §5 need not work at this shift.

Use any unit $`n`$ with nonnegative components, nonnegative diagonal $`X`$, and $`0\le Y\le I`$. At $`d=0`$ read the term with $`d^\sigma`$ as zero. First let $`X>0`$. Set
$$
             h_*^2=\frac{\det X\,\det C(Y)}{d C(q)\delta^2},\qquad h_*\ge0 .
$$
Since $`C`$ is positive affine and $`n^tWn=d C(q)`$, the determinant of the compression of $`W`$ to $`n^\perp`$ is $`\det W\,n^tW^{-1}n\ge\delta^2 h_*^2`$. Thus its trace is at least $`2\delta h_*`$. With $`g=f/C^\delta`$ one has
$$
       (\log g)'=\frac{(1-7q)(1+23q)}{5q(1-q)(1+35q)},\qquad
       (\log g)''\le-(\beta-\delta)/q^2-\alpha/(1-q)^2 .
$$
In particular the maximum is at $`\pi_t`$. In an orthonormal basis starting with $`\bar n`$, sum the scalar tangent bounds for $`\log g`$ at $`q,\pi_t,\pi_t`$, using squared overlaps with the eigenvectors of $`Y`$. The linear terms cancel, and the second derivative bound gives
$$
 \det g(Y)\le g(q)g(\pi_t)^2
    \exp\big(-c_1\|Y-\pi_t I-(q-\pi_t)\bar n\bar n^t\|^2\big)              \tag{15}
$$
for a fixed $`c_1>0`$, extending by continuity. As $`C(\pi_t)=\delta`$, this implies
$$
 \begin{split}
 (\det X)^\delta\mathfrak f(Y)/\mathfrak f(\Pi_0)
    &\le d^\delta h_*^{2\delta} f(q)/f(\pi_r)\\
    &\le 2\delta h_*+\mu d^\sigma (f(q)/f(\pi_r))^{1/\mu}\\
    &\le 2\delta h_*+\mu d^\sigma+R_r d^\sigma(l(q)-l_r).
 \end{split}                                                            \tag{16}
$$
The middle step is weighted arithmetic-geometric mean. In the last, $`f^{1/\mu}=q^{5/21}(1-q)^{20/21}`$ has strictly negative second derivative in the interior, of the sign of $`100q^2-40q-80`$. After normalization its tangent at $`\pi_r`$ is $`1+R_r(l(q)-l_r)/\mu`$.

It follows that
$$
         \mathcal H\ge \mu[1+\sigma(d-1)-d^\sigma]+l_r K(d)\ge0.            \tag{17}
$$
This passes to singular $`X`$. Equality requires $`d=1`$, where (16) still holds by continuity. Thus $`q=\pi_r,\ h_*=1`$, so $`X`$ is invertible. The equality conditions in (15) and the compression bounds give $`Y\bar n=\pi_r\bar n,\ Wn`$ parallel to $`n`$, and the transverse block of $`W`$ equal to $`\delta I`$. As $`Wn=C(\pi_r)Xn`$, we have $`Xn=n`$, hence $`Y=\Pi_0,\ X=I`$. These data give equality. Also $`\mathcal H\ge c_2\operatorname{tr}X`$ for large trace, uniformly. In (14), $`\delta d+l_r K(d)=Q_r d+O(1+d^\sigma)`$ with $`Q_r>0`$. The transverse term is at least $`(\operatorname{tr}X-d)/75`$, and the determinant ratio is $`O((\operatorname{tr}X)^{3\delta})`$.

To verify strict positivity of the Hessian at equality, consider a straight line in $`X,Y`$ there with zero second variation of $`\mathcal H`$. Each nonnegative slack in (15)–(17) and the trace and compression bounds is $`o(t^2)`$ in the line parameter $`t`$, since all multiplying factors are strictly positive at equality. Dots denote derivatives at zero. Thus
$`\dot d=\dot q=0`$, by strict scalar curvatures, and $`\dot h_*=0`$ by the strict quadratic gap of arithmetic-geometric mean in the difference of its two arguments near one. Also
$$
   Y=\pi_t I+(q-\pi_t)\bar n\bar n^t+o(t) .
$$
We have $`\dot W=0`$. Indeed the radial entry $`d C(q)`$ has derivative zero. The radial-transverse block has derivative zero by the Cauchy–Schwarz slack, using the Schur formula for $`n^t W^{-1}n`$ in terms of this block. The transverse determinant has derivative zero by the compression bound with slack $`o(t^2)`$, and the two transverse eigenvalues differ by $`o(t)`$ by the trace bound, whose slack relative to twice the square root of that determinant is the squared difference of their square roots. Thus the transverse derivative vanishes as well. Now $`Wn=C(q)Xn+o(t)`$ forces $`\dot X n=0`$, so $`\dot{\bar n}=0,\ \dot Y=0`$, and finally $`\dot X=0`$ from $`\dot W=0`$ and $`C(\Pi_0)>0`$. This proves the strict Hessian assertion.

Compactness in $`n`$, strictness on bounded sets off equality and the linear lower bound at infinity now give a uniform bound of the form (6) in Note [F13](F13-CapFlux.md) for the model. Transfer by (14) and its two-derivative version. The actual equality point $`I,\Pi`$ tends uniformly to $`I,\Pi_0`$. At that point (5) and its first derivatives in $`X,Y`$ vanish, since $`K(1)=K'(1)=0`$ and the two ratios multiplying $`d_j K'(d_j)`$ coincide. Taylor's formula near equality and (14) elsewhere prove F2. The fourth ratio in (4) causes no problem, since $`|r_j-1|\le s\max_{i\ne j}|r_i-1|/(1-s)`$.

## 6. Transfer to actual global maximizers

Existence and positivity follow from Note [MP1](MP1-MountainPass.md) §2 and the inscribed ball. For a global maximizer $`N`$, Note [J1](J1-Stationary.md) and J2 give all the reference properties. For the optimizing point $`X`$ at the target, its normalized supporting covector has entries $`\bar w_i/X_i`$. Permuting any two entries of the point cannot increase this supporting functional. Thus the two lists have compatible weak orders. The differences of $`p_i`$ are the corresponding differences of
$`(1+a)\log X_i+a\log(\bar w_i/X_i)`$.
This gives exactly the bounds on the paired target weights in (2), since $`B/(1+a)=7/12,\ B/a=7/2`$. This repeats the necessary direction of Note [F12](F12-WeightTest.md) (10) at our shift. Tied entries of $`p`$ form a null set.

For this target the ratios $`r_i`$ are bounded above and below uniformly. Indeed the dual differences put both weights near the same vertex by (11) in both directions. There, subtracting (1) at the paired arguments gives
$$
            B\log(\bar u_i/u_i)=\tfrac5{18}\log(\bar s/s)+O(1).
$$
Exponentiate and sum with weights $`y_i`$ to obtain the bounds since $`B>5/18`$. On the remaining closed regions away from all vertices, the free-face estimates give $`w_i\asymp z_i\asymp\bar w_i`$. These arguments are uniform for the asserted bounds. In particular (4) controls the sum of squares in its numerator up to a uniform factor.

Use $`\mathcal E=\int \rho\mathcal D\,du`$. The first line of (12) and the form of $`V`$ give $`|Vd_*|\le C\max_i|r_i-1|`$. From (8) and (2),
$$
  0\le \frac{A_*-\Omega(M)}{\Omega(M)}
      \le C\eta\sqrt{\mathcal E}-c_3\gamma\mathcal E .
$$
This proves the first inequality in (3) and $`\sqrt{\mathcal E}\le C\eta/\gamma`$.

To transfer to Hausdorff distance, (12) improves for this pair to
$$
              \|P^{1/2}h''P^{1/2}\|\le C\sqrt{\mathcal D}.
$$
Indeed $`\|B_*-I\|\le C\max_i|r_i-1|`$, by (4) and the lower bounds for $`w_j,\bar w_j`$ when the largest reference entry is omitted. Hence
$`\|\bar L^\#-L^\#\|\le C\sqrt{\mathcal D}`$.
For $`(\partial V)d_*`$, the diagonal entries from differentiating $`1/u_i`$ are $`O(|r_i-1|/u_i)`$ and the remaining entries are $`O(\max_i|r_i-1|/s)`$ before normalization. The gradient square is controlled as well. This proves the improvement.

The function $`h=(v_*-1)/k`$ is continuous on the closed simplex by the derivative bounds and has zero vertex values. The spherical identity and estimate of Note [Q4](Q4-SimplexEntropy.md) §§5–6 therefore give
$$
    \|h\|_\infty^2\le C \int \|P^{1/2}h''P^{1/2}\|^2\,d\lambda_0
                          \le C\mathcal E,                              \tag{18}
$$
where $`\lambda_0`$ is the law of squares on the uniform unit three-sphere. For the first step, the proof of Q4 (9) by smoothing requires only continuity and bounded normalized Hessian. After lifting by coordinate squares it controls the $`H^2`$ norm upon removing degrees zero and two. The removed part is affine in the weights, bounded in sup norm by the remaining part using the zero vertex values. Use $`H^2`$ embedding into continuous functions in dimension three. The second step follows from $`\rho\,du\ge c_4 d\lambda_0`$ by (10) and the free-face bounds.

Finally $`v_*`$ is uniformly bounded above and below, so $`\|\bar\psi-\psi\|_\infty\le C\|h\|_\infty`$. Taking Legendre transforms bounds $`\|\bar F-F\|_\infty`$ by the same quantity and Q4 (6) completes (3).

## 7. Inputs and limits

* Note [F13](F13-CapFlux.md), §§2–5. Divergence method and model compression. The shift, coefficient, strict model Hessian and full formula here are rechecked directly.
* Note [F12](F12-WeightTest.md), §§2–4 and (10). Rough comparison method and scalar elimination. We repeat the changed estimates at the larger shift and allow an interior pressure error.
* Note [F11](F11-ShiftedDual.md), §§2–4. Dual first variation, stationary pressure tests, log support expansion and its uniformity. The uncorrected curvature test at the old shifts is not used.
* Note [J1](J1-Stationary.md), J1–2 and (1). Original cube stationary class, contacts and symmetry.
* Note [J2](J2-Critical.md), §§5–6. Stationary coverage.
* Note [Q4](Q4-SimplexEntropy.md), §§2–3 and §§5–6. Area law and logarithmic Hessian estimates, including the spherical identity.
* Note [Lat-L1](Lat-L1-LogBlocks.md), §1 (66)–(67). Log supports and full a.e. area formula.
* Note [MP1](MP1-MountainPass.md), §2 first paragraph. Existence for the compact fixed wall.

The uniform estimates are analytic with existential constants. The global algebraic test (2) away from vertices is an assumption. Satisfying it at a finite list of weights, or verifying it on a trial with nonzero pressure error, does not by itself establish uniqueness.

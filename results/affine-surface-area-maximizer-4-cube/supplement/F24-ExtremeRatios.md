# Note F24. Effective exclusion of extreme ratios at the stationary four-cube reference

## 1. Scope

Keep the original four-cube $`[-1,1]^4`$, generalized affine area and zero volume coefficient. Take **the stationary reference** $`M`$ of Note [F22](F22-FixedRoot.md) F2. Use its gauge $`p_*`$ and the trial gauge $`q`$ there. No global maximum hypothesis on $`M`$ is imposed.

Use the strictly ordered points of Note [F14](F14-PressureError.md) (2) and the independent target matrices of that formula. Relabel in order
$$
                        \xi_1<\xi_2<\xi_3<\xi_0,
$$
where $`\xi`$ denotes the normalized exponentials of [F14](F14-PressureError.md) §2. Use positive reference and target weight vectors $`w,\bar w`$ of sum one. They are ordered the same way. Throughout, keep **both** ratio bounds of [F14](F14-PressureError.md) (2). Write
$$
             r_i=\bar w_i/w_i,\qquad d_i=(1-\bar w_i)/(1-w_i).
$$

**F1.** At the stated reference all eigenvalues of $`\Pi`$ belong to $`[.12,.5]`$. At a common physical ray the reference data are enclosed by the trial data as in (3) and (5) below.

**F2.** For every such point and every allowed $`\bar w`$ with
$$
               \max_{0\le i\le 3} r_i\ge1024
                   \qquad\text{or}\qquad d_0\le 2^{-17},                 \tag{1}
$$
we have $`\mathcal G>0`$ in [F14](F14-PressureError.md) (5) for every $`0\le Y\le I`$.

Thus in [F23](F23-CompactTest.md) F3 it remains sufficient to test distinct weights with $`r_i<1024`$ and $`d_0>2^{-17}`$. The result applies also when a transverse weight is arbitrarily close to zero. It gives no sign on the remaining region, and hence by itself gives neither global optimality nor uniqueness.

## 2. Transfer from a physical trial

Use the positive sector and [F22](F22-FixedRoot.md) §§2,4, writing $`P_s=s^{9/4}`$ for the radial variable called $`P`$ there. Keep $`P=1-w_0,\ g_i=\sqrt{w_i/P},\ H=\sqrt{w'},\ J=I-HH^t`$ for the variables of [F23](F23-CompactTest.md) (3), with prime denoting the transverse triple. Write $`e^{(i)}`$ for the coordinate vectors and
$$
 v_i=J^{1/2}e^{(i)}\quad(i>0),\qquad v_0=-H,\qquad
 D_i=v_iv_i^t/(1-w_i),\qquad F_i=w_iD_i .
$$
Each $`D_i`$ is a rank-one orthogonal projector. We have $`\sum v_i v_i^t=I`$ and $`v_i^t v_j=\mathbf1_{i=j}-\sqrt{w_iw_j}`$. In this section use unstarred quantities at $`q`$, starred at $`p_*`$, evaluated on the same ray $`(1,X)`$. For either gauge the weights are $`X_i\partial_i q/q`$ with $`X_0=1`$, and
$$
          \xi_i/\xi_j=(X_i/X_j)^{10/7}(w_i/w_j)^{2/7}.
$$
The gauge and supporting vector have the same ordering of coordinates by permutation symmetry and convexity, so sorting the physical rays covers the required points. Use the full homogeneous gradients. Boundary ties can be included by limits in the estimates on a ray.

Write $`W_i=w_i/(P_s z_i)`$ for $`i>0`$, $`z_i=n_i^2`$ in F22. Use $`R_1`$ of [F22](F22-FixedRoot.md) §4, the congruent normalized physical Hessian, and $`\mathcal W=\operatorname{diag}(W)`$. Then
$$
 \begin{split}
 A&=J^{-1/2}\mathcal W^{-1/2}R_1\mathcal W^{-1/2}J^{-1/2},
   \qquad \Pi=A(6I+A)^{-1},\\
 S&=.2\Pi^{-1}-.8(I-\Pi)^{-1}
     =1.2 A^{-1}-.6 I-(2/15)A,\qquad
 j(S)=\Pi S=.2I-(2/15)A .                                              \tag{2}
 \end{split}
$$
Indeed $`A`$ is the normalized $`U^{-1}-P_w`$ of [F22](F22-FixedRoot.md) §4 in the F14 frame where the weight covariance $`P_w`$ becomes $`I`$. Thus the $`T`$ of [F14](F14-PressureError.md) (4) is $`(I+A)^{-1}`$.

Let $`e_i=\partial_i p_*/\partial_i q,\ \bar e=\sum_i w_i e_i=p_*/q`$. With $`d=.001`$, F22 and the F16 Hessian norm give
$$
 \begin{split}
   1-d\le e_i\le1+d,\qquad w_i^*/w_i=e_i/\bar e,
           \qquad |\log(w_i^*/w_i)|\le .002001,\\
   |\log(\xi_i^*/\xi_i)|\le .000572 .                                   \tag{3}
 \end{split}
$$
For the first inequality compare second derivatives along the coordinate segment starting on the mirror where both first derivatives vanish. This works also for label zero. The segment may change sectors. In each sector the common radial direction lies in both Hessian kernels by homogeneity, so the quadratic form comparison on the chart holds on every direction. The scale of the Hessians also cancels. The last inequality follows by first comparing ratios of pairs and then using normalization. The same log bounds hold for sums of entries in the respective vectors. For $`g_i`$ the log bound is $`.002001/2`$, by the same reasoning on the transverse triple. In particular use relative errors .002005 on weights, $`P,W_i`$, and .501 times this for $`\sqrt P,\sqrt{w_0},g_i`$, with .000575 on $`\xi_i`$. For $`w_0`$ use the smaller absolute error from $`w_0`$ and $`P`$.

## 3. Matrix and correction errors

Put $`h=\sqrt{w_0}\ge .5,\ D=\operatorname{diag}(\sqrt{e_i})_{i>0}`$. From (2) we have
$$
 A_*=B(A+\Delta A)B^t,\quad B=J_*^{-1/2}D^{-1}J^{1/2},\qquad
                  \|A^{-1/2}\Delta A A^{-1/2}\|_F\le d.
$$
Indeed $`\bar e R_1^*`$ differs from $`R_1`$ by this relative Frobenius bound, which is invariant under nonsingular congruence, and $`\bar e`$ cancels. The following identities keep the cost of the orthogonal part small:
$$
 B^t B=\sum_i v_i v_i^t/e_i,\quad B=D^{-1}+uH^t,\quad
 \frac{u_i}{H_i}=\frac{\sqrt{e_i}}{\sqrt{e_0}(\sqrt{\bar e}+\sqrt{e_0} h)}
                      -\frac1{\sqrt{e_i}(1+h)} .                         \tag{4}
$$
They follow by $`J^{1/2}=I-HH^t/(1+h)`$ and its inverse formula in the starred frame. Both the absolute value and oscillation among $`i`$ of the last expression are at most $`.00201/(1+h)`$. For the absolute bound use the extreme choices $`1\pm d`$ in each term. For oscillation keep the common denominator of the first term fixed.

Consequently $`\|B-I\|_F\le\sqrt3\cdot .000501+.00201(1-h)<.00188`$. Its symmetric part is bounded in Frobenius norm by $`\sqrt3 d/(2(1-d))+.00188^2/2<.00087`$ using $`B^tB-I`$. The squared skew norm is $`|H|^4/2`$ times the variance of $`u_i/H_i`$ with probabilities $`H_i^2/|H|^2`$. The standard deviation is at most half the oscillation by comparison with its midrange. This gives skew norm below .000356. Thus
$`\|B-I\|_F<.00095,\ \|B^{-1}-I\|_F<.000951`$.
Expanding the congruence and its inverse gives
$$
 \|A_*-A\|_F\le .00292\|A\|_{\rm op},\qquad
 \|A_*^{-1}-A^{-1}\|_F\le .00292\|A^{-1}\|_{\rm op},
$$
using $`2b+b^2+(1+b)^2 d/(1-d)<.00292`$ with $`b=.000951`$.

The trial eigenvalues of $`\Pi`$ lie in $`[.12,.5]`$ by the separate trial check in §§5–6. Hence $`9I/11\le A\le 6I`$. It follows that
$$
 \begin{split}
 \|S_*-S\|_F&<.0068,\quad
 \|\Pi_*-\Pi\|_F<.002,\quad
 \|j(S_*)-j(S)\|_{\rm op}<.0024,\\
 c_i&=A_i/\widehat\Phi,\qquad
                        |c_i^*/c_i-1|<.005.                              \tag{5}
 \end{split}
$$
Indeed (2) gives the first and third bounds. The scalar map $`S\mapsto\Pi`$ has derivative bounded in absolute value by .29, since $`.2/p^2+.8/(1-p)^2\ge(.2^{1/3}+.8^{1/3})^3>100/29`$. This carries to Frobenius differences by expressing the two matrices in a left eigenbasis of the first and a right eigenbasis of the second, so each entry is controlled by one divided difference.

For the last bound, the ordered eigenvalues of $`A_*`$ relative to their counterparts in $`A`$ have ratios in $`[(1-d)/(1+d),(1+d)/(1-d)]`$ by (4) and the minimum-maximum principle. For $`p=y/(6+y)`$ the derivative of $`\log f(p)`$ with respect to $`\log y`$ is $`.2-p`$, bounded in absolute value by .3 throughout these comparisons since the trial check leaves a .002 eigenvalue margin on $`\Pi`$ and (5) transfers it. Thus the log change of $`\mathfrak f(\Pi)`$ is at most .001801. In [F14](F14-PressureError.md) §2 use
$$
 c_i=\frac{c_*}{\mathfrak f(\Pi)}
   \left(\prod_j \xi_j/w_j\right)^\delta \xi_i^2(1-\xi_i)^{3/19}.
$$
The change in $`\log c_*`$ is below $`10^{-10}`$ by [F22](F22-FixedRoot.md) (2a),(12) with exponent $`12/95`$. The total log change is at most
$`.32(.002001+.000572)+(2+3/19).000572+.001801+10^{-10}<.004`$.

## 4. Lower bound for every target matrix

From here use unstarred notation at the actual reference unless specified. Write $`\rho=152/875,\ \sigma=2/21,\ \delta=.08,\ k=2.4`$, so
$$
 K(d)=\rho(d+9.5-10.5d^\sigma),\qquad dK'(d)=\rho(d-d^\sigma).
$$
Use [F23](F23-CompactTest.md) §2 without its common positive factor $`t`$, thus
$$
 Z=\sum_i\sqrt{w_i}r_i v_i,\quad N=\sum_i r_i v_i v_i^t-ZZ^t=B_*B_*^t,
 \qquad W=B_*YB_*^t,\quad 0\le W\le N,
$$
where $`B_*`$ is now the target factor of [F14](F14-PressureError.md) (4). Put
$$
 \ell_i=D_i:(\Pi+.2I)/.24,\quad B_i=b_i^*+k(\bar w_i-1/4),\quad
 E=\sum_i c_i K'(d_i) F_i/.24 .
$$
Then $`F_i:N=\bar w_i d_i`$ by the diagonal covariance formula, and $`|Z|^2=\sum_i r_i\bar w_i-1`$. Expanding [F23](F23-CompactTest.md) (4),(10) before the matrix symmetrization gives
$$
 \begin{split}
 \mathcal G={}&.68+\sum_i r_i(\delta-v_i^t j(S)v_i)-.776\, Z^t S Z\\
    &+\sum_i c_i\{K(d_i)B_i+d_i K'(d_i)(\bar w_i/1.2-w_i\ell_i)\}\\
    &+(S+E):W-(\textstyle\prod_i r_i)^\delta\mathfrak f(Y)/\mathfrak f(\Pi).
                                                                            \tag{6}
 \end{split}
$$
In fact the $`\Pi S`$ part of the quadratic term in $`\Psi`$ cancels with the $`ZZ^t`$ part of $`-\Pi:T`$. The remainder has factor $`.2+.24k=.776`$. The correction trace with $`\Pi F_iN`$ cancels in the same way, using cyclicity and symmetry.

Choose $`U\succeq0,\ h\ge0`$ satisfying
$$
       S+(\rho/.24)c_0 F_0+U\succeq0,\qquad hI\succeq .776S-U .
$$
Since $`0\le W\le N`$, the portion with coefficient $`-U`$ is at least $`-U:N`$. Use $`F_i:W\in[0,\bar w_i d_i]`$ on each residual. For $`i=0`$ the residual $`K'(d_0)-\rho=-\rho d_0^{\sigma-1}`$ is negative. Also $`\mathfrak f(Y)/\mathfrak f(\Pi)<1.8`$ by the eigenvalue range in F1, since $`f(.12)>f(.5)`$ and $`(f(.2)/f(.5))^3<1.8`$ by fifth powers. We obtain
$$
 \begin{split}
 \mathcal G&\ge .68+h+\sum_i r_i\{\delta-v_i^t(j(S)+U)v_i-h\bar w_i\}
                      +\sum_i C_i-1.8(\textstyle\prod_i r_i)^\delta,\\
 C_i&=c_i\{K(d_i) B_i+d_iK'(d_i)(\bar w_i/1.2-w_i\ell_i)
                             +\Theta_i\bar w_i/.24\},\\
 \Theta_0&=-\rho d_0^\sigma,\qquad
                   \Theta_i=\min(0,d_i K'(d_i))\quad(i>0).               \tag{7}
 \end{split}
$$

Here are the scalar bounds used in the computation. Put $`\zeta_i=(\xi_i/\xi_0)^{7/12}`$ for $`i>0`$. By [F14](F14-PressureError.md) (2) we can take
$$
 \bar w_i\le p_i=\min\left\{\frac1{5-i},
                         \frac{\zeta_i}{1+\sum_{j=i}^3\zeta_j}\right\},
 \qquad
 \frac1{1+\sum_{i>0}\zeta_i}\le\bar w_0\le\frac1{1+\sum_{i>0}\zeta_i^6}.
$$
Indeed in the denominator of $`1/\bar w_i`$ retain label zero, label $`i`$ and the larger transverse labels, using the lower bounds on their ratios to $`\bar w_i`$. Also $`d_0=\sum_{i>0}g_i^2 r_i`$.

For $`i>0`$ take $`1/2\le d_1'\le d_i\le d_2'\le2`$ by $`0\le\bar w_i\le p_i,\ w_i\le1/2`$, enlarging the interval to include 1. Bound $`K`$ between zero and its largest endpoint value by convexity. Replace $`B_i`$ from below by $`b_i^*-.6`$. The last two terms inside the braces for $`C_i`$ have lower bound
$$
 \min\{0,\ d_1'K'(d_1')(5p_i-w_i\ell_i),\ -d_2'K'(d_2')w_i\ell_i\},
$$
since $`dK'`$ increases here and vanishes at 1.

For $`i=0`$ let $`d=d_0\in[d_l,d_h]`$ and $`\bar w_0\in[p_l,p_u]`$, intersecting the preceding bounds with those from the current ratio box and $`\bar w_0=1-Pd`$. Use $`B\le b_0^*+k(p_l-1/4)`$. For $`d_h\le1`$ set $`q'=p_u/1.2-w_0\ell_0`$, otherwise set $`q'=p_l/1.2-w_0\ell_0`$. Set $`b'=(p_u-p_l)/1.2`$ when $`d_l<1<d_h`$, zero otherwise. Then
$$
 \frac{C_0}{c_0\rho}\ge
     9.5 B-b'+(B+q')d-(10.5 B+q'+p_u/.24)d^\sigma .                     \tag{8}
$$
This uses $`d-d^\sigma\ge-1`$ for the crossing penalty. Keep both endpoints of $`q'`$ in the two coefficients. Use any positive tangent point to bound $`d^\sigma`$ from above if the coefficient in parentheses has positive upper bound, and otherwise drop the last term. This gives an affine lower bound in the three transverse $`r_i`$.

Bound the $`\bar w_i`$ in $`-h\bar w_i`$ from above by the preceding probabilities or a smaller bound from the box. After these operations write the affine part of (7) from below as $`C+\sum a_i r_i`$ with the determinant term still subtracted. Take any prices $`b_i>0`$. With $`l_i\le r_i\le u_i`$ set $`C'=C+\sum_i\min_{[l_i,u_i]}(a_i-b_i)r_i`$, rejecting a negative slope at an infinite upper endpoint. It suffices that
$$
       C'>0,\qquad (C'/.68)^{17}(\textstyle\prod b_i)^2>
                                                   1.8^{25}\delta^8 .   \tag{9}
$$
Apply weighted arithmetic-geometric means to $`C'/.68`$ and $`b_i r_i/\delta`$ with weights .68 and four copies of $`\delta`$. This explains why the price proposals do not need certified optimization.

## 5. Coefficients and end region

Use the sixteen panels of [F21](F21-TrialCheck.md) §2, the same $`z=(u,(1-u)v,(1-u)(1-v))`$ and $`P_s=s^{9/4}`$. The code below computes trial fields on these panels. In the first row of the following list, $`g_{\rm tr}`$ is the trial section value in F21. Use $`W,\omega,L_i,N_i,\xi_i,Q',L_1`$ as in [F22](F22-FixedRoot.md) §4. With zero-based indices the forty fields are

* 0–8, $`P_s,w_0,\omega,\sqrt{w_0},P_s\omega,\sqrt{P_s\omega},s^{19/14},g_{\rm tr},c_0`$.
* 9–20, triples $`W_i,N_i,\sqrt{W_i/\omega},w_i`$.
* 21–27, $`\xi_0,\ldots,\xi_3`$ and $`c_1,c_2,c_3`$.
* 28–39, upper triangles of $`S,\Pi`$ in row order, omitting a factor $`n_i n_j`$ on off-diagonal entries.

For the last fields use $`R=J^{1/2}\mathcal W^{1/2}`$ and
$$
        S=R Q'R^t/.24,\qquad
        \Pi=.24 R^{-t} L_1 R^{-1}-.2I.
$$
These identities follow by (2) and [F22](F22-FixedRoot.md) §4, using $`R^t R=M`$ there. The coefficients $`c_i`$ are the $`A_i'`$ of [F22](F22-FixedRoot.md) (12). Apply (3),(5) to these fields. The trial eigenvalue check of §6 uses only the trial fields and the proposed tolerance, prior to using (5). In bounding $`j`$ in (7) the computation uses the trial product $`\Pi S`$ and a .0033 operator allowance.

There is also a separate end $`0<s\le 2^{-24}`$, designated by index $`-1`$, where only the angular domain of panel 0 is needed. By [F22](F22-FixedRoot.md) §5, with $`m_0=a_q(9/4)^{9/4}\in(2.23,2.24)`$,
$$
 \begin{split}
 P_s&\le 2^{-54},\qquad 1-10^{-7}\le L_i/(9/4)\le1,\qquad
 |W_i/m_0-1|\le9\cdot10^{-6},\\
 \|R_1/m_0-I-(5/2)nn^t\|_{\rm op}&\le10^{-5}.
 \end{split}
$$
Thus on the trial we may use $`W_i=2.235\pm.006,\ N_i=2.245\pm.02`$, $`g_i/n_i=1\pm.00004`$, and $`|\xi_i-\mathbf1_{i=0}|\le10^{-8}`$ by (12) of F22 and the formulas above it. Here $`P_s\omega<2^{-52}`$. In (2) the operator error of $`A`$ from $`I+(5/2)nn^t`$ is at most $`5\cdot10^{-5}`$, since $`\|J^{-1/2}-I\|_{\rm op}<2^{-51}`$ and $`|(W_i/m_0)^{-1/2}-1|<4.6\cdot10^{-6}`$. This gives Frobenius errors below .0004 on both matrices relative to
$$
 \Pi_0=I/7+(7/19-1/7)nn^t,\qquad
 S_0=(7/15)I+(-\rho/.24-7/15)nn^t.
$$
The product $`j`$ also has error below .0004 by (2). The tolerances on these matrices are added to the transfer errors.

Finally use $`c_0=1\pm.001,\ |c_i|\le10^{-10}`$ for $`i>0`$ on this trial end. In [F22](F22-FixedRoot.md) (12) the limit is 1 for $`c_0`$ as shown there. The log errors from the limits of each of $`W_i,N_i,N_0`$ are below $`10^{-5}`$, that of the denominator $`v_0=1+s^{19/14}N_0`$ below $`10^{-8}`$. The log error of $`\mathfrak f(\Pi)`$ is below $`10^{-4}`$ using the preceding operator error on $`A`$ and the eigenvalue argument of §3. These suffice by direct substitution, using the factor $`s^{5/2}`$ in the transverse coefficients.

## 6. Finite checks

The computation in §8 has two stages.

1. For each panel, use [F22](F22-FixedRoot.md) §6 and [F21](F21-TrialCheck.md) §6 for the Chebyshev enclosures including all remainders, with the same parity convention in products. The further products, inverses and rational powers in the field generation use these same operations. After dropping to order zero, discard coefficients below $`2^{-27}`$, any individual degree above 18 and any total degree above 24, charging their absolute values to the error. Use the F21 tensor conversion to Bernstein coefficients, with output unit $`2^{-31}`$, rounding down and charging one unit as well as the upward-rounded error. The saved dimensions, common error and integer arrays, with the panel center and radii, are the only input to the second stage.
2. On each current box use the minimum and maximum Bernstein coefficients, widened by the common error. Split by de Casteljau midpoint averages along one coordinate, flooring each average and adding the degree to the error. The integer range check at every node is $`2^{42}`$ in absolute value, so the signed 64-bit sums suffice. Choices of split only affect the cost. The rounded panel coordinates are used with an added error $`(3+\text{depth})2^{-49}`$, covering initial conversion, halving and addition at depth at most 48. A box can be dropped on the geometric tests $`u>(1-u)v`$ or $`s(1+(1-u)(1-v))>1`$, with a further $`10^{-14}`$ guard on these few operations. All other boxes have to pass or split. The end uses the first panel's angular box and the end replacements of §5.

Here are further details of the second stage. The numerical interval type is a center and absolute radius in binary64, round to nearest, with no contraction. The additive padding for a magnitude $`x`$ is $`2^{-46}|x|+2^{-970}`$. For addition the sum of input radii bounds the exact error about the exact center sum. For multiplication use $`(|y|+b)a+|x|b`$ for centers $`x,y`$ with radii $`a,b`$. Each sum or product operation adds the padding at the combined magnitude of the computed center and radius. This covers the roundings of the center and the nonnegative radius expression, each involving at most six operations with relative error at most $`2^{-53}`$ and absolute underflow allowance $`2^{-1074}`$ per operation. The same padding is used when converting rounded endpoints to center and radius or extracting endpoints, including for reciprocals of positive intervals, squares and square roots. Fixed rational combinations in the computation use the same padding or the slack of the transfer bounds. No overflow, invalid operation or division by zero is allowed. Rational powers of nonnegative arguments use proposed endpoints verified by taking positive integer powers on both sides. A very small positive argument can first be enclosed between zero and a larger threshold. Negative powers are taken by reciprocal only on strictly positive lower bounds.

For symmetric interval matrices the positive definiteness check first tries leading minors. Alternatively, for each of the four relative sign choices on the coordinates of a vector, use the lower diagonal entries and the lower or upper off-diagonal entries according to whether the coordinate signs agree or differ. Positive definiteness of all four matrices suffices by the quadratic form. First check $`\Pi`$ at the trial with .002 added inside each endpoint, also .0004 on the end. This establishes the trial premise of §3 independently of transfer. Next check the two matrix inequalities before (7) with the operator errors on $`S`$ absorbed by scalar multiples of the identity. The eigenvector routine only suggests a Gram factor for $`U`$ and a scalar $`h`$. The interval checks decide whether they work. Use $`1.33\le\ell_i\le2.92`$ from F1.

Finally $`r_0\le4`$. Cover (1) by successively imposing $`r_i\ge1024`$ for one transverse label with preceding transverse ratios at most 1024, then imposing $`d_0\le2^{-17}`$ with all three transverse ratios at most 1024. Intersect each box with the simple bounds from the probabilities and $`d_0`$. Empty boxes pass. Otherwise test (9), with positive prices proposed by four iterations. The assertions and success flags in §8 verify every required check. This proves F1–2.

## 7. Inputs and limits

* Note [F14](F14-PressureError.md) §§1–2,6, reference, ratios, normalized comparison.
* Note [F16](F16-TrialContinuation.md) §§1–3, relative physical norm and symmetric gauges.
* Note [F20](F20-AxisEnd.md) §§2–3,8, physical coordinates and trial coefficients.
* Note [F21](F21-TrialCheck.md) §§2,5–6,8, panel domains, tensors and arithmetic.
* Note [F22](F22-FixedRoot.md) F2 and §§4–6,8, actual stationary root, coefficient interval, fields, arithmetic and end estimates.
* Note [F23](F23-CompactTest.md) F3, §§2,4, fixed-reference sufficiency and exact algebra before symmetrization.

These are sufficient tests on part of the target domain. No classification of global maximizers follows here.

## 8. Running the computation

Use a fresh directory, the [F21](F21-TrialCheck.md) §8 platform with IEC 60559 binary64 and round to nearest, and the following inputs. The trial JSON has no final line feed. All source blocks include their final line feed.

* [F20](F20-AxisEnd.md) §8 **axis48-v1.json**, 82008 bytes.
* [F21](F21-TrialCheck.md) §8 **cert.cc**.
* [F21](F21-TrialCheck.md) §8 **cert.py** saved unchanged as **trial.py**.
* [F22](F22-FixedRoot.md) §8 **force.py**.

Use the source blocks below in the same directory, with all assertions enabled. Use Python 3.12 and NumPy as in F21. Leave EXTRA unset.

```sh
g++ -std=c++17 -O3 -march=native -fPIC -shared cert.cc -o cert.so
g++ -std=c++17 -O3 -march=native -fno-fast-math -ffp-contract=off -frounding-math fixed.cc -o fixed
python3 -B "$PWD"/fields.py >fields.log
./fixed >fixed.log
```

The first log reports panel, number of fields, maxima of integer error, size and three dimensions, and total number of coefficients. The second reports panel, success flag (required 1), number of visited boxes after geometric exclusions, number passed without further subdivision, geometric exclusions, maximum tested depth and counts of subdivisions by stage. The last two blocks are outputs only. The floating-point proposals may affect the subdivision counts. Require complete success on all seventeen rows and normal exit.

**fields.py**

```python
from force import *
import struct
rt=Path(__file__).parent
(rt/"cache").mkdir(exist_ok=True)
def fields(vals):
    s,Z,n,W,P,w,w0,d,M,R,G,U,Vv,B,Q,Zr,L,vel,A0,Ai,b,rho=vars22(vals)
    # P=s^{9/4}, w_0=1-P omega. Columns omitted zero.
    l=[V(z) for z in vals[6:9]]
    e=[q.pw(1,2) for q in W]
    iv=[q.pw(-1,2) for q in W]
    rw=w.pw(1,2)
    xy=[x*y for x,y in zip(e,n)]
    beta=P/(1+rw)
    J=sym(lambda i,j:(V(1) if i==j else 0)-beta*xy[i]*xy[j])
    ij=sym(lambda i,j:(V(1) if i==j else 0)+beta/rw*xy[i]*xy[j])
    A=[[J[i][j]*e[j] for j in I]for i in I]
    H=[[ij[i][j]*iv[j] for j in I]for i in I]
    # S=J^{1/2} sqrtW Zr sqrtW J^{1/2}/.24 ; Pi=.24 ij invsqrt W L invsqrt W ij - .2
    SS=sandwich(A,Zr); pi=sandwich(H,L)
    S=sym(lambda i,j:SS[i][j]*F(25,6))
    Pi=sym(lambda i,j:pi[i][j]*F(6,25)-(F(1,5) if i==j else 0))
    m1=(1-P).pw(-5,7)*w.pw(-2,7)
    N=[t.pw(5,7)*x.pw(2,7)*m1 for t,x in zip(l,W)]
    T=s.pw(19,14)
    v0=1+T*dot(Z,N)
    xi=[v0.inv()];xi.extend([xi[0]*T*t*x for t,x in zip(Z,N)])
    # g_i=n_i sqrt(W_i /omega)
    g=[x*w0.pw(-1,2) for x in e]
    F0=[P,w,w0,rw,P*w0,s.pw(9,8)*w0.pw(1,2),T,V(vals[22]),A0]
    F1=[*W,*N,*g,*[P*q*y for q,y in zip(Z,W)],*xi,*Ai]
    F2=[a[i][j] for a in (S,Pi) for i,j in pairs]
    out=F0+F1+F2
    assert len(out)==40
    for i,f in enumerate(out):
        j=i-28
        assert f.m==(0 if j<0 else (1<<pairs[j%6][0])^(1<<pairs[j%6][1]))
    return [q.a for q in out]
def kept(a,pr=27):
    a=a.prune(pr)
    b={};e=a.e
    for k,c in a.z.items():
        ind=unpack(k)
        if max(ind)>18 or sum(ind)>24:e+=abs(c)
        else:b[k]=c
    return C(b,e,0)
def save(i,prec=27):
    trial.unit=1<<31
    coeff=fields(choose(i)); path=rt/'cache'/('leaf23_%02d.bin'%i)
    tab=[]
    with open(path,'wb') as f:
        f.write(struct.pack('<i6d',i,*map(float,PAR[i])))
        for a in coeff:
            b,e=trial.toBern(kept(a,prec),prec)
            b=np.ascontiguousarray(b)
            if np.max(abs(b))>=1<<42:raise ValueError
            tab.append((e,b.size,*b.shape));f.write(struct.pack('<3iq',*b.shape,e));f.write(b.tobytes())
    print(i,len(tab),np.max(tab,axis=0),sum(x[1] for x in tab),flush=True)
if __name__=="__main__":
    for i in list(map(int,sys.argv[1:])) or range(16):save(i)
```

**alg.hh**

```cpp
#pragma once
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdint>
#include <limits>
#include <cassert>
#include <vector>
using namespace std;
using f64=double;
#define loop(i) for (int i=0;i<3;i++)
#define loop4(i) for (int i=0;i<4;i++)
struct v {double a[3]{}; double& operator[](int i){return a[i];} double operator[](int i)const{return a[i];}};
struct m {v a[3]{};v& operator[](int i){return a[i];} v operator[](int i)const{return a[i];}};
inline v operator+(v a,v b){loop(i)a[i]+=b[i];return a;}
inline v operator-(v a,v b){loop(i)a[i]-=b[i];return a;}
inline v operator*(v a,double b){loop(i)a[i]*=b;return a;}
inline v operator*(double b,v a){return a*b;}
inline v operator/(v a,double b){return a*(1/b);}
inline v operator*(v a,v b){loop(i)a[i]*=b[i];return a;}
inline v ab(v a){loop(i)a[i]=fabs(a[i]);return a;}
inline double sum(v a){return a[0]+a[1]+a[2];}
inline double dot(v a,v b){return sum(a*b);}
inline double norm(v a){return sqrt(dot(a,a));}
inline double vmax(v a){return max({a[0],a[1],a[2]});}
inline double vmin(v a){return min({a[0],a[1],a[2]});}
inline v unit(int i){v a;a[i]=1;return a;}
inline m diag(v a){m r;loop(i)r[i][i]=a[i];return r;}
inline m eye(double k=1){return diag({k,k,k});}
inline m operator+(m a,m b){loop(i)a[i]=a[i]+b[i];return a;}
inline m operator-(m a,m b){loop(i)a[i]=a[i]-b[i];return a;}
inline m operator*(m a,double b){loop(i)a[i]=a[i]*b;return a;}
inline m operator*(double b,m a){return a*b;}
inline m operator/(m a,double b){return a*(1/b);}
inline m ab(m a){loop(i)a[i]=ab(a[i]);return a;}
inline double inn(m a,m b){double s=0;loop(i)s+=dot(a[i],b[i]);return s;}
inline double norm(m a){return sqrt(inn(a,a));}
inline m outer(v a,v b){m r;loop(i)r[i]=a[i]*b;return r;}
inline m sq(v a){return outer(a,a);}
inline v operator*(m a,v b){v r;loop(i)r[i]=dot(a[i],b);return r;}
inline m tran(m a){m r;loop(i)loop(j)r[i][j]=a[j][i];return r;}
inline m sym(m a){return .5*(a+tran(a));}
inline m operator*(m a,m b){m r;loop(i)loop(j)loop(k)r[i][j]+=a[i][k]*b[k][j];return r;}
inline double tr(m a){return a[0][0]+a[1][1]+a[2][2];}
inline v d3(m a){return v{a[0][0],a[1][1],a[2][2]};}
inline double quad(m a,v x){return dot(x,a*x);}
inline double normop(m a){return min(norm(a),max({sum(ab(a[0])),sum(ab(a[1])),sum(ab(a[2]))}));}
inline double f(double q){return .2*log(q)+.8*log1p(-q);}
inline double pp(double y){double z=sqrt(1+y*(1.2+y));return y>=0?.4/(1+y+z):1-1.6/(1-y+z);}
inline double jp(double y){return .5*(1-(.6+y)/sqrt(1+y*(1.2+y)));}
inline double logf(v p){return f(p[0])+f(p[1])+f(p[2]);}
inline double fdet(v p){return exp(logf(p));}
inline v pp(v a){loop(i)a[i]=pp(a[i]);return a;}
struct eigen {
    m V;
    v d;
    eigen():V(eye()){}
    eigen(m a):V(eye()){
        for(int it=0;it<5;it++) {
            double q=0;
            loop(i)for(int j=i+1;j<3;j++){
                double h=a[i][j];q+=fabs(h);
                if(fabs(h)<1.e-16)continue;
                double b=.5*(a[j][j]-a[i][i]);
                double t=h/(b+copysign(sqrt(b*b+h*h),b));
                double c=1/sqrt(1+t*t),s=c*t;
                a[i][i]-=t*h;a[j][j]+=t*h;a[i][j]=a[j][i]=0;
                loop(k){
                    if(k!=i&&k!=j){
                        double x=a[k][i],y=a[k][j];
                        a[k][i]=a[i][k]=c*x-s*y;a[k][j]=a[j][k]=s*x+c*y;
                    }
                    double x=V[k][i],y=V[k][j];
                    V[k][i]=c*x-s*y;V[k][j]=s*x+c*y;
                }
            }
            if(q<1e-14)break;
        }
        d=d3(a);
    }
    m op(v p) const{return V*diag(p)*tran(V);}
    double neg()const{return min(d[0],0.)+min(d[1],0.)+min(d[2],0.);}
};
struct iv {
    double l,h;
    double mid()const{return .5*(l+h);}
    double rad()const{return .5*(h-l);}
    double mag()const{return max(abs(l),abs(h));}
};
inline iv ivc(double a,double e){return {a-e,a+e};}
inline iv operator+(iv a,iv b){return {a.l+b.l,a.h+b.h};}
inline iv operator+(iv a,double b){return {a.l+b,a.h+b};}
inline iv operator*(iv a,double b){return b>0?iv{a.l*b,a.h*b}:iv{a.h*b,a.l*b};}
inline iv operator*(iv a,iv b){return {min({a.l*b.l,a.h*b.h,a.l*b.h,a.h*b.l}),max({a.l*b.l,a.h*b.h,a.l*b.h,a.h*b.l})};}
struct box{v lo,hi;int depth;};
inline bool psd(m a){
  if(vmin(d3(a))<=0)return false;
  double q=a[0][0]*a[1][1]-a[0][1]*a[0][1];
  return q>0 && q*a[2][2]>a[0][0]*a[1][2]*a[1][2]+a[1][1]*a[0][2]*a[0][2]-2*a[0][1]*a[0][2]*a[1][2];
}
inline double det(m a){return a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])-a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])+a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]);}
inline m inverse(m a){
    m r;double d=det(a);
    loop(i)loop(j)r[i][j]=(a[(j+1)%3][(i+1)%3]*a[(j+2)%3][(i+2)%3]-a[(j+1)%3][(i+2)%3]*a[(j+2)%3][(i+1)%3])/d;
    return r;
}
inline double bit(double x){return x*x;}
constexpr double de=.08, rr=-152./875, sig=2./21;
inline double k0(double x){return rr*(expm1(sig*log1p(x))/sig-x);}
inline double k1(double x){return rr*expm1((sig-1)*log1p(x));}
inline double k2(double x){return rr*(sig-1)*pow(1+x,sig-2);}
inline double k3(double x){return rr*(sig-1)*(sig-2)*pow(1+x,sig-3);}
inline double ent(double x){return x-log1p(x);}
inline double sec(double x){if(abs(x)<1.e-5)return .5-x/3+x*x/4;return ent(x)/(x*x);}
inline double minQuad(double f,v g,m A,v h){
    // lower estimate for f + g' u + u' A u on |u|<=h by absorbing off-diagonals
    loop(i){
        double r=0;
        loop(j)if(i!=j)r+=abs(A[i][j])*h[j];
        double d=A[i][i]*h[i]-r, e=abs(g[i]);
        f-=h[i]*(2*d>e ? e*e/(4*d):e-d);
    }
    return f;
}

```

**leaf.hh**

```cpp
#pragma once
#include "alg.hh"
#include <string>
#include <cstring>
struct Tab {
    int D[3]{};
    int64_t e=0;
    vector<int64_t> t;
    int64_t low=0,high=0;
    static constexpr double unit=2147483648.;
    void calc(){
        assert(!t.empty());
        auto r=minmax_element(t.begin(),t.end());
        low=*r.first-e;high=*r.second+e;
        assert(low>-(1LL<<42)&&high<(1LL<<42));
    }
    void read(FILE* f){
        assert(fread(D,4,3,f)==3);
        assert(fread(&e,8,1,f)==1 && e>=0);
        loop(i)assert(D[i]>0&&D[i]<=19);
        t.resize(D[0]*D[1]*D[2]);assert(fread(t.data(),8,t.size(),f)==t.size());calc();
    }
    void split(int dim,Tab &L,Tab &R)const{
        int d=D[dim],n=d-1;
        if(!n){L=*this;R=*this;return;}
        loop(i)L.D[i]=R.D[i]=D[i];
        L.e=R.e=e+n;
        L.t.resize(t.size());R.t.resize(t.size());
        int step=1;for(int i=dim+1;i<3;i++)step*=D[i];
        int64_t a[20];
        for(int p=0;p<int(t.size());p+=d*step){
            for(int j=p;j<p+step;j++){
                for(int i=0;i<d;i++)a[i]=t[j+i*step];
                for(int k=0;k<d;k++){
                    L.t[j+k*step]=a[0];R.t[j+(n-k)*step]=a[n-k];
                    for(int i=0;i<n-k;i++)a[i]=(a[i]+a[i+1])>>1;
                }
            }
        }
        L.calc();R.calc();
    }
};
struct Leaf {
    int id,lev=0;
    v pt,rad;
    array<Tab,40> fields;
    void read(const char* root,int n){
        char file[1024];snprintf(file,sizeof(file),"%s/leaf23_%02d.bin",root,n);
        FILE* f=fopen(file,"rb");assert(f);
        assert(fread(&id,4,1,f)==1&&id==n);
        for(int i=0;i<3;i++){
            assert(fread(&pt[i],8,1,f)==1&&fread(&rad[i],8,1,f)==1);
            assert(abs(pt[i])<1. && rad[i]>0 && rad[i]<.5);
        }
        for(auto& q:fields)q.read(f);
        assert(getc(f)==EOF);fclose(f);
    }
    unsigned long long path=1;
    void split(int dim,Leaf& L,Leaf& R)const{
        L.id=R.id=id;L.lev=R.lev=lev+1;
        L.rad=R.rad=rad;L.rad[dim]=R.rad[dim]=rad[dim]*.5;
        L.pt=R.pt=pt;L.pt[dim]-=L.rad[dim];R.pt[dim]+=R.rad[dim];
        L.path=path*2;R.path=path*2+1;
        for(int i=0;i<40;i++)fields[i].split(dim,L.fields[i],R.fields[i]);
    }
    iv bound(int i)const{auto& a=fields[i];return iv{a.low/Tab::unit,a.high/Tab::unit};}
    double err()const{return (lev+3)*0x1p-49;}
    v low()const{double e=err();v u=pt-rad;loop(i)u[i]=max(0.,u[i]-e);return u;}
    v high()const{double e=err();v u=pt+rad;loop(i)u[i]+=e;return u;}
    bool outside()const{
        v l=low(),h=high();
        return l[1]>(1-l[1])*h[2]+1e-14 || l[0]*(1+(1-h[1])*(1-h[2]))>1.00000000000001;
    }
};

```

**range.hh**

```cpp
#pragma once
#include "leaf.hh"
namespace enclosure {
inline double widen(double x){return abs(x)*0x1p-46+0x1p-970;}
struct b {
    double x=0,e=0;
    b()=default;
    b(double c,double rad=0):x(c),e(rad){}
    b(iv u){x=u.mid();e=u.rad()+widen(abs(x)+max(abs(u.l),abs(u.h)));}
    double mag()const{return abs(x)+e+widen(abs(x)+e);}
    double lo()const{return (x-e)-widen(abs(x)+e);}
    double hi()const{return (x+e)+widen(abs(x)+e);}
    static b two(double l,double h){assert(l<=h);return b(iv{l,h});}
    b operator-()const{return {-x,e};}
};
inline b freq(double x){return {x,widen(x)};}
inline b adapt(double c,double e){return {c,e+widen(abs(c)+e)};}
inline b operator+(b a,b c){return adapt(a.x+c.x,a.e+c.e);}
inline b operator-(b a,b c){return adapt(a.x-c.x,a.e+c.e);}
inline b operator*(b a,b c){return adapt(a.x*c.x,(abs(c.x)+c.e)*a.e+abs(a.x)*c.e);}
inline b reciprocal(b a){
    assert(a.lo()>0);
    return b::two(1/a.hi(),1/a.lo());
}
inline b operator/(b a,b c){return a*reciprocal(c);}
inline b root(b a){return b::two(sqrt(max(0.,a.lo())),sqrt(max(0.,a.hi())));}
inline b square(b a){return b::two(bit(max(abs(a.x)-a.e,0.)),bit(abs(a.x)+a.e));}
inline b ipow(b a,int n){
   assert(n>0);
   b u=1;
   while(n){ if(n&1)u=u*a; n>>=1; if(n)a=a*a; }
   return u;
}
// For rational powers pow() only proposes endpoints. Integer powers verify them.
inline double rootbound(double x,int p,int q,bool upper){
   assert(p>0&&q>0);
   if(x<=0)return 0;
   double floorx=p>25?0x1p-22:0x1p-50;
   if(x<floorx){
      if(!upper)return 0;
      x=floorx;
   }
   double y=pow(x,double(p)/q);
   double t=y*(upper?1.+0x1p-31:1.-0x1p-31);
   assert(t>0);
   b a=ipow(b(x),p),u=ipow(b(t),q);
   if(upper)assert(u.lo()>a.hi());else assert(u.hi()<a.lo());
   return t;
}
inline b power(b a,int p,int q){
   if(p<0)return reciprocal(power(a,-p,q));
   return b::two(rootbound(a.lo(),p,q,false),rootbound(a.hi(),p,q,true));
}
inline b mixin(b a,double d){return adapt(a.x,a.e+d);}
inline b rel(b a,double d){return mixin(a,d*a.mag());}
inline b meet(b a,b c){return b::two(max(a.lo(),c.lo()),min(a.hi(),c.hi()));}
struct vec {
  b a[3]{};b& operator[](int i){return a[i];} b operator[](int i)const{return a[i];}
  v mid()const{return v{a[0].x,a[1].x,a[2].x};}
  v rad()const{return v{a[0].e,a[1].e,a[2].e};}
};
struct mat{
  vec a[3]{};
  vec& operator[](int i){return a[i];} vec operator[](int i)const{return a[i];}
  m mid()const{return m{a[0].mid(),a[1].mid(),a[2].mid()};}
  m rad()const{return m{a[0].rad(),a[1].rad(),a[2].rad()};}
};
inline vec vv(v a){return vec{a[0],a[1],a[2]};}
inline mat mm(m a){return mat{vv(a[0]),vv(a[1]),vv(a[2])};}
inline vec operator+(vec a,vec f){loop(i)a[i]=a[i]+f[i];return a;}
inline vec operator-(vec a,vec f){loop(i)a[i]=a[i]-f[i];return a;}
inline vec operator*(vec a,b c){loop(i)a[i]=a[i]*c;return a;}
inline vec operator*(b c,vec a){return a*c;}
inline mat operator*(mat a,b c){loop(i)a[i]=c*a[i];return a;}
inline mat operator*(b c,mat a){return a*c;}
inline mat operator+(mat a,mat f){loop(i)a[i]=a[i]+f[i];return a;}
inline mat operator-(mat a,mat f){loop(i)a[i]=a[i]-f[i];return a;}
inline b dot(vec a,vec c){return a[0]*c[0]+a[1]*c[1]+a[2]*c[2];}
inline b inn(mat a,mat c){return dot(a[0],c[0])+dot(a[1],c[1])+dot(a[2],c[2]);}
inline vec operator*(mat a,vec v0){vec o;loop(i)o[i]=dot(a[i],v0);return o;}
inline mat transpose(mat a){mat o;loop(i)loop(j)o[i][j]=a[j][i];return o;}
inline mat operator*(mat a,mat c){c=transpose(c);mat o;loop(i)loop(j)o[i][j]=dot(a[i],c[j]);return o;}
inline mat sym(mat a){return .5*(a+transpose(a));}
inline mat outer(vec a,vec c){mat f;loop(i)f[i]=a[i]*c;return f;}
inline mat sq(vec x){return outer(x,x);}
inline mat meet(mat a,mat c){loop(i)loop(j)a[i][j]=meet(a[i][j],c[i][j]);return a;}
inline mat widenmat(mat a,double d){loop(i)loop(j)a[i][j]=mixin(a[i][j],d);return a;}
inline b quad(mat a,vec c){return dot(c,a*c);}
inline b ip(v a,vec c){return dot(vv(a),c);}
inline vec unitv(int k){return vv(unit(k));}
inline mat id(){return mm(eye());}

inline b bmax(b a,double bound){return b::two(max(bound,a.lo()),max(bound,a.hi()));}
inline b positive(b a){return bmax(a,0.);}
inline b bmin(b a,double bound){return b::two(min(bound,a.lo()),min(bound,a.hi()));}
}
```

**geo.hh**

```cpp
#pragma once
#include "range.hh"
namespace enclosure{
struct Region{
  int id;
  b P,rp,w[4],rw0,sw[4],c[4],xi[4],B[4];
  vec g,z,n,wn,A[4],D[4],V[4],W,NN;
  mat S,Pi,St,Pt,Diam[4],Z,U[4][3];
  double radS,radPi,aS0,aP0;
  double ratio[3],lc[3];
  bool valid=false;
  static constexpr double ep=.0068;
  Region(const Leaf& q){
    id=q.id;
    auto h=q.high(),l=q.low();
    b s=id<0?b::two(0,0x1p-24):b::two(l[0],h[0]),x=b::two(l[1],h[1]),y=b::two(l[2],h[2]);
    z=vec{x,(1-x)*y,(1-x)*(1-y)};
    loop(i)n[i]=root(z[i]);
    auto field=[&](int i)->b{return b(q.bound(i));};
    b Pw=field(0);
    b zero=field(1),om=field(2),rzero=field(3),c0=field(8);
    if(zero.lo()<.1)return;
    int k=0;
    for(int i=0;i<3;i++)for(int j=i;j<3;j++){
       b m=i==j? b(1):n[i]*n[j];
       St[i][j]=St[j][i]=m*field(28+k);
       Pt[i][j]=Pt[j][i]=m*field(34+k);
       k++;
    }
    constexpr bool trial=false;
    double erel=trial?0:.002005, exi=trial?0:.000575;
    double es=trial?0:ep, ePi=trial?0:.002,eC=trial?0:.005;
    double addzero=0;
    // Negative id is the separate end.
    if(q.id<0){
      b small(1,.001);
      Pw=b::two(0,0x1p-49);om=b(2.235,.006);
      zero=1-Pw*om;rzero=root(zero);c0=small;

      St=freq(7./15)*idmat()-freq(7./15+152./875/.24)*sq(n);
      Pt=freq(1./7)*idmat()+freq(7./19-1./7)*sq(n);
      addzero=.0004;
      es+=addzero;ePi+=addzero;
    }
    S=widenmat(St,es);Pi=widenmat(Pt,ePi);
    radS=norm(St.rad())+es;radPi=norm(Pt.rad())+ePi;
    aS0=es;aP0=ePi;
    loop(i){
       W[i]=field(9+i);NN[i]=field(12+i);
       if(id<0){ W[i]=b(2.235,.006); NN[i]=b(2.245,.02); }
       if(W[i].lo()<=0||NN[i].lo()<=0)return;
    }
    auto zeroP=(id<0?b::two(0,0x1p-46):field(4));
    P=rel(zeroP,erel);w[0]=mixin(zero,erel*min(zero.mag(),zeroP.mag()));
    if(w[0].lo()<=.15)return;
    rp=rel(id<0?root(zeroP):field(5),erel*.501);
    rw0=meet(rel(rzero,erel*.501),root(w[0]));
    sw[0]=P;c[0]=rel(c0,eC);
    loop(i){
       int j=i+1;
       b gf=id<0?b(1,.00004):field(15+i);
       g[i]=rel(n[i]*gf,erel*.501);
       D[0][i]=bmin(square(g[i]),1.);
       wn[i]=rp*g[i];
       w[j]=rel(id<0?Pw*W[i]*z[i]:field(18+i),erel);
       sw[j]=1-w[j];
       if(sw[j].lo()<=.25)return;
       A[j]=unitv(i);D[j]=(-w[j]/sw[j])*A[j];
       c[j]=rel(id<0?b(0,1.e-10):field(25+i),eC);
    }
    loop(i){
        int j=(i+1)%3,k0=(i+2)%3;
        D[0][i]=meet(D[0][i],1-(D[0][j]+D[0][k0]));
    }
    A[0]=(-P/w[0])*D[0];
    loop4(i){
         xi[i]=rel(id<0?(i?b(0,1e-8):b(1,1e-8)):field(21+i),exi);
         B[i]=(freq(2.32+3./19)*xi[i]-freq(2.08))/freq(.7)+freq(2.4)*(w[i]-.25);
    }
    b bd=P/(1+rw0);
    mat proj=sq(g);
    loop(i)proj[i][i]=D[0][i];
    mat J=idmat()-bd*proj;
    V[0]=(-rp)*g;Diam[0]=proj;
    loop(i){
        V[i+1]=J[i];Diam[i+1]=reciprocal(sw[i+1])*sq(J[i]);
        Z[i]=wn[i]*(unitv(i)+(bd/rw0)*proj[i]);
        U[0][i]=sym(outer((-rw0*g[i])*g,unitv(i)-proj[i]));
    }
    loop(i){
        mat Tperp=Z*(idmat()-Diam[i+1]);
        loop(j)U[i+1][j]=sym(outer((wn[i]/sw[i+1])*V[i+1],Tperp[j]));
    }
    loop(i){
       int k1=i==2?0:i+1;
       b ar,lr;
       if(i==2){
          ar=power(s,35,24)*W[i]/zero*power(z[i],5,12)*power(NN[i],-7,12);
          lr=power(s,5,2)*zero/W[i]*power(z[i],5,2)*power(NN[i],7,2);
       }else{
          // lower for ry=z_i/z_{i+1}
          b ry=b(max(z[i].lo(),0.))/b(z[k1].hi());
          ar=power(ry,5,12)*(W[i]/W[k1])*power(NN[k1]/NN[i],7,12);
          lr=power(ry,5,2)*(W[k1]/W[i])*power(NN[i]/NN[k1],7,2);
       }
       ratio[i]=clamp((ar*freq(.99832)).lo(),0.,1.);
       lc[i]=clamp(lr.lo(),0.,1.);
    }
    valid=true;
  }
  static mat idmat(){return mm(eye());}
  void center(double* p)const{
    loop4(i)p[i]=w[i].x,p[i+4]=xi[i].x,p[i+8]=c[i].x;
    loop(i)loop(j)p[12+3*i+j]=S[i][j].x,p[21+3*i+j]=Pi[i][j].x;
    loop4(i)loop(j)p[30+3*i+j]=V[i][j].x;
  }
};
}
```

**tailfix.hh**

```cpp
#pragma once
#include "geo.hh"
namespace enclosure{
inline b det3(const mat& a){
 return a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])
       -a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])
       +a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]);
}
inline bool pd(const mat& a){
  if(!(a[0][0].lo()>0&&a[1][1].lo()>0&&a[2][2].lo()>0))return false;
  if(!((a[0][0]*a[1][1]-square(a[1][0])).lo()>0))return false;
  return det3(a).lo()>0;
}
inline bool robust(const mat& c){
  if(pd(c))return true;
  mat a;
  loop(i)a[i][i]=c[i][i].lo();
  for(int s=0;s<4;s++){
     loop(i)for(int j=0;j<i;j++)
       a[i][j]=a[j][i]=((s>>i)^(s>>j))&1?c[i][j].hi():c[i][j].lo();
     if(!pd(a))return false;
  }
  return true;
}
inline double below(const b& x){return max(0.,x.lo());}
inline double above(const b& x){return max(0.,x.hi());}
const double inf=std::numeric_limits<double>::infinity();
const b delta=freq(.08),rr0=freq(152./875),at=freq(.24),L0=freq(1.2);
inline b KP(double x){
   b d=x;
   return rr0*(d+9.5-10.5*power(d,2,21));
}
inline b DK(double x){
   b d=x;
   return rr0*(d-power(d,2,21));
}
struct Tail{
  const Region& r;
  double h=0,lin[4]{},pmin=0,pmax=0,p[4]{},maxr[4]{},dmin=0,dmax=inf;
  b ell[4],rest;
  bool ok=false;
  int phase=0;
  explicit Tail(const Region& input):r(input){
     if(!r.valid)return;
     // Pi_trial with the prescribed perturbation allowance
     phase=1;
     const mat I=id();
     if(!robust(r.Pt-(freq(.12)+r.aP0)*I)||!robust((freq(.5)-r.aP0)*I-r.Pt))return;
     phase=2;
     mat M=r.St+(rr0/at*r.c[0]*r.w[0])*r.Diam[0]-r.aS0*I;
     // Eigenvectors propose a Gram matrix for the negative correction
     m R=M.mid();eigen a(R);
     double eps=normop(M.rad())+1.e-6;
     v t{};
     loop(k)t[k]=sqrt(max(0.,eps-a.d[k]));
     mat T=mm(a.V*diag(t)),U=T*transpose(T);
     if(!robust(M+U))return;
     mat H=freq(.776)*(r.St+r.aS0*I)-U;
     h=max(0.,vmax(eigen(H.mid()).d)+normop(H.rad()))+1.e-6;
     if(!robust(b(h)*I-H))return;
     // j(S)-j(S_trial) in operator norm including the end replacement
     mat J=r.Pt*r.St+U;
     loop4(i){
         lin[i]=(delta-quad(J,r.V[i])-freq(.0033)*r.sw[i]).lo();
         ell[i]=meet(inn(r.Pi+freq(.2)*I,r.Diam[i])/at,b::two(1.33,2.92));
     }
     phase=3;
     b sm=1,st=1,sp=1;
     p[0]=1;maxr[0]=min(4.,(1/r.w[0]).hi());
     if(r.xi[0].lo()<=0)return;
     for(int i=3;i>=1;i--){
        b y=r.xi[i]/r.xi[0];
        double up=above(power(y,7,12)),dn=below(power(y,7,12));
        p[i]=min((1/b(5-i)).hi(),(b(up)/(sm+up)).hi());
        sm=sm+dn;st=st+below(power(y,7,2));sp=sp+up;
        maxr[i]=r.w[i].lo()>0?(b(p[i])/r.w[i]).hi():inf;
     }
     pmin=max(.25,(1/sp).lo());pmax=min(1.,(1/st).hi());
     dmin=below((1-b(pmax))/b(r.P.hi()));
     if(r.P.lo()>0)dmax=above((1-b(pmin))/r.P);
     rest=freq(.68)+h;
     for(int i=1;i<=3;i++){
        double d1=max(.5,((1-b(p[i]))/r.sw[i]).lo()),d2=min(2.,(1/r.sw[i]).hi());
        d1=min(d1,1.);d2=max(d2,1.);
        b k=b::two(0,max({0.,KP(d1).hi(),KP(d2).hi()}));
        b B=r.B[i]-freq(2.4)*r.w[i];
        b y=r.w[i]*ell[i];
        b a=DK(d1)*(5*b(p[i])-y),g=-DK(d2)*y;
        rest=rest+r.c[i]*(k*B+min({0.,a.lo(),g.lo()}));
     }
     ok=true;phase=4;
  }
  // affine lower bound for the correction at the omitted index
  b axis(double dl,double dh,double pl,double pu,double& slope)const{
     b B=r.B[0]+freq(2.4)*(b(pl)-r.w[0]),q=b(dl<1?pu:pl)/L0-r.w[0]*ell[0],pen=0;
     if(dl<1&&dh>1){q=b(pl)/L0-r.w[0]*ell[0];pen=(b(pu)-pl)/L0;}
     B=B.lo(); // retain both ends of q for the two different powers
     b t=10.5*B+q+b(pu)/at,A=B+q;
     double z=t.hi();
     b c0=9.5*B-pen;
     if(z>0){
        double dc=A.x>0?pow(z*sig/A.x,1/(1-sig)):1e6;
        dc=clamp(clamp(dc,dl,dh),0x1p-30,0x1p30);
        b f=power(b(dc),2,21);
        c0=c0-b(z)*freq(19./21)*f;
        A=A-b(z)*freq(2./21)*f/b(dc);
     }
     // The nonnegative fractional term, if any, can be dropped
     slope=(r.c[0]*rr0*A).lo();
     return r.c[0]*rr0*c0;
  }
  // Boxes of the three positive ratios (r_1,r_2,r_3)
  bool price(v low,v high,double dcut=inf,int db=0)const{
     double dl=max(dmin,below(ip(low,r.D[0])));
     double dh=min(dmax,dcut);
     if(vmax(high)<inf)dh=min(dh,above(ip(high,r.D[0])));
     if(dl>dh)return true;
     double pl=dh<inf?max(pmin,(1-r.P*dh).lo()):pmin;
     double pu=min(pmax,(1-r.P*dl).hi());
     if(pl>pu)return true;
     double l[4],u[4],a[4],slope;
     l[0]=(b(pl)/r.w[0]).lo();u[0]=min(maxr[0],(b(pu)/r.w[0]).hi());
     b cost=rest+axis(dl,dh,pl,pu,slope);
     loop(i){
        l[i+1]=low[i];u[i+1]=min(maxr[i+1],high[i]);
        if(r.D[0][i].lo()>0&&dh<inf)
            u[i+1]=min(u[i+1],above(b(dh)/r.D[0][i]));
        if(l[i+1]>u[i+1])return true;
     }
     loop4(i){
        double pp0=p[i];
        if(u[i]<inf)pp0=min(pp0,above(r.w[i]*u[i]));
        b ad=i?b(slope)*r.D[0][i-1]:b(0);
        a[i]=(b(lin[i])+ad-b(h)*pp0).lo();
     }
     // Any four positive prices work. The iterations are suggestions only.
     double w=1.8;
     for(int j=0;j<4;j++){
        double y=1;
        loop4(i)y*=clamp(a[i]>0?min(u[i],max(l[i],de*w/a[i])):u[i],1.e-7,1.e7);
        w=1.8*pow(y,de);
     }
     b pr=1;
     loop4(i){
         double v0=a[i]>0?min(u[i],max(l[i],de*w/a[i])):u[i];
         double vd=de*w/clamp(v0,1e-7,1.e7);
         if(a[i]>0&&v0<u[i]&&v0>l[i])vd=.98*a[i];
         if(!(vd>0&&vd<1.e12))return false;
         if(a[i]<vd&&!(u[i]<1.e30))return false;
         cost=cost+(b(a[i])-vd)*(a[i]>=vd?l[i]:u[i]);
         pr=pr*vd;
     }
     if(db)printf("lower %.5g d=[%.3g,%.3g] p=[%.5g,%.5g] slope %.4g a=[%.5g,%.5g,%.5g,%.5g]\n",cost.lo(),dl,dh,pl,pu,slope,a[0],a[1],a[2],a[3]);
     if(!(cost.lo()>0))return false;
     b L=ipow(cost/freq(.68),17)*square(pr);
     b R=ipow(freq(1.8),25)*ipow(delta,8);
     return isfinite(L.lo())&&L.lo()>R.hi();
  }
  bool tails(double cap=1024,double aperture=0x1p-17,int db=0){
     if(!ok)return false;
     v l{},u{inf,inf,inf};
     loop(i){
        phase=5+i;
        if(maxr[i+1]>=cap){
           v a=l;a[i]=cap;
           if(!price(a,u,inf,db))return false;
        }
        u[i]=cap;
     }
     phase=8;
     if(!price(l,u,aperture,db))return false;
     phase=9;return true;
  }
};
}

```

**fixed.cc**

```cpp
#include "tailfix.hh"
#include <cfenv>
using namespace enclosure;
inline v splits(const Leaf& q){
    v l=q.low(),h=q.high();
    return v{q.id<0?0:q.rad[0]*(2.2+q.pt[0]*2.4), (sqrt(h[1])-sqrt(l[1]))*.85, (sqrt(h[2])-sqrt(l[2]))*.85};
}
inline int pick(v x){int a=0;loop(i)if(x[i]>x[a])a=i;return a;}
struct Stat{long n=0,f=0,out=0,depth=0,cap=0;long h[12]{};};
int rec(const Leaf& q,Stat& st,double tol){
    if(q.outside()){st.out++;return 1;}
    if(++st.n>st.cap)return -1;
    st.depth=max(st.depth,long(q.lev));
    Region r(q);Tail t(r);
    if(t.tails(tol)){st.f++;return 1;}
    st.h[t.phase]++;
    if(q.lev>=48){
      printf("FAIL %d at %.10g %.10g %.10g rad %.8g %.8g %.8g\n",t.phase,q.pt[0],q.pt[1],q.pt[2],q.rad[0],q.rad[1],q.rad[2]);
      if(t.ok)t.tails(tol,0x1p-17,1);
      return 0;
    }
    Leaf a,b0;int k=pick(splits(q));q.split(k,a,b0);
    int j=rec(a,st,tol);if(j!=1)return j;
    return rec(b0,st,tol);
}
int main(int argc,char** argv){
    static_assert(numeric_limits<double>::is_iec559);
    static_assert((-3LL>>1)==-2);
    assert(fegetround()==FE_TONEAREST);
    const char* root=argc>1?argv[1]:"cache";
    int ret=1;
    for(int i=argc>3?atoi(argv[3]):-1;i<(argc>4?atoi(argv[4]):16);i++){
        Leaf q;q.read(root,max(i,0));q.id=i;
        if(i<0){q.pt[0]=0x1p-25;q.rad[0]=0x1p-25;}
        Stat s;s.cap=250000;
        int j=rec(q,s,argc>2?atof(argv[2]):1024);
        printf("%2d %2d %ld %ld %ld %ld",i,j,s.n,s.f,s.out,s.depth);
        for(int k=0;k<9;k++)printf(" %ld",s.h[k]);
        puts("");fflush(stdout);
        if(j!=1)ret=0;
    }
    assert(!(fetestexcept(FE_DIVBYZERO|FE_OVERFLOW|FE_INVALID)));
    return !ret;
}

```

**fields.log**

```text
0 40 [82 36  4  3  3] 259
1 40 [109  36   4   3   3] 421
2 40 [119  48   5   3   4] 710
3 40 [127  64   6   4   4] 934
4 40 [95 80  7  4  4] 1132
5 40 [110  96   7   4   4] 1301
6 40 [131 112   8   4   4] 1635
7 40 [184 180   9   4   5] 2496
8 40 [284 250  10   5   5] 4541
9 40 [284 324  11   6   6] 7022
10 40 [571 560  12   7   8] 13316
11 40 [965 720   9   8  10] 17803
12 40 [744 594   6   9  11] 12822
13 40 [672 540   7   9  10] 12387
14 40 [515 486   7   9   9] 10753
15 40 [523 448   8   9   7] 9282
```

**fixed.log**

```text
-1  1 11442 5709 25 40 0 103 0 0 0 6 3 0 5621
 0  1 11432 5704 25 40 0 96 0 0 0 7 1 0 5624
 1  1 11432 5704 25 40 0 96 0 0 0 7 1 0 5624
 2  1 11432 5704 25 40 0 96 0 0 0 7 1 0 5624
 3  1 11432 5704 25 40 0 96 0 0 0 7 1 0 5624
 4  1 11432 5704 25 40 0 96 0 0 0 7 1 0 5624
 5  1 11434 5705 25 40 0 97 0 0 0 7 2 0 5623
 6  1 16558 8267 25 41 0 97 0 0 0 8 1 0 8185
 7  1 58085 29026 34 43 0 99 0 0 0 10 2 0 28948
 8  1 44514 22244 27 45 0 110 0 0 0 28 4 0 22128
 9  1 1338 655 29 16 0 194 0 0 0 444 24 0 21
10  1 2615 1283 50 21 0 350 0 0 0 952 30 0 0
11  1 2123 1035 54 21 0 120 0 0 0 911 57 0 0
12  1 370 175 21 19 0 10 0 0 0 175 10 0 0
13  1 134 65 5 14 0 5 0 0 0 64 0 0 0
14  1 51 23 6 13 0 2 0 0 0 26 0 0 0
15  1 4 2 1 2 0 1 0 0 0 1 0 0 0
```

# Note F12. Eliminating the target Hessian in the shifted dual comparison

## 1. Scope and conclusions

Keep the original cube $`[-1,1]^4`$, generalized affine area with zero volume coefficient, and a first-order stationary reference $`M`$ as in Note [J1](J1-Stationary.md) (1). In particular all global maximizers are allowed. Use any fixed $`1/8\le a\le3/20`$. Put $`\alpha=4/5,\ \beta=1/5,\ b=3/5,\ k=4b,\ \delta=\beta-ba`$.

We address the comparison in Note [F11](F11-ShiftedDual.md) F1 for an ordered pair. The goal there is to prove that the tangent to the integrand at $`M`$ gives an upper bound at a rival $`N`$ when the two weights are paired at the same dual coordinate. Here are three steps.

**F1.** The exact comparison [F11](F11-ShiftedDual.md) (3) is valid with an arbitrary unconditional convex body $`N`$ with unit axial intercepts, including polytopes. It uses a.e. Hessians at $`N`$. Pairing may then move weights by unbounded relative factors. The extension requires an integrable pressure test, proved in §3.

**F2.** At each pair of weights the question whether the tangent dominates for *every* admissible target Hessian reduces to a scalar test in §4 with at most one positive root. At coincident weights the test reduces to the single inequality (8). Uniformly near each vertex of the simplex the tangent dominates for every target Hessian as soon as the weight ratios are sufficiently close to one. The target need not have the same contact profiles there.

Consequently any distinct global maximizing pair requires failure of the scalar test for the actual paired weights somewhere outside fixed vertex neighborhoods. This holds for every allowed $`a`$ and either choice of reference. Conversely, to prove uniqueness it suffices to pass this test for those weights in the remaining region, even allowing the choice of $`a`$ and orientation to depend on the pair. This comparison uses second derivatives of the reference log support but only first derivatives of the target.

**F3.** At a fixed dual coordinate with strictly ordered entries, the region of possible target weights for a signed-permutation invariant body is exactly the polytope cut out by (10) in the simplex. At every strict interior choice all the interior Hessians used in F2 are realized, even with the permutation symmetry. Thus the scalar test is sharp for independent pointwise choices, including as an obstruction when a test fails at a boundary weight.

The full weight polytope is too large to prove the desired bound, by [F11](F11-ShiftedDual.md) F3. The transfer to all weights paired by actual global maximizers remains open. Pointwise failures do not imply any gain of total area.

## 2. Notation and area

Write $`w`$ for the open probability simplex variable, $`u=(w_1,w_2,w_3)`$, $`c=(1,1,1)^t/4,\ x=u-c`$. For either body set
$$
 F=\max_{X_i>0,\ X\text{ in the body}}\sum_i w_i\log X_i,\quad
 H=\sum_i w_i\log w_i,\quad U=F'',\quad G=H'',\quad P=G^{-1}=\operatorname{diag}(u)-uu^t .
$$
Use the Legendre transform in the centered variable $`x`$,
$$
 \psi=(F+aH)^*,\quad p=d_x(F+aH),\quad v=e^{-k\psi},\qquad
 x=d_p\psi,\quad L=d_p^2\psi,\quad h=L-kxx^t,\quad z=(x,h).
$$
Set
$$
     \Phi(z)=(\det P)^{-\alpha-ba}
               \det(P-aL)^\alpha\det((1+a)L-P)^\beta .                  \tag{1}
$$
Use zero for a zero determinant in the last two factors. At a shared $`p\in\mathbb R^3`$ distinguish the target variables by bars. In particular $`\bar w`$ and $`w`$ need not coincide. The comparison is
$$
       \Omega(N)-\Omega(M)
         =16\int_{\mathbb R^3}\bar v
                 \{\Phi(\bar z)-\Phi(z)-d\Phi(z)[\bar z-z]\}\,dp .        \tag{2}
$$
For $`M`$, the regularity and contact data used below are those of Note [J1](J1-Stationary.md), J2 and Q3 as in Note [F11](F11-ShiftedDual.md). The spectrum of $`G^{-1/2} U G^{-1/2}`$ lies in a fixed compact subinterval of $`(0,1)`$ by Note [Q4](Q4-SimplexEntropy.md). For $`N`$, Note [Lat-L1](Lat-L1-LogBlocks.md) §1 and Note [Q4](Q4-SimplexEntropy.md) §§2–3 give a continuous log support on the closed simplex, locally $`C^{1,1}`$ in the interior, with $`0\le\bar U\le\bar G`$ a.e. Both log supports vanish at the vertices.

For either body the dual map covers the whole space by strict convexity and the inward derivative of $`aH`$ at the boundary, as in Note [F11](F11-ShiftedDual.md) §2. It is locally bi-Lipschitz by the Hessian bounds including $`aG`$. Thus $`L=(U+aG)^{-1}`$ a.e. by differentiating inverse maps, and null sets are preserved locally. In particular
$$
              \frac{P}{1+a}\ \le\ L\ \le\ \frac{P}{a}.                   \tag{3}
$$
Using the a.e. Jacobian in the change of variables of Note [F11](F11-ShiftedDual.md) §2 gives area density $`16v\Phi(z)`$ in $`dp`$ by the full unconditional area formula in Note [Lat-L1](Lat-L1-LogBlocks.md) (67) and Note [Q4](Q4-SimplexEntropy.md) §2. The same applies to the target, even if its area is zero.

## 3. The first variation at a rough target

Let $`\rho\,du`$ be the affine area law of $`M`$ normalized by its total mass. Write $`V=U+aG`$ at $`M`$. Consider
$$
           g=(\bar v/v-1)/k,\qquad d_*=\bar x-x
$$
as functions of the reference weight, using $`p=d_x(F+aH)`$. Add a fourth dual entry $`p_4=0`$ in differences. For any two indices,
$$
   p_i-p_j=\log(X_i/X_j)+a\log(w_i/w_j),
   \qquad  w_i\le X_i\le1
$$
at the optimizing point for the log support, and the same holds for the barred variables. This is Note [Lat-L1](Lat-L1-LogBlocks.md) (66) and Note [Q4](Q4-SimplexEntropy.md) (6). In particular $`(1+a)\log\bar w_i\le p_i-p_j`$. With
$$
          \lambda=\frac{a+2/9}{1+a}>0,\qquad
          \theta=\frac{a+1/2}{1+a}>\frac12 ,
$$
Note [F11](F11-ShiftedDual.md) (10) and the free-face estimates there imply
$$
 \begin{array}{ll}
     \bar w_i\le C s^\lambda y_i^\theta\ (i\le3),\quad
         s=1-w_4,\quad y=u/s
              &\text{near the fourth vertex},\\
     \bar w_i\le C w_i^\theta
              &\text{off all vertex neighborhoods}.
 \end{array}                                                            \tag{4}
$$
For the latter eliminate a coordinate bounded below. Permute at the other vertices. In particular corresponding vertices have the same limits. The ratio $`\bar v/v`$ is bounded above and below by positive constants by bounded log supports, and $`g`$ tends to zero at the vertices by the two optimizing inequalities for the Legendre transforms. Elsewhere it has a continuous extension as well by the integrable derivative bounds below.

Put $`B_0=1+\sum_{i=1}^4\bar w_i/w_i`$. It is bounded above near the fourth vertex by a constant times $`1+s^{\lambda-\theta}\sum_{i\le3}u_i^{\theta-1}`$, and off the vertex regions by $`C(1+\sum_i w_i^{\theta-1})`$. These majorants are integrable against $`\rho`$. Indeed $`\rho\le C s^{-1/2}\prod_{i\le3}u_i^{-1/2}`$ near that vertex, so the extra factors in radial and angular coordinates are bounded by $`C(1+s^{\lambda-1}\sum_{i\le3}y_i^{\theta-1})`$ against $`C ds\,dy_1dy_2/\sqrt{y_1y_2y_3}`$. On the remaining region use $`\rho\le C\prod_i w_i^{-1/2}`$.

We claim
$$
           |d_x g|+\|P^{1/2} g'' P^{1/2}\|\le C B_0\quad\text{a.e.}       \tag{5}
$$
The formulas for the first two derivatives of $`-k^{-1}\log(\bar v/v)`$ are $`Vd_*`$ and $`V(\bar L-L)V+(\partial V)d_*`$, as in [F11](F11-ShiftedDual.md) (14). These identities hold locally a.e. by local $`C^{1,1}`$ regularity. At the fourth vertex use (11) there. The diagonal part of the first formula is bounded by $`C B_0`$, the remainder by $`C|d_*|/s\le C B_0`$. For the derivative of $`V`$ use the differentiated diagonal terms $`O(|d_{*,i}|/u_i^2)`$ and remaining terms $`O(|d_*|/s^2)`$ before normalization. The free-face calculation uses $`V=(1/2+a)G+`$ smooth. For the other terms, $`P^{-1/2}\bar P P^{-1/2}\le B_0 I`$ since the covariance of any list under $`\bar w`$ is bounded by testing its centered square at the $`w`$-mean. Also
$$
            |P^{-1/2}d_*|^2=\sum_i(\bar w_i-w_i)^2/w_i\le B_0 .
$$
This handles $`V(\bar L-L)V`$ by (3) and the first-derivative square from exponentiation. This proves (5). Off the vertices the derivative bound implies continuous extension, for instance by moving each point a fraction $`\epsilon`$ toward the center with cost $`O(\epsilon^\theta)`$ locally uniformly there, then using continuity in the interior.

The integral of $`k(g-x\cdot dg)+R:g''`$ against $`\rho`$ is zero, where $`R=\alpha U^{-1}-\beta(G-U)^{-1}`$. To justify this extension of [F11](F11-ShiftedDual.md) (8), compose $`g`$ with the contraction $`x\mapsto(1-\epsilon)x`$ and smooth at scale at most $`\epsilon^2`$ by convolution with a nonnegative smooth unit mass kernel. Apply the smooth pressure formula with the actual vertex values, which tend to zero. This version follows from the zero-trace version by subtracting the affine interpolant. The bounds above give a common integrable majorant. In fact each displaced weight is bounded below by a fixed positive multiple of its original weight, hence the same is true of $`P`$ by the minimum formula for variances. Both exponents $`\lambda-\theta,\theta-1`$ in the cap majorant are negative. For convergence one can first send the smoothing scale to zero for each fixed contraction, then let $`\epsilon\downarrow0`$. Local $`L^1`$ convergence of the Hessians under contraction follows by approximation by continuous functions on compact interior neighborhoods. The common integrable bounds control the boundary strips in both steps.

The perspective derivative in direction $`\bar v-v`$, divided by $`\Omega(M)`$ and written in $`du`$, is now given locally a.e. by Note [F11](F11-ShiftedDual.md) (9). It is integrable, since the increments $`dP=\bar P-P+d_* d_*^t`$ and $`dL=\bar L-L-kd_*d_*^t`$ there are bounded by $`C B_0`$ in the $`P`$ normalization. The matrices in (1) at $`M`$ are bounded below by positive multiples of $`P`$. The extra divergence has zero integral. Indeed $`L dg=-(\bar v/v)d_*`$ exactly. On the truncated face $`w_i=\epsilon`$ the normal flux away from vertices has integral $`O(\epsilon^{\theta-1/2})`$. Near the fourth vertex and $`i\le3`$, (4) and the preceding density bound give at most
$$
             C\epsilon^{\theta-1/2}\int_\epsilon^1
                                    s^{\lambda-\theta-1/2}\,ds=o(1).
$$
Here the other two inverse square roots at fixed sum integrate to $`\pi`$. This tends to zero also in the logarithmic case, and the same estimates apply at the other vertices. The divergence theorem on interior truncations applies to a locally Lipschitz vector field. Subtracting the integrated first variation as in [F11](F11-ShiftedDual.md) §3 proves (2).

## 4. Scalar elimination

Keep $`M,p`$ fixed. Use the normalization of [F11](F11-ShiftedDual.md) F2 by $`P^{-1/2}`$ in an orthonormal basis with normalized $`L`$ diagonal, entries $`1/(a+t_i)`$. Put
$$
  \pi_i=\frac{a(1-t_i)}{a+t_i},\quad \Pi=\operatorname{diag}(\pi_i),\quad
  S_i=\frac{\beta(1+a)}{1-t_i}-\frac{\alpha a}{t_i},
  \qquad Q_i=\delta-S_i,\qquad R_i=(a+t_i)S_i .
$$
Below $`Q,R_0`$ are the diagonal matrices with entries $`Q_i,R_i`$. For any candidate $`\bar w`$ put $`X=P^{-1/2}\bar P P^{-1/2},\ Z=P^{-1/2}d_*`$ in this basis. Parametrize the entire target interval (3) by
$$
   P^{-1/2}\bar L P^{-1/2}
      =X^{1/2}\left[\frac{I}{1+a}+\frac{Y}{a(1+a)}\right] X^{1/2},
                         \qquad 0\le Y\le I .
$$
In this section $`X,Y`$ designate matrices. With $`f(Y)=\det(Y)^\beta\det(I-Y)^\alpha`$, (1) and the first differential in [F11](F11-ShiftedDual.md) §4 give
$$
 \begin{split}
 \Phi(\bar z)/\Phi(z)&=D f(Y),\qquad D=(\det X)^\delta/f(\Pi),\\
 1+d\log\Phi(z)[\bar z-z]&=\ell(Y)=\ell_0+B:Y,\\
 \ell_0&=1-3\delta+(Q+R_0/(1+a)):X+(Q-kR_0)[Z,Z],\\
 B&=X^{1/2}R_0 X^{1/2}/(a(1+a)).
 \end{split}                                                            \tag{6}
$$
For the constant term use $`Q_i+R_i/(a+t_i)=\delta`$. Thus the desired test is $`D f\le\ell`$ on the matrix interval.

Write $`b_i`$ for the eigenvalues of $`B`$, $`m_0=\ell_0+\sum_i\min(b_i,0)`$, and let $`n_0`$ be the number of zero eigenvalues. For nonzero $`b_i`$ put $`e_i=\beta`$ if positive and $`\alpha`$ if negative, and $`s_0=\sum_{b_i\ne0} e_i`$.

* If $`m_0<0`$, the test fails.
* If $`m_0=0,\ s_0<1`$, it fails as well. If $`m_0=0,\ s_0=1`$, the test is
$$
            D(\beta^\beta\alpha^\alpha)^{n_0}
                   \prod_{b_i\ne0}(e_i/|b_i|)^{e_i}\le1 .
$$
* For $`m_0>0`$, or $`m_0=0,\ s_0>1`$, set $`q_i(t)`$ equal to the unique root in $`(0,1)`$ of the indicated scalar quadratic or linear equation. Use the **unique** positive solution $`t`$ of
$$
   \frac{\beta-q_i(t)}{q_i(t)(1-q_i(t))}=\frac{b_i}{t},
     \qquad t=\ell_0+\sum_i b_i q_i(t) .
                                                                         \tag{7}
$$
The test is $`D\prod_i q_i(t)^\beta(1-q_i(t))^\alpha\le t`$.

To verify these rules, diagonalize $`B`$. Keeping only the diagonal entries of $`Y`$ in this basis increases $`f`$ weakly by the determinant bound by the product of the diagonal entries, and leaves $`\ell`$ unchanged. In the interior the increase is strict if $`Y`$ had any off-diagonal entry. For diagonal variables $`q_i`$ the minimum of $`\ell`$ is $`m_0`$. For its nonconstant terms write $`r_i=q_i`$ if $`b_i>0`$ and $`r_i=1-q_i`$ if $`b_i<0`$, so $`\ell=m_0+\sum |b_i|r_i`$ over these terms. With $`m_0=0`$ the power of the numerator at this endpoint under equal scaling of the $`r_i`$ is $`s_0`$, giving failure if $`s_0<1`$, including the identically zero denominator. If $`s_0=1`$, the ratio $`f/\ell`$ has supremum exactly the displayed product without $`D`$, by the weighted arithmetic-geometric mean applied to $`|b_i|r_i/e_i`$. Take $`r_i=\epsilon e_i/|b_i|`$, the free entries equal to $`\beta`$, and send $`\epsilon`$ to zero. If $`s_0>1`$ the ratio tends to zero at $`\ell=0`$ by the same scaling bound. Thus in the last bullet the maximum is interior, since at all other boundary points the numerator vanishes.

At any interior maximum the critical equations are (7), with $`t=\ell`$. The left fraction is strictly decreasing onto $`\mathbb R`$. For $`W(t)=\ell_0+\sum b_i q_i(t)-t`$ one has $`W(0+)=m_0,\ W(+\infty)=-\infty`$, and
$$
     W'(t)=-1+\sum_i\frac{(\beta-q_i(t))^2}
                                   {\alpha q_i(t)^2+\beta(1-q_i(t))^2}.
$$
Each nonconstant summand strictly decreases as $`q_i(t)`$ moves toward $`\beta`$, since its denominator equals its numerator plus $`\alpha\beta`$. Hence $`W`$ is concave, strictly if any $`b_i\ne0`$, and $`W'(0+)=s_0-1`$. This proves existence and uniqueness in the stated cases and verifies the maximum formula.

At coincident weights the test is exactly
$$
            \boxed{\quad
     \sum_i\left[\left(1-\frac{\beta}{\pi_i}\right)_+
                   +\left(\frac{\beta-\pi_i}{1-\pi_i}\right)_+\right]\le1 .
                       \quad}                                            \tag{8}
$$
Indeed $`X=I,\ Z=0,\ \ell(\Pi)=1`$ and $`b_i=(\beta-\pi_i)/(\pi_i(1-\pi_i))`$ in the reference basis. Thus (8) says $`m_0\ge0`$, and $`t=1`$ solves (7). When $`m_0=0`$, the existence of this positive root implies $`s_0>1`$ by strict concavity. In all passing cases the only equality at an interior matrix is $`Y=\Pi`$. If (8) is strict, this is the only equality on the closed interval.

## 5. A region where target curvature can be discarded

There exists $`\epsilon>0`$ such that the scalar test passes with equality only at identical $`z,\bar z`$ whenever
$$
 \begin{split}
       &1-\max_i w_i\le1/256,\quad
          t_1\in[221/1000,23/100],\quad t_2,t_3\in[495/1000,505/1000]
                                  \quad\text{after relabeling},\\
       &\max_i|\bar w_i/w_i-1|\le\epsilon .
 \end{split}                                                            \tag{9}
$$
This assertion applies to the data themselves, without a realization assumption. Indeed in this range $`1/4\le\pi_1\le1/3`$, $`9/100\le\pi_2,\pi_3\le1/8`$, giving a strict uniform margin in (8).

If (9) failed for arbitrarily small $`\epsilon`$, take a sequence of strict violations or of equalities with $`\bar z\ne z`$. Pass to convergent subsequences of the base spectra, shift and normalized target matrices $`Y`$. The variance minimum formula in §3 gives $`X\to I`$, and $`|Z|^2\le\epsilon^2`$. Thus (6) passes to a coincident-weight calculation, regardless of convergence to a lower dimensional face. By (8) and its equality statement $`Y-\Pi\to0`$. In the reference normalization the endpoint $`L`$'s therefore differ by $`o(1)`$. On the whole affine segment in $`z`$, the normalized $`P`$ differs from $`I`$ by $`o(1)`$ and the normalized $`L`$ from its reference by $`o(1)`$, by the two rank-one corrections in Note [F11](F11-ShiftedDual.md) §4. Hence all along it the matrices are admissible with $`t_i\in[11/50,51/100]`$, and $`1-\max w_i\le1/128`$ there. The strict concavity along each such nonconstant segment by [F11](F11-ShiftedDual.md) (6) contradicts the choice of sequence.

The limiting stationary spectrum is $`2/9,1/2,1/2`$ by [F11](F11-ShiftedDual.md) (10), so the first line of (9) holds uniformly sufficiently close to each vertex. For a global pair the second line holds there by [F11](F11-ShiftedDual.md) (12) with equal area. If the two bodies differ, the brace of (2) is positive somewhere away from these tails by [F11](F11-ShiftedDual.md) F1. Thus the scalar test must fail at some such pair of weights. The sign is strict on an open set, so a point can be chosen with strict ordering of the dual entries. The sufficient comparison in §1 follows.

## 6. Which individual weight and Hessian data are feasible?

Set $`p_4=0`$ and assume the four $`p_i`$ are pairwise distinct. For a signed-permutation invariant target the exact constraints on the target weights at this $`p`$ are
$$
      \exp((p_i-p_j)/(1+a))\ \le\ \bar w_i/\bar w_j\
                      \le\ \exp((p_i-p_j)/a) \qquad(p_i>p_j).             \tag{10}
$$
These are linear inequalities on the open simplex after multiplying by $`\bar w_j`$, and for fixed $`p`$ they keep all entries bounded below. For an unconditional target without permutation symmetry, replace them by
$$
     \max_i\bar w_i^{\,1+a}e^{-p_i}\ \le\
                       \min_i\bar w_i^{\,a}e^{-p_i}.                     \tag{11}
$$

In fact the two tuples of physical coordinates and normalized supporting covector entries necessarily have the form
$$
           X'_i=C e^{p_i}\bar w_i^{-a},\qquad
           Y'_i=C^{-1}e^{-p_i}\bar w_i^{1+a},\qquad C>0 .
$$
They have product $`\bar w`$ entrywise and both are bounded above by one. This gives (11). With permutation symmetry there can be no strict reversal of their orders, since transposing two entries of the point would improve its supporting functional. Thus the ordering agrees weakly with that of $`p`$, using $`p_i-p_j=(1+a)\log(X'_i/X'_j)+a\log(Y'_i/Y'_j)`$. This yields (10). Conversely (10) ensures simultaneous ordering and permits both lists to be strictly below one, since their largest entries occur at the same index with product less than one. In the unconditional case a choice of $`C`$ giving both lists at most one is exactly (11).

For sufficiency take the convex hull of all sign copies of $`X'`$, the unit axial points and, when needed, the permuted copies as well. This lies in the cube with unit intercepts. The covector $`Y'`$ supports it at $`X'`$ by ordering or directly in the unconditional case. Hence $`\bar w`$ has the prescribed dual coordinate by Note [Lat-L1](Lat-L1-LogBlocks.md) §1. This includes the weak inequalities.

Under strict inequalities choose $`C`$ giving both lists strictly below one. Instead of the point use a small closed patch of the ellipsoid with semiaxes $`X'_i/\sqrt{\bar w_i}`$ about $`X'`$, taking its convex hull with the axes and all required copies. The ellipsoid has supporting covector $`Y'`$ there. The patch can be chosen inside the cube, with all nontrivial copies strictly below this supporting plane by strict ordering and positivity. Thus for weights near $`\bar w`$ the maximizing log positions agree with the corresponding ellipsoid positions. Indeed their supporting covectors still separate the other pieces, and the supporting inequality on the ellipsoid holds on the patch. The log support on this neighborhood agrees with $`H/2`$ plus an affine function.

Prescribe any $`0<Y<I`$ in (6). This specifies an interior $`\bar L`$ in (3), hence a log Hessian $`\bar L^{-1}-a\bar G`$ strictly between zero and $`\bar G`$. As in Note [F11](F11-ShiftedDual.md) §6, add a quadratic in local $`\bar G`$-normalized coordinates times a radial cutoff in a sufficiently small ball. Use a cutoff from one to zero over a sufficiently long logarithmic interval below the outer radius. Its first two logarithmic derivatives can be arbitrarily small, so the normalized new Hessian stays strictly between zero and the local normalized entropy Hessian in the patch. The perturbation vanishes to first order at the selected point. Make disjoint permuted copies when needed. The unchanged and changed regions together preserve both log convexity conditions and the vertex values. The Note [Lat-L1](Lat-L1-LogBlocks.md) converse therefore gives the required feasible body.

Finally the strict choices of $`\bar w`$ are dense in each stated region. The ball data $`\bar w_i\propto\exp(p_i/(a+1/2))`$ are strict. Use linear interpolation toward them for (10). For (11) use the same interpolation, since each pairwise inequality is the hypograph bound $`\bar w_i\le C_{ij}\bar w_j^{a/(1+a)}`$ with a positive constant. The interior target matrices are dense in the closed interval. Thus if the scalar test fails even at a boundary choice, there are strict data with a strict violation by continuity of (6). The construction realizes that violation for a feasible body on an open set, since its log support is smooth and strictly curved on the chosen patch. This is a pointwise sharpness statement, with the body allowed to depend on the data.

## 7. Inputs and scope

* Note [F11](F11-ShiftedDual.md), (1)–(15) and §6. Shifted chart, stationary pressure including zero vertex traces, cap estimates, dual gradient, curvature sign from (6) and local cutoff construction.
* Note [J1](J1-Stationary.md), J1–2 and (4). Original cube stationary class.
* Note [J2](J2-Critical.md), §§5–6. Stationary coverage.
* Note [Q3](Q3-PlaneProjections.md), §§2–3. Signed reciprocal coordinates and free regularity.
* Note [Q4](Q4-SimplexEntropy.md), §§2–4. Area and bounds on log supports.
* Note [Lat-L1](Lat-L1-LogBlocks.md), §1 (66)–(67). Unconditional log supports, converse and full a.e. area formula.

All targets in the rough extension have unit intercepts, hence interior. The scalar optimization is an upper comparison with independently varying matrices at specified weights. It does not impose the differential equation of a stationary target.

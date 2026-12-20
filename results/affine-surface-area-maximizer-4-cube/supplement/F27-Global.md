# Note F27. The affine area maximizer in the four-dimensional cube

## Statement and reduction

Let $`K=[-1,1]^4`$ and, for $`N\subseteq K`$ compact and convex, take the generalized affine surface area
$$
           \Omega(N)=\int_{\partial N}\kappa_N^{1/5}\,dS ,
$$
using its generalized a.e. curvature, and zero on sets without interior. There is no volume term. We work with this fixed cube and the fixed axes throughout.

**F1.** For the stationary body $`M`$ of Note [F22](F22-FixedRoot.md) F2, one has
$$
 \Omega(N)\le\Omega(M)
    \quad\text{for every compact convex }N\subseteq K,\qquad
             \Omega(N)=\Omega(M)\ \Longrightarrow\ N=M.
$$
Thus any two global maximizers coincide. In particular the trial $`q`$ and the mass formula of [F22](F22-FixedRoot.md) (2),(2a) enclose the global optimum, including $`0\le\Omega(M)-J(q)\le5\cdot10^{-23}`$. In this normalization,
$$
                 27.74524626463<\Omega(M)<27.74524626505 .
$$

**F2.** There is a constant $`c>0`$ such that for every nonempty compact convex $`N\subseteq K`$,
$$
             \Omega(M)-\Omega(N)\ge c\,d_H(M,N)^2 .
$$
The power is sharp. The constant here is existential. No classification of all stationary bodies is asserted.

**Evaluation of the mass enclosure.** The following computation only uses the stationary reference. At a vertex of the simplex in [F20](F20-AxisEnd.md) §2 all the terms of its poles list vanish, since each $`m>0,\ p\ge3`$ in the 353 rows. For the polynomial list, one pair must have sum zero and the other sum one. The index belonging to the former must be zero. In the notation of F20,
$$
 \mathcal P(1,0,0,0)=
  2^{-114}\sum_{(i,j,n,v)\ \mathrm{in\ jac}}
                3v\left(\mathbf1_{j=0}+(-1)^n\mathbf1_{i=0}\right)
              =-5443269490638072838341812714235\cdot2^{-114}.
$$
Indeed $`L_i^*(0)=L_i^*(1)=1,\ J_{ij n}(0)=1`$ for $`j=0`$ and $`J_{ij n}(1)=(-1)^n`$ for $`i=0`$. With $`a_q=(9/2)C`$, [F20](F20-AxisEnd.md) (6) and this vertex value give
$$
 \begin{split}
 .36063434953565731370
 &< a_q=\tfrac92(2/3)^{9/2}\big[\tfrac12+3^{9/4}\mathcal P(1,0,0,0)\big]
       <.36063434953565731371,\\
 27.745246264839506
 &< J_0^{\rm mass}=\frac{32\pi}{7}\left(\frac7{2a_q^2}\right)^{1/5}
       <27.745246264839507 .
 \end{split}
$$
To reproduce, bound each positive radical by consecutive multiples of $`10^{-38}`$ by integer powering, reversing the bounds on the fourth root when multiplied by the negative vertex value. For $`\pi=16\arctan(1/5)-4\arctan(1/239)`$ use the alternating series through 40 and 41 terms. The identity follows by the tangent addition formulas with the angles in the first quadrant. Now use $`|\Omega(M)-J_0^{\rm mass}|<2.03\cdot10^{-10}`$ from [F22](F22-FixedRoot.md) (2a).

**Proof outline.** We compare an arbitrary global maximizer with one stationary body whose gauge is sharply enclosed. Pair the two bodies by a common dual variable. The area difference can be written as an integral, and the pressure equation removes the error term for this reference. A strict defect near equal weights forces any other maximizing body to violate a pointwise inequality somewhere away from equal weights. We exclude that violation by exact inequalities and a finite covering check.

The variables left in the inequality are three reference coordinates, three transverse weight ratios, and a symmetric matrix between zero and the identity. Part A bounds the minimization over the matrix and controls cancellation at nearby weights. Part B uses the determinant on a two-dimensional subspace when the transverse ratios have very different sizes. Part C encloses the data of the stationary reference by those of the explicit trial. Part D verifies whole boxes in the six scalar variables by the preceding estimates. The checks test a continuum of targets for each reference box.

**Why the local reference suffices.** [F22](F22-FixedRoot.md) F2 supplies a genuine stationary body $`M`$ in its prescribed gauge neighborhood. [F25](F25-EqualWeights.md) F2 applies to every global maximizer $`N`$. Such maximizers exist by the upper semicontinuity and compactness input of Note [S1](S1-Stability.md) §7. The symmetry, contacts and smoothness used in the paired weight analysis are conclusions about those maximizers, with their transfer included in [F14](F14-PressureError.md) §§1,6 and [F25](F25-EqualWeights.md) §6. The bodies to which the final area bound applies need no symmetry, smoothness, contacts, or normalization.

Specifically, if $`N\ne M`$, there must be a positive-measure set in the strictly ordered dual chambers where the algebraic gap of [F14](F14-PressureError.md) (5) is **negative**. Indeed the interior pressure error of $`M`$ is zero. Nonnegativity throughout would force vanishing almost everywhere in the exact comparison [F14](F14-PressureError.md) (8). The strict estimate [F25](F25-EqualWeights.md) (1) near equal weights and continuity from the chamber center then force agreement of the two weight maps, which identifies the bodies by [F23](F23-CompactTest.md) §5. This is precisely why a non-strict sign on the remaining region will suffice.

Omit the largest label and name it 0. Number the transverse labels in increasing order $`1,2,3`$. Use $`w,\bar w`$ for the reference and target probabilities, $`r_i=\bar w_i/w_i`$, and $`\xi`$ for the normalized exponentials denoted by $`z`$ in F14. For $`0<\xi_i<\xi_j`$ the required constraints are
$$
       (\xi_i/\xi_j)^{7/2}\ \le\ \bar w_i/\bar w_j\
                          \le\ (\xi_i/\xi_j)^{7/12}.
$$
The scalar $`d_0=(1-\bar w_0)/(1-w_0)`$ is positive. [F24](F24-ExtremeRatios.md) F2 and [F25](F25-EqualWeights.md) F2 restrict the putative negative set to
$$
   \max_{i>0}|r_i-1|>1/64,\qquad \max_i r_i<1024,\qquad d_0>2^{-17}.
$$
[F26](F26-Harmonic.md) F2 further removes $`s\le2^{-10}`$ in the **physical** coordinate of F22. The remaining sector is exactly covered by the relevant portions of F21 panels 7 through 15. To avoid a clash of variables, $`s`$ in the comparison below is a free scale, and physical $`s`$ is always identified separately.

The computation checks the remaining sign for the true $`M`$, allowing every independent symmetric target $`0\preceq Y\preceq I`$ in [F14](F14-PressureError.md) (4). It uses the uniform trial-to-root bounds. It thereby rules out the negative set and proves F1, since some global maximizer exists. The comparison does not require the global maximizer to lie in the local gauge neighborhood.

To obtain F2, [F22](F22-FixedRoot.md) F2 gives index and nullity zero in the full fixed-wall space. Note [J2](J2-Critical.md) J2 (2) therefore applies with no moments, $`z=0`$ and $`P=p_M`$. In dimension four $`\Phi(t)=t^2`$, and near $`M`$ the sup distance of gauges controls Hausdorff distance by the uniform inner and outer ball bounds. This gives F2 locally. The complement of a fixed open Hausdorff neighborhood in the nonempty compact convex subsets of the cube is compact. Its area supremum is strictly less than $`\Omega(M)`$ by F1 and upper semicontinuity, and the Hausdorff diameter is bounded. This proves the global bound. For sharpness take a nonzero smooth perturbation of the gauge supported on a compact free patch, extended with degree one. Both signs of sufficiently small multiples remain convex by positivity of the free Hessian and are feasible by the positive margin to the cube obstacles there. Hausdorff displacement is comparable to the parameter in absolute value, and area has a smooth expansion with vanishing linear term by stationarity. This precludes every smaller power.

## A. Matrix comparison tests

### A1. Target and notation

Keep the original four-cube, zero volume coefficient and the F22 stationary body $`M`$. Use [F25](F25-EqualWeights.md) §§1–3 and all its notation, so $`u_j=r_j-1`$ for the transverse labels and $`s`$ is a free scale. It remains sufficient to test $`\mathcal G\ge0`$ whenever the strictly ordered reference and positive target weights obey [F14](F14-PressureError.md) (2) and
$$
            \|u\|_\infty>1/64,\quad r_i<1024,\quad d_0>2^{-17}.
$$
Here are the formulas used in this test, so the role of the two matrix coefficients is explicit. Write $`P=1-w_0,\ h=\sqrt{w'}`$, with $`w'`$ the transverse triple, $`g=h/\sqrt P,\ J=I-hh^t,\ v_0=-h,\ v_i=J^{1/2}e^{(i)}`$ for $`i>0`$. Put $`D_i=v_i v_i^t/(1-w_i),\ F_i=w_iD_i,\ d_i=(1-\bar w_i)/(1-w_i)`$. Use $`\delta=.08,\ k=2.4,\ \rho=152/875,\ \sigma=2/21,\ K(d)=\rho(d+9.5-10.5d^\sigma)`$, and let $`c_i=A_i/\widehat\Phi`$ be the scalar correction in [F14](F14-PressureError.md) (5). In [F25](F25-EqualWeights.md) §3 and below its column vectors $`A_i`$ are distinguished by a transpose, a component index or the linear expression $`r_i=1+A_i^t u`$. Use
$$
 b_i^*=((2.32+3/19)\xi_i-2.08)/.7,\quad
 f(x)=x^{.2}(1-x)^{.8},\quad
 \mathfrak f(Y)=(\det Y)^{.2}(\det(I-Y))^{.8}.
$$
The two symmetric reference matrices are $`\Pi`$ of [F14](F14-PressureError.md) (4) and $`S=.2\Pi^{-1}-.8(I-\Pi)^{-1}`$ of [F24](F24-ExtremeRatios.md) (2). The vector $`z`$ and matrix $`N`$ in the following formulas are local notation, independent of the earlier name of the competing body. Write
$$
 \begin{split}
 z&=\sum_i\sqrt{w_i}r_i v_i,\qquad
 N=\sum_i r_i v_iv_i^t-zz^t=B_*B_*^t,\qquad E=\sum_i c_i K'(d_i)F_i/.24,\\
 D&=B_*^t(S+E)B_*,\qquad T=\operatorname{sym}((S+E)N),\qquad
                        m=L+\operatorname{tr} T_-,\\
 \Psi&=-z^t S(\Pi+.776I)z+
 \sum_i c_i\{K(d_i)[b_i^*+k(\bar w_i-1/4)]+
            K'(d_i)\operatorname{tr}((\Pi+.2I)F_i(N-d_i I))/.24\},\\
 L&=1+\delta\sum_i(r_i-1)+\Psi-\Pi:T,\qquad
 \mathcal G=L+D:Y-(\textstyle\prod r_i)^\delta\mathfrak f(Y)/\mathfrak f(\Pi).
 \end{split}
$$
Here $`B_*`$ is the factor of [F14](F14-PressureError.md) (4), $`T_-`$ is the nonpositive part and the colon means the trace inner product. The symmetrized matrix has the same trace as $`D`$. The choice of factor merely conjugates $`D`$, so any square factor of $`N`$ gives the same independent-matrix test.

The actual comparison has the matrix $`D`$ of [F25](F25-EqualWeights.md) (2) as its affine coefficient. By [F23](F23-CompactTest.md) §4, one sufficient alternative is to test all independent $`0\le Y\le I`$ in
$$
      L+T:Y\ge(\textstyle\prod r_i)^\delta
                          \mathfrak f(Y)/\mathfrak f(\Pi),                 \tag{1}
$$
with $`T`$ the symmetrized matrix, $`L`$ as in [F25](F25-EqualWeights.md) (2). One may instead test the original coefficient $`D`$ on any part of the domain. This is done in A4, A5 and Part B. We write $`\chi(x)=x-1-\log x`$, $`o=\delta\sum_i A_i`$ as in [F25](F25-EqualWeights.md) §4 and $`s_i=1-w_i`$ as in [F25](F25-EqualWeights.md) §2. Here and below, references with an F number and a section or equation number denote the corresponding input manuscript. Part letters distinguish the internal references.

### A2. A product test for the affine coefficients

A sufficient test for (1) with $`m>0`$ is
$$
       L^{64}\det(LI+T)^{16}\det((L+\operatorname{tr} T)I-T)^4
             (L+\operatorname{tr}T)\ \ge
      \left(\frac{f(.2)^3}{\mathfrak f(\Pi)}\right)^{125}
                           (\textstyle\prod r_i)^{10}.                    \tag{2}
$$
Indeed diagonalize $`T`$ with eigenvalues $`t_j`$. As in [F23](F23-CompactTest.md) §4 use the determinant bound by products of diagonal entries to reduce to diagonal $`Y`$ with entries $`y_j`$. For $`I\subseteq\{1,2,3\}`$ put $`a_I=L+\sum_{j\in I}t_j`$. All eight numbers are positive by $`m>0`$. The affine function $`L+\sum t_j y_j`$ is exactly the sum of $`a_I\prod_{j\in I}y_j\prod_{j\notin I}(1-y_j)`$. Apply weighted arithmetic-geometric means with weights
$`\pi_I=.2^{|I|}.8^{3-|I|}`$.
Their marginals are .2. This gives
$$
       L+T:Y\ \ge\ \frac{\mathfrak f(Y)}{f(.2)^3}\prod_I a_I^{\pi_I}.
$$
Raise to the 125th power and collect factors to obtain (2). More generally positive probabilities $`\pi_I`$ with these marginals give a lower multiplier $`\prod_I(a_I/\pi_I)^{\pi_I}`$ of $`\mathfrak f(Y)`$. The best multiplier equals the minimum ratio. To see this take a minimizing diagonal $`Y`$, necessarily interior as $`m>0`$. Set $`\pi_I`$ proportional to the summands in the affine interpolation. Its $`j`$-th marginal is $`y_j+t_j y_j(1-y_j)/(L+T:Y)=.2`$ by stationarity. Equality holds in arithmetic-geometric means. Only the fixed probabilities are required in (2).

To apply (2) on a box $`u=u_c+v,\ |v_j|\le h_j`$, take a common affine lower support for $`L`$ and enclose $`T=T_c+\sum G_j v_j`$, with interval $`G_j`$ allowed to depend on $`v`$. For the right side bound each $`\log r_i`$ by any positive-point tangent. The logarithm of the left side is concave in the resulting affine data, on the domain of positivity of the two matrices and two scalars, and increasing in $`L`$. Thus it suffices to check this domain and inequality at the eight corners, allowing all enclosed coefficients at each corner. In fact for each fixed point one uses the coefficients chosen there, which are all covered at every corner. The same applies to the affine minimum test $`m>m_0`$ using positivity after shifting $`L`$ by $`-m_0`$, without any determinant product inequality.

### A3. Perturbing the matrix base

In the spectral calculus of [F23](F23-CompactTest.md) §4 let
$$
  \mathcal B(S,D)=\operatorname{tr}\{G(S+D)-G(S)-p(S)D\},\qquad
  \mathcal J(S,D)=\operatorname{tr}\{j(S+D)-j(S)-p(S)D\}.
$$
In this section $`D`$ is a displacement, unrelated to the unsymmetrized target matrix. For all symmetric matrices and $`\|S-S_0\|_F\le e`$,
$$
 \mathcal B(S,D)\ge e^{(5/2)e}\mathcal B(S_0,D),\qquad
 |\mathcal J(S,D)-\mathcal J(S_0,D)|\le .625 e\|D\|_F .                    \tag{3}
$$
To prove the first inequality put $`\phi(X)=-\log\mathfrak f(X)`$ and let $`H_X`$ denote its positive Hessian in the trace metric. For $`X=p(S)`$ we have $`-\nabla\phi(X)=S,\ -Dp(S)=H_X^{-1}`$, bounded above by $`.29I`$ by [F24](F24-ExtremeRatios.md) §3. Along a segment $`S(\tau)`$, write $`X(\tau)=p(S(\tau))`$. Then
$$
 \|\dot X\|_{H_X}^2=\dot S:H_X^{-1}\dot S\le.29\|\dot S\|_F^2,\qquad
   |\dot H_X[U,U]|\le(2/\sqrt{.2})\|\dot X\|_{H_X} H_X[U,U].
$$
Indeed in each log determinant use
$`|\operatorname{tr}(A B^2)|\le\|A\|_F\|B\|_F^2`$
for $`A,B`$ the congruent images of $`\dot X,U`$ by $`X^{-1/2}`$ or $`(I-X)^{-1/2}`$. The derivative contributes a factor two. Summing with weights .2 and .8 proves the bound. Applying it to $`U=H_X^{-1}V`$ and differentiating the inverse gives the same relative derivative estimate on $`H_X^{-1}`$. Since $`2\sqrt{.29/.2}<2.5`$, integrate on the straight segment from $`S_0+tD`$ to $`S+tD`$ at each $`0\le t\le1`$. Taylor's integral formula for $`-\mathcal B`$ with Hessian $`H_{p(S+tD)}^{-1}`$ proves the first inequality.

For the second, the trace functions of $`j,G`$ have Hessians between $`-.625I`$ and zero, by $`j'',p'`$ and divided differences, or by the scalar second order inequalities and the squared overlaps argument of [F25](F25-EqualWeights.md) §2. Their Hessian difference has operator norm at most .625. Differentiating $`\mathcal J`$ in its first argument gives the gradient $`j'(S+D)-j'(S)-Dp(S)D`$. Integrate the difference of the two operators, the first along $`S+tD`$ and the second fixed at $`S`$, to see the bound.

For use in [F23](F23-CompactTest.md) §4 put $`D=T/s-S,\ U=T-sS`$. Before any Taylor bound in [F25](F25-EqualWeights.md) (3), the lower estimate of the scaled log ratio is
$$
  \Psi+.68 d_s^*(1)+\delta\sum_i d_s^*(r_i)
           +s\mathcal B(S,D)-W^2/(2m-\max(0,W)),
 \quad W=1+o^t u+\Psi-s+s\mathcal J(S,D),                               \tag{4}
$$
where $`d_s^*(r)=r-s-s\log(r/s)`$, requiring $`m>0,\ W<m`$. Choose any $`0<P_0,R<I`$ and set $`S_0=\nabla\log\mathfrak f(P_0),\ A=\nabla\log\mathfrak f(R),\ Y=j'(A),\ \Delta=U-s(A-S_0)`$. For any $`\lambda\ge\exp(2.5 e)`$ we have
$$
 \begin{split}
 s\mathcal B(S,D)&\ge
    \lambda\{(R-P_0):U+s[\log\mathfrak f(P_0)-\log\mathfrak f(R)
                              +(R-P_0):S_0]-.145\|\Delta\|_F^2/s\},\\
 s\mathcal J(S,D)&\in (Y-P_0):U+s[\operatorname{tr}(j(A)-j(S_0))-Y:(A-S_0)]\\
     &\hspace{20mm}+[-.3125\|\Delta\|_F^2/s,0]+[-1,1]\,.625 e\|U\|_F .
 \end{split}                                                             \tag{5}
$$
Indeed $`\mathcal B\le0`$, and (3) allows application of the scalar Taylor bounds to $`S_0+D=A+\Delta/s`$, summed by squared overlaps as in [F25](F25-EqualWeights.md) §2. This retains cancellation at the common base without solving for the optimal scale.

In the first line one may instead charge
$`R:\Delta(T+s(S_0-S)+2.5sI)^{-1}\Delta`$
in the braces, when the inverse argument is positive definite, by the reciprocal tangent in [F23](F23-CompactTest.md) §4. If the scalar base $`a`$ in that tangent satisfies $`a\le-2.5`$, its right side at $`y>-2.5`$ is $`G(a)+p(a)(y-a)(a+2.5)/(y+2.5)\le G(a)\le G(y)`$, so this case works as well. In the second one may replace $`.3125\|\Delta\|^2`$ by $`\operatorname{tr}(J_A\Delta^2)`$ for
$$
       J_A=\tfrac14 R(I-R)((R-.2I)^2+.16I)^{-1}.
$$
Use the tangent majorant for the square root in $`j(y)=(1+y-\sqrt{(y+.6)^2+.64})/2`$, with argument the quadratic under the root. At $`x`$ the loss is bounded by $`(y-x)^2/(4\sqrt{(x+.6)^2+.64})`$. Sum with overlaps and use $`\sqrt{(x+.6)^2+.64}=((p(x)-.2)^2+.16)/(p(x)(1-p(x)))`$.

### A4. A price retaining the positive transverse plane

For a separate sufficient test use the **original** matrix $`D`$ in [F25](F25-EqualWeights.md) (2), and [F24](F24-ExtremeRatios.md) (6). In this section let $`P_\perp=I-gg^t`$ denote orthogonal projection. Suppose we have scalars $`u_0\ge0,\ \Gamma>0`$ such that
$$
 S+(\rho/.24)c_0 F_0+u_0gg^t\succeq \Gamma P_\perp .                     \tag{5a}
$$
Apply [F24](F24-ExtremeRatios.md) §4 with $`U=0`$ in the scalar expressions [F24](F24-ExtremeRatios.md) (7) for the $`r_i,C_i`$, taking $`hI\succeq .776S`$, $`h\ge0`$. To the resulting scalar lower bound before subtracting the determinant term add
$$
        -u_0 \bar w_0 d_0/w_0 + \Gamma P_\perp:W ,
 \qquad W=B_*YB_*^t,\quad B_*B_*^t=N .
$$
This is valid because $`gg^t:W\le gg^t:N=\bar w_0 d_0/w_0`$, by [F25](F25-EqualWeights.md) (5) with $`F_0=w_0gg^t`$. No estimate of the symmetrized matrix $`T`$ is used.

Choose any $`0<\lambda\le\Gamma\bar w_0`$. The eigenvalues of $`\Gamma B_*^t P_\perp B_*`$, in decreasing order, dominate those of $`\lambda P_\perp\operatorname{diag}(r_j)_{j>0} P_\perp`$. Indeed the former equal those of $`\Gamma P_\perp N P_\perp`$, and on the plane the quadratic form of $`N`$ equals that of
$`\operatorname{diag}(r_j)-P(g_jr_j)_j(g_jr_j)_j^t`$
where $`P=1-w_0`$, by [F23](F23-CompactTest.md) §3. Apply Cauchy–Schwarz and $`P\sum g_j^2r_j=1-\bar w_0`$. Hence for some orthogonal conjugate $`Y'`$ of $`Y`$ we have
$$
 \Gamma P_\perp:W\ge \lambda\sum_{j>0} r_j y_j-.2\lambda d_0,\qquad
 y_j=(P_\perp Y'P_\perp+.2gg^t)_{jj},\qquad
                       \mathfrak f(Y)\le\prod_{j>0} f(y_j).
$$
For the last bound split off the radial line in an adapted orthonormal basis, and use the determinant bound by products of diagonal blocks on both $`Y'`$ and $`I-Y'`$. Replace the scalar radial factor by the maximum $`f(.2)`$, and use the same determinant bound in the original basis. Singular cases follow by continuity.

After using the scalar estimates of [F24](F24-ExtremeRatios.md) §4 and absorbing the two negative multiples of $`d_0=\sum g_i^2 r_i`$, suppose we have
$$
        L+D:Y\ge C+\sum_{i=0}^3 a_i r_i+\lambda\sum_{j>0}r_j y_j .
$$
Write $`M\ge f(.2)^3/\mathfrak f(\Pi)`$. Choose $`b_0>0,\ b_j\ge0`$ for $`j>0`$, and $`C'=C+\sum_i\min_{[l_i,h_i]}(a_i-b_i)r_i`$ as in F24. A sufficient condition for strict positivity is
$$
 C'>0,\qquad (C'/.68)^{17} b_0^2>
       M^{25}\delta^8\prod_{j>0}\max_{0\le y\le1}
                    \frac{(f(y)/f(.2))^{25}}{(b_j+\lambda y)^2}.           \tag{5b}
$$
Indeed use the same weighted means as [F24](F24-ExtremeRatios.md) (9) with prices $`b_j+\lambda y_j`$ on the transverse triple. The maxima in (5b) occur at the positive solutions of
$$
 (.92)\lambda y^2+(b_j-.12\lambda)y-.2 b_j=0.
$$
This follows by logarithmic differentiation, with the factor at zero understood by continuity even for $`b_j=0`$. Price proposals require no optimality. The unprojected test [F24](F24-ExtremeRatios.md) (9) can also use $`M`$ in place of $`1.8`$.

### A5. Direct bounds without symmetrizing the target

Define
$$
  \mathcal A=J^{-1/2}S J^{-1/2}
            +\operatorname{diag}\big[c_iw_i K'(d_i)/(.24s_i)\big]_{i>0}
                       +(c_0/.24)K'(d_0)gg^t,\quad
  \mathcal B=\operatorname{diag}(1/r_i)_{i>0}
                         +(P/\bar w_0)gg^t .
$$
Then the eigenvalues of $`D`$ in [F25](F25-EqualWeights.md) (2) are the generalized eigenvalues of $`(\mathcal A,\mathcal B)`$. Indeed the inverse matrix of $`X-P(Xg)(Xg)^t`$, with $`X=\operatorname{diag}(r_i)_{i>0}`$, is exactly $`\mathcal B`$. Use [F26](F26-Harmonic.md) (5) and the displayed expression for $`F_i`$ in [F24](F24-ExtremeRatios.md) §2. We now explain how a few small definiteness tests can give a lower comparison simultaneously for many $`Y`$.

In descending order, find three lower bounds $`\lambda_i`$ for the respective eigenvalues as follows. A lower bound $`-a\le0`$ on the last one follows from $`\mathcal A+a\mathcal B\succeq0`$. The same test on any two-coordinate subspace bounds the middle one below by $`-a`$. These follow by min-max. If the restriction of $`\mathcal A`$ to coordinates $`i,j`$ has lower bound $`m I`$ for $`m\ge0`$, use
$$
    \mathcal B|_{ij}\preceq
           (1+(\bar w_i+\bar w_j)/\bar w_0)\operatorname{diag}(1/r_i,1/r_j)
$$
by Cauchy–Schwarz. This bounds the two largest eigenvalues below by the ordered pair $`m(r_i,r_j)/(1+(\bar w_i+\bar w_j)/\bar w_0)`$. The corresponding single-coordinate test bounds the largest one. Only existence of each bound is required. They may come from different subspaces. To check the matrix tests, use a matrix lower bound for $`\mathcal A`$ by evaluating $`J^{-1/2}(S_t-.0068 I)J^{-1/2}`$ with the actual $`J`$, trial $`S_t`$, and adding each correction at a lower scalar coefficient on its positive matrix, using monotonicity of $`K'`$. Likewise take the lower diagonal entries and a lower coefficient of the rank-one term for $`\mathcal B`$ in the negative eigenvalue tests.

For the scalar $`L`$ one may use [F24](F24-ExtremeRatios.md) (6), bounding $`Z^t S Z`$ directly with $`Z`$ from F24 or by an upper spectral bound times $`\sum_i w_i(r_i-1)^2`$. Maximum and minimum values of $`K`$ on a closed interval follow from convexity and the minimum at one. Use the monotonicity of $`dK'(d)`$ on $`d\ge.08`$, or its expression $`\rho(d-d^\sigma)`$ elsewhere. Take $`l\le L`$, $`h\ge3\log f(.2)-\log\mathfrak f(\Pi)+\delta\sum_i\log r_i`$. Then
$$
 m=l+\sum_i\min(\lambda_i,0)>0,\qquad \log m>h
$$
is sufficient. Alternatively, with the same $`m>0`$, take any $`s>0`$, $`y_i=p(\lambda_i/s)`$, and $`W=l+\sum_i\lambda_i y_i-s`$. It suffices that $`W<m`$ and
$$
  W+s\{\log s-h+\textstyle\sum_i(\log f(.2)-\log f(y_i))\}
                             > W^2/(2m-\max(0,W)).                         \tag{6}
$$
Indeed diagonalize the actual $`D`$, retaining $`l`$ and the three lower coefficients in the affine part. The determinant price is bounded by the diagonal inequality. Then apply the free scale estimate of [F23](F23-CompactTest.md) §4 to the smaller diagonal problem. All choices of $`s`$ and proposed spectral constants are allowed. A failed trial carries no implication.

### A6. Refinements to the local Taylor test

Keep (4). In [F25](F25-EqualWeights.md) §4 one can sharpen the loss $`.145\|V\|^2/s`$ as follows. Put $`H=\phi''(P_0)`$, $`S_0=\nabla\log\mathfrak f(P_0)`$, and suppose $`e\ge\|S-S_0\|_F,\ 0<s_l\le s,\ z\ge2.5\|V\|_F/s_l,\ z<3`$. For any symmetric $`K`$, (3) and its proof give
$$
  -s\mathcal B(S,V/s)\le
   \frac{\exp(2.5e)}{2s_l(1-z/3)}
    \left\{2V:K-K:H[K]+.29\|V-H[K]\|_F^2\right\}.                          \tag{7}
$$
Here $`V=T-sS`$. In fact the inverse Hessian comparison in (3) bounds the Taylor integral from the constant base by
$`\int_0^1(1-t)e^{zt}\,dt\le\frac12(1-z/3)^{-1}`$, by the power series. Also $`V:H^{-1}[V]=2V:K-K:H[K]+(V-H[K]):H^{-1}[V-H[K]]`$. Use $`H^{-1}\preceq .29I`$. Take $`K=\sum u_i K_i`$ with freely proposed coefficient matrices so (7) gives a quadratic bound. For $`\exp(2.5e)`$ one may use $`(1-2.5e/16)^{-16}`$ for $`0\le e<.5`$.

One may replace $`C_0=j'(S)-\Pi`$ in [F25](F25-EqualWeights.md) (4) by $`\widetilde C=j'(S_0)-P_0`$, adding a symmetric error of radius $`1.8\|\Pi-P_0\|_F\sum |u_i|\,\|G_i-\lambda_i S\|_F`$ when the free scale is $`1+\lambda^t u`$ and $`G_i`$ are the displacement coefficients of [F25](F25-EqualWeights.md) (9). Indeed $`j'((\log f)'(p))=.8p^2/((p-.2)^2+.16)`$. Its derivative is $` .32p(1-p)/((p-.2)^2+.16)^2`$. The derivative after subtracting $`p`$ has absolute value at most $`1.8`$ on this interval, using the scalar bound given next and divided differences as in [F24](F24-ExtremeRatios.md) §3.
For $`p\le.32`$, bound $`p(1-p)\le.32\cdot.68`$ and use the denominator at least $`.16^2`$. For $`p\ge.32`$, bound the numerator by $`.08`$ and the denominator by $`.1744^2`$ from below. Both upper bounds are less than 2.8, and the derivative before subtracting $`p`$ is nonnegative.

For Taylor expansions around a center $`u_c`$ with $`u=u_c+v`$, use (6)–(9) of F25 with the following details. In the last term of (6), the sole extra term in the quadratic coefficient (8), compared with a center at zero, is
$$
  -\tfrac12\sum_i c_i a_i''(x_i)
     \,(\Pi+C):U_i(u_c)\, H_iH_i^t/.24
$$
where the second derivative on the intervening segment is used. This is obtained by expanding $`a_i(x_i)U_i(u_c)`$ to second order and $`a_i(x_i)U_i(v)`$ to first order in the scalar coefficient. Similarly (9) holds with $`T_j`$ replaced by the derivative at $`u_c`$, all displacements on its right after that derivative computed at $`v`$, and $`b_i''D_i`$ replaced by $`b_i''D_i-a_i'' U_i(u_c)`$.

For affine scales $`s=s_c+\lambda^t v`$ and $`x=x_c+r^tv`$, with positive center values, the exact tangent remainder for $`d_s^*(x)`$ is
$$
  s\,\chi(s_c x/(s x_c))\ \ge\
  \frac{s_c^2(7A+8B)}{3x_c(A^2+6AB+3B^2)}
                       [(r-(x_c/s_c)\lambda)^tv]^2 ,
                  \quad A=s x_c,\quad B=s_c x.
$$
Use [F23](F23-CompactTest.md) §4. The coefficient decreases in $`x_c,x,s`$ with $`s_c`$ fixed, by differentiating the displayed fraction. This uniformly controls the quadratic coefficient even at very small $`x`$. The formula also applies to the constant entropy input $`x=1`$.

### A7. A lower affine minimum and a local estimate for the scale

For any symmetric $`T_0`$ and symmetric $`R>0`$, put $`B=R^{-1}`$, $`A=(I-\operatorname{sym}(BT_0))/2`$. Then
$$
 m\ \ge\ L+A:T+\tfrac14(\operatorname{tr}(T_0BT_0)-\operatorname{tr}R)
                       -\tfrac14\operatorname{tr}((T-T_0)B(T-T_0)).       \tag{8}
$$
Indeed $`m=L+\tfrac12\operatorname{tr}(T-|T|)`$ in F25. We have $`2\operatorname{tr}|T|\le\operatorname{tr}R+\operatorname{tr}(TBT)`$ by the squared Frobenius norm of $`R^{1/2}-R^{-1/2}|T|`$. Expand at $`T_0`$. The computation uses the Taylor coefficients of $`\Psi+(A-\Pi):T`$ for the first two terms including the linear contribution to $`L`$. The last term uses the secant representation $`T=T_c+\sum G_i v_i`$ and hence gives an interval quadratic in the displacement $`v`$.

Here is a sharper version of the last correction in (4). Suppose $`m\ge m_l>0`$, $`L_l\le L\le L_h`$, $`L_l>m_l`$, $`s\ge s_l>0`$, and $`-N\le W\le P`$, with $`N,P\ge0`$. Let $`q>0`$ be a lower bound for (4) before its last correction. For $`u\ge1`$ set
$$
 C(u)=m_l+(L_l-m_l)\big[1-j'(-u(L_h-m_l)/s_l)\big],
 \qquad
 b_+=\max(P,(P+P^2/q)/2),\quad b_-=N^2/(2q).
$$
The following two tests together suffice for strict positivity in place of the last correction.
$$
  \max\{m_l,C(1)\}>b_+,\qquad
  m_l>b_- \ \text{ or }\ (b_->0,\ C(1+N/b_-)>b_-).                        \tag{9}
$$
The case $`L_l\le m_l`$ can always use $`m_l`$ alone.

In fact let $`F(\theta)`$ be the free scale expression of [F25](F25-EqualWeights.md) §6, using the symmetrized $`T`$. Then $`F(0)\ge q,\ F'(0)=W`$, and
$$
 F''(\theta)=e^\theta\big[L+T:j'(e^\theta T/s)\big]\ge e^\theta m_l .
$$
On $`e^\theta\le u`$ the last lower bound can use $`C(u)`$ in place of $`m_l`$. The eigenvalues of $`T`$ are at least $`m_l-L_h`$, and $`0<j'<1`$ is decreasing. Multiply its upper bound by the sum of the negative eigenvalues and discard the positive contributions. If $`W\ge0`$ the minimizing scale has $`\theta\le0`$, so use $`u=1`$. If $`W<0`$ and $`m_l\le b_-`$, at $`u=1+N/b_-`$ we have $`F'(\log u)\ge -N+C(u)(u-1)>0`$ and the minimum is again within the range of the better bound. With $`C`$ the available constant, integrate to compare with $`F(0)+W\theta+C(e^\theta-1-\theta)`$. Its minimum, since $`W<C`$, loses at most $`W^2/(2C-\max(0,W))`$, as in [F23](F23-CompactTest.md) (11). The two tests in (9) ensure this loss is less than $`q`$ on the respective signs.

## B. The transverse determinant test

### B1. Removing two eigenvalues by a determinant

Use [F24](F24-ExtremeRatios.md) §§2,4, [F25](F25-EqualWeights.md) §§1–3, [F26](F26-Harmonic.md) §§1,3 with $`d=d_0,\ p=\bar w_0,\ P=1-w_0,\ g_i=\sqrt{w_i/P},\ X=\operatorname{diag}(r_i)_{i>0},\ e=\sqrt Xg/\sqrt d`$. Define
$$
  \widehat S=J^{-1/2}S J^{-1/2},\qquad C=(I-Pd\,ee^t)^{1/2}.
$$
Thus $`D`$ of [F25](F25-EqualWeights.md) (2) before symmetrization is orthogonally congruent to
$$
 C\sqrt X\left(\widehat S+\operatorname{diag}
       \big[c_i w_i K'(d_i)/(.24 s_i)\big]_{i>0}
                       + (c_0/.24)K'(d)gg^t\right)\sqrt X C.
$$
Indeed $`v_i=J^{1/2}e^{(i)}`$ for $`i>0`$, $`v_0=-\sqrt P g`$, and the factorization of $`N`$ follows from [F26](F26-Harmonic.md) (5).

Suppose for some $`a>0,H\in\mathbb R`$,
$$
 \widehat S+\operatorname{diag}\big[c_i w_i K'(d_i)/(.24 s_i)\big]_{i>0}
                \succeq aI-Hgg^t .
$$
Then the eigenvalues $`\lambda_1\ge\lambda_2\ge\lambda_3`$ of $`D`$ satisfy
$$
 \lambda_2>0,\quad\lambda_1\lambda_2\ge a^2 r_1r_2r_3/d,\qquad
 \lambda_3\ge-b,\qquad b=p\big[(H-a)d-c_0 d K'(d)/.24\big]_+ .           \tag{1}
$$
Indeed the compression to $`e^\perp`$ dominates the compression of $`aX`$ there. Its determinant is $`a^2\det X\ e^t X^{-1}e=a^2\det X/d`$, giving the first two claims by min-max. Also $`X\succeq d\,ee^t`$ by Cauchy–Schwarz, and $`Ce=\sqrt p e`$. This proves the last assertion without any condition on the sign of $`K'`$.

Write $`L`$ for the scalar part in [F24](F24-ExtremeRatios.md) (6). Suppose $`L-b\ge m>0,\ b\ge b_0\ge0`$. Define for $`0<t<\nu<1`$
$$
 \Phi_\nu(t)=t-\nu\log x-(1-\nu)\log(1-x)-t\log(t/x),
                  \qquad x=(\nu-t)/(1-t),
$$
continuously at $`t=0`$. With $`T=.84-h`$, it suffices for the strict gap that some $`0\le h<.8`$ satisfy
$$
 \log\mathfrak f(\Pi)-1+2\Phi_{.2}(\delta)
   +\delta\log\frac{a^2}{r_0 d}+\Phi_{.8}(h)+h\log b_0
                      +T(1+\log(m/T))>0 .                                 \tag{2}
$$
If $`b_0=0`$, take $`h=0`$ and omit the product with the logarithm.

To prove this claim use the exact log ratio with scale $`\lambda>0`$ as in [F26](F26-Harmonic.md) §3. Since $`D`$ is diagonalizable, the determinant terms can be bounded by products of diagonal entries in its eigenbasis. All scalar diagonal variables $`y`$ then have $`0<y<1`$, endpoints following trivially by positive affine part. The third eigenvalue and constant contribute at least $`m+b(1-y)`$. By (1), we can price the first two variables by
$$
 u y-\nu\log y-(1-\nu)\log(1-y)
       \ge t\log u+\Phi_\nu(t),\qquad u>0.
$$
Indeed minimize over $`u`$ first after subtracting $`t\log u`$, then over $`y`$. Use $`u=\lambda\lambda_j,\ \nu=.2,\ t=\delta`$ for $`j=1,2`$, and use $`1-y,\ u=\lambda b_0,\ \nu=.8,\ t=h`$ for the third variable. The two positive eigenvalues remove $`\delta\log(r_1r_2r_3)`$ by (1). The terms depending on $`\lambda`$ reduce to $`\lambda m-T\log\lambda`$, bounded below by $`T(1+\log(m/T))`$. Finally use $`\lambda=1/(L+D:Y)`$ for each desired $`Y`$. This proves sufficiency without any eigenvalue search.

### B2. Axis coefficients

Let $`x=d-1,\ X_\sigma=1+\sigma x-(1+x)^\sigma\ge0,\ \sigma=2/21,\ \rho=152/875`$. Write $`V_i=\delta-v_i^t j(S)v_i`$, and let $`q`$ be any scalar. Then $`K(d)=\rho X_\sigma/\sigma,\ dK'(d)=\rho[(1-\sigma)x+X_\sigma]`$. In addition to the lower assumption of (1), take
$$
               \widehat S+Hgg^t\preceq\operatorname{diag}(b_i)_{i>0}.
$$
The term $`-.776 Z^t S Z`$ in [F24](F24-ExtremeRatios.md) (6) is bounded below by
$`.776 P H x^2-.776\sum_{i>0}b_i w_i(r_i-1)^2`$.
Consequently a lower bound for $`L-b`$ is the sum of all the transverse correction terms of [F24](F24-ExtremeRatios.md) (6), the three terms
$$
         (V_i-qg_i^2)r_i-.776 b_i w_i(r_i-1)^2
$$
and the minimum over $`\epsilon=0,1`$ of
$$
                 C+A x+B x^2+D X_\sigma .
$$
With $`u=\epsilon(H-a),\ k=c_0\rho,\ f_0=(.2+\epsilon)/.24,\ y=w_0(f_0-\ell_0)`$, their coefficients are
$$
 \begin{split}
 C&=.68+V_0+q-w_0u,\\
 A&=q-(P/w_0)V_0-(w_0-P)u+k(1-\sigma)y,\\
 B&=P[.776H+u-k(1-\sigma)f_0],\\
 D&=k[B_0/\sigma+y-Px(2.4/\sigma+f_0)] .
 \end{split}                                                             \tag{3}
$$
Here $`B_0=b_0^*+2.4(w_0-1/4)`$ is at the reference. This follows by expanding $`\bar w_0=w_0-Px`$ in the radial correction, using $`\sum g_i^2r_i=d`$ and subtracting either zero or the signed expression defining $`b`$. In (3) one may replace $`V_0`$ by a lower bound since its total multiplier $`r_0`$ is positive. For $`D\ge0`$ use the convex tangent of $`X_\sigma`$. If its bound has negative lower endpoint, use the larger endpoint value of $`X_\sigma`$ to charge it. For the quadratic term first bound the coefficient from below, then take a tangent if it is positive. Each transverse term without corrections is concave in the single ratio when $`b_i`$ is nonnegative. For $`b_0`$ in (2) use the minimum over the two endpoints of $`d`$ for $`(H-a-c_0\rho/.24)d+(c_0\rho/.24)d^\sigma`$, by concavity, take the positive part and multiply by a lower bound for $`p`$.

### B3. Sharper compression

In (1) one need not use the minimum eigenvalue twice. Suppose
$$
 T=\widehat S+Hgg^t+\operatorname{diag}
       \big[c_i w_i K'(d_i)/(.24 s_i)\big]_{i>0}\succ0,\quad
 a\le(g^tT^{-1}g)^{-1},\qquad \Delta\le g^t\operatorname{adj}(T)g .
$$
Then (1) holds with $`a^2`$ replaced by $`\Delta`$ in the product and with this $`a`$ in the third eigenvalue bound. Indeed $`T\succeq agg^t`$ by Cauchy–Schwarz. Also the determinant of the compression of $`\sqrt X T\sqrt X`$ to $`e^\perp`$ equals $`r_1r_2r_3\,g^t\operatorname{adj}(T)g/d`$, as follows by the same calculation with the inverse. The upper bound involving the $`b_i`$ is still on $`\widehat S+Hgg^t`$ before the diagonal correction. The log price uses $`\delta\log(\Delta/(r_0 d))`$.

For effective bounds let $`T_t=J_t^{-1/2}S_tJ_t^{-1/2}+H g_tg_t^t`$, at the trial, with
$$
 \tau=\tfrac12(\operatorname{tr} S_t-g_t^t S_t g_t),
      \qquad H=\tau-g_t^t J_t^{-1/2}S_tJ_t^{-1/2}g_t.
$$
Then $`g_t^tT_tg_t=\tau`$, $`\operatorname{tr}T_t=3\tau`$. Suppose
$$
 \|\widehat S+Hgg^t-T_t\|_{\rm op}\le e,\qquad
 \operatorname{diag}[c_i w_i K'(d_i)/(.24s_i)]\succeq E I.
$$
Hence $`T\succeq B=T_t+(E-e)I`$. Take $`w>0`$ with $`B\succeq w I`$, and put
$$
  t=\tau+E-e-.00204\|T_t-\tau I\|_F,\qquad
                            m_g=\|(T_t-\tau I)g\| .
$$
Both $`g^tBg`$ and half the trace of the compression of $`B`$ to $`g^\perp`$ are at least $`t`$, using $`\|g-g_t\|\le .00102`$. Thus valid choices are
$$
  a=\max(w,t-m_g^2/w),\qquad \Delta=w\max(w,2t-w).
$$
Use the Schur complement of the compression of $`B`$ for the first bound. For the second, both compressed eigenvalues are at least $`w`$ and have sum at least $`2t`$. Overestimation of $`m_g`$ preserves the proof.

We give trial transfer details. Write $`v`$ for an upper bound on the reciprocal of $`\sqrt{w_0}`$ at both bodies and $`s`$ for a common upper bound on $`\min(P,w_0)`$ at the trial. By [F24](F24-ExtremeRatios.md) (3),
$$
 \|J^{-1/2}-J_t^{-1/2}\|_{\rm op}\le
       D=.00103(v-1)+.00103 s v^3 .
$$
Use $`J^{-1/2}=I+(1/\sqrt{w_0}-1)gg^t`$, the rank-one projector norm bound by the difference in unit vectors, and the mean value theorem. Thus we may use
$$
 e=.0068 v^2+1.2D(2.003 v+D)+.00102|H|
$$
by [F24](F24-ExtremeRatios.md) (5), since $`\|S_t\|_{\rm op}\le1.2`$.

For sharp prices use a physical identity. At the reference, with physical coordinates $`X_i`$ and gauge $`p`$,
$$
     v_i^t A v_i=\frac{X_i p_{ii}}{\partial_i p}.
$$
This follows from [F24](F24-ExtremeRatios.md) (2) for transverse $`i`$ by $`v_i=J^{1/2}e^{(i)}`$, since the ratio is $`R_{1,ii}/W_i`$ in F22. For label zero, with $`X_0=1`$, use $`p_{00}=\sum_{i,j>0} X_i X_j p_{ij}`$ by homogeneity, and $`J^{-1/2}v_0=-\sqrt{P/w_0}\,g`$. Consequently the ratio changes from its trial value by a relative amount at most .00201 by the F22 Hessian bound and [F24](F24-ExtremeRatios.md) (3). Since $`j(S)=.2I-(2/15)A`$,
$$
 |V_i-V_{i,t}|\le .2\cdot .00202\min(w_{i,t},1-w_{i,t})
       +.00201 |.2(1-w_{i,t})+V_{i,t}-\delta| .                            \tag{4}
$$
To transfer $`V_i-qg_i^2`$ with $`q`$ taken from the trial, add $`.00202 |q| g_{i,t}^2`$.

One more estimate for a small transverse label $`i<3`$ follows directly from [F14](F14-PressureError.md) (2) and [F24](F24-ExtremeRatios.md) §2. Since $`X_i/X_3`$ is positive,
$$
   \frac{r_i}{r_3}\le\left(\frac{X_i w_3}{X_3 w_i}\right)^{5/6},
   \quad \frac{w_i r_i^{12/5}}{w_3 r_3^{12/5}}
      \le \frac{X_i^2 w_3}{X_3^2 w_i}
      \le 1.00201\left(\frac{N_i/W_i}{N_3/W_3}\right)^{7/5}_{\!t}.
$$
Use $`\xi_i/\xi_0=s^{19/14}z_i N_i`$ and $`w_i=s^{9/4}z_i W_i`$ at the trial and the relative error for $`w_3/w_i`$. A resulting upper bound for $`w_i`$ uses the **lower** endpoint of $`r_i`$ and the upper endpoint of $`r_3`$, valid on the entire box before taking either endpoint of the concave transverse term.

## C. Fields and transfer

### C1. Algebra at the trial

We specify all additional fields here. The scalar $`H`$ of Part B will be denoted by $`H_0`$ to distinguish it from the quadratic coefficient matrix used in this part.

Here a subscript $`t`$ means evaluation at the trial. Use $`P_s=s^{9/4}`$ with $`s`$ the physical parameter of F22, $`P=1-w_0,\ z_i=n_i^2`$, $`W_i=w_i/(P_s z_i)`$, $`\mathcal W=\operatorname{diag}(W)`$, $`d=\mathcal W n`$, $`\omega=\sum z_i W_i`$. Then $`P=P_s\omega`$, $`g=\mathcal W^{1/2}n/\sqrt\omega,\ J=I-Pgg^t`$ and
$$
  O=J^{1/2}\mathcal W^{1/2},\qquad \mathcal M=O^t O,\quad
  \mathcal G=\mathcal M^{-1},\qquad A=O^{-t} R_1 O^{-1}.
$$
Thus $`O\mathcal G O^t=I`$ and $`ZO=\sqrt{P_s}\operatorname{diag}(d)`$ for $`Z`$ of [F25](F25-EqualWeights.md) §3. These formulas hold throughout the positive sector and extend in the fields used below by continuity. In the trial code let
$$
 \mathcal V=1.2\mathcal G+.2\mathcal G R_1\mathcal G,\quad
 \mathcal B=.2\mathcal G+1.2R_1^{-1},\quad
 Q=.8\mathcal V-.2\mathcal B-.92\mathcal G,\qquad
 Z_r=-.16\mathcal V+.24\mathcal B .
$$
Then $`OZ_r O^t=.24 S`$, and
$$
 O(Q-2.4 Z_r-.08 \mathcal G) O^t=-j(S)-.776S
$$
by [F24](F24-ExtremeRatios.md) (2). Also $`L=5(\mathcal M-\mathcal V^{-1})`$ has $`.24 O^{-t} L O^{-1}=\Pi+.2I`$. Indeed $`O\mathcal V O^t=1.2I+.2 A`$ and $`\Pi=A(6I+A)^{-1}`$.

Keep the first forty Bernstein tables of F24, zero-based indices 0 through 39. In each symmetric matrix use upper triangular order $`11,12,13,22,23,33`$. Store the following further trial fields.

* 40 through 45 give $`H=-Z(j(S)+.776S)Z^t`$ by the displayed congruence, including both factors $`d_i,d_j`$.
* 46 through 63 give the three $`R_j`$ of [F25](F25-EqualWeights.md) (6), using $`M_j=v_j v_j^t-(w_j/w_0)v_0v_0^t`$, $`R_j=\operatorname{sym}(S M_j)`$.
* 64 through 69 give $`T_t=J^{-1/2}S J^{-1/2}+H_0 gg^t`$. Here $`H_0=\tau-g^t J^{-1/2}S J^{-1/2}g`$ and $`\tau=(\operatorname{tr} S-g^t S g)/2`$ are the scalars of the compression argument. Use $`J^{-1/2}SJ^{-1/2}=\mathcal W^{1/2} Z_r\mathcal W^{1/2}/.24`$. Fields 70 and 71 give $`H_0,\tau`$.
* For labels 0 through 3 store $`V_i=.08-v_i^t j(S)v_i`$ in 72 through 75, with field 72 storing the scaled form $`.08-(.08-V_0)/\omega`$. Restore $`V_0`$ before use. Store $`\ell_i`$ of F24 in 76 through 79. In detail let
$$
  j_r=.2-\tfrac{2}{15}\frac{n^t R_1 n}{\omega w_0}.
$$
Then $`V_0=.08-P j_r,\ \ell_0=n^t L n/(\omega w_0)`$, and for $`i>0`$,
$$
 V_i=.08-.2(1-w_i)+\tfrac{2}{15}R_{1,ii}/W_i,\qquad
 \ell_i=L_{ii}/(W_i(1-w_i)).
$$
These follow by congruence and [F24](F24-ExtremeRatios.md) (2).
* Field 80 is $`q=(\sum_{i>0}(.08-V_i)-3w_0j_r)/2`$, and 81 through 83 are $`V_i-qg_i^2`$, $`i>0`$. The choice of $`q`$ merely changes a splitting of a linear term.

In 46 through 69 a factor $`n_i n_j`$ on off-diagonal entries is omitted in storage and restored in the evaluation. The other new fields are even. This is checked by the parity arithmetic of F22.

### C2. Transfer to the root

Use now unstarred notation at the trial and stars for the true reference at the same physical ray. Use [F24](F24-ExtremeRatios.md) (3)–(5) and keep the original F24 scalar allowances. For transverse labels,
$$
 \|v_i^*-v_i\|\le .00252\sqrt{w_i P}/(1+\sqrt{w_0}),\qquad
 \|v_i^*v_i^{*t}-v_i v_i^t\|_F\le
                       .0052\sqrt{w_i P}/(1+\sqrt{w_0})=:d_i'.
$$
For the first bound use $`v_i=e^{(i)}-\sqrt{w_i}\sqrt{w'}/(1+\sqrt{w_0})`$, transferring the numerator by the two relative square-root bounds, and the denominator by the relative bound $`.001004\sqrt{w_0}/(1+\sqrt{w_0})`$. For the second, the two vector norms are at most one. For label zero the vector error is at most $`.00101\sqrt P`$ and the matrix error is below $`.00204P`$. The changes of $`w_i/w_0`$ are relatively at most .00201. Thus
$$
 \|\Delta M_i\|_F\le d_i'+.0042 P w_i/w_0,\qquad
 \|\Delta R_i\|_F\le .0068(1-w_i+P w_i/w_0)+1.2\|\Delta M_i\|_F .
$$
The bound uses $`\|S_*\|_{\rm op}\le1.2`$. For the projectors $`D_i=v_i v_i^t/(1-w_i)`$ the operator error is bounded by $`(d_i'+.00202w_i)/(1-w_i^*)`$ for $`i>0`$, and by .00102 for $`D_0=gg^t`$. If the bound is $`b_i'`$, use $`|\ell_i^*-\ell_i|\le(.002+.5 b_i')/.24`$, since the projector difference has zero trace and its two possible nonzero eigenvalues are opposite, and $`\|\Pi\|_{\rm op}\le .5`$.

For $`H`$, use $`B,D,\bar e`$ of [F24](F24-ExtremeRatios.md) §3. Then
$$
 Z_*^t=B_z Z^t,\qquad B_z=BJ^{-1/2}D^2J^{1/2}/\sqrt{\bar e}.
$$
This follows from $`Z^t=J^{-1/2}\operatorname{diag}(\sqrt{w'})`$. Consequently
$$
 \|B_z-I\|_{\rm op}\le u=.00146+.00101/\sqrt{w_0}\le.00348
$$
by $`\|B-I\|_F<.00095`$, $`\|D^2-I\|_{\rm op}\le.001,\ |1/\sqrt{\bar e}-1|<.000501`$. Put $`Y=j(S)+.776S`$, $`b\ge\|Y\|_{\rm op}`$. For all vectors $`x,y`$
$$
 \left|x^t(H_*-H)y\right|\le d_H |Z_*^tx|\,|Z_*^ty|,\quad
 d_H=1.0071\{(.00241+.776\cdot.00681)(1+u)^2+b u(2+u)\}.
$$
Indeed expand $`B_z^tY_*B_z-Y`$, use [F24](F24-ExtremeRatios.md) (5) and $`(1-u)^{-2}<1.0071`$. With $`b=1.54`$ by [F24](F24-ExtremeRatios.md) F1 and (2) we may use the constant .0193. A direct Frobenius bound can improve the choice of $`b`$. The factors of this estimate are computed at the root by
$$
   |Z^t u|^2=\sum_{i>0}w_i u_i^2+(P^2/w_0)(\sum g_i^2 u_i)^2.
$$

For a sharper enclosure of $`x^t H x`$ at the trial retain simultaneous affine changes in the three Bernstein coordinates of the cell. On a field $`f`$ with degrees $`n_i`$ write $`f=b+\sum d_i y_i`$ with $`y_i\in[-1,1]`$. Take $`d_i`$ from the signed mean of the eight corner coefficients, zero if $`n_i=0`$. Bound $`b`$ by the convex hull of all control coefficients after subtracting $`\sum d_i(2k_i/n_i-1)`$ at each index, omitting zero degrees, and the existing uniform remainder. This uses the exact Bernstein representation of affine functions. Take the quadratic form for each of the four coefficient matrices and add the absolute bounds of the three slope forms to the radius of the constant form.

## D. Certificate and reproduction

### D1. Coverage of the reference and the target

The physical panel coordinates, in order, are $`s,u,v`$ with $`z=(u,(1-u)v,(1-u)(1-v))`$, as in [F24](F24-ExtremeRatios.md) §§5–6. They are separate from the variables in Part A. Use F24's first stage with 84 fields as in Part C and only the nine panels of the remaining domain. On each panel use the whole rectangle before sorting. The only geometric exclusions are
$$
  u>(1-u)v,\qquad s(1+(1-u)(1-v))>1.
$$
Use the lower endpoints on the left and upper bound on the right in the first exclusion, and the lower bound on the whole left side in the second. The code includes additional slack. An early reference split may immediately discard a child only by these same tests. Shared edges cause no exclusion. The panels with numbers 9, 10 and 11 are each first partitioned into 16 blocks by four successive binary splits, most significant bit first, using the same direction choice at a given parent. Other panels use the entire rectangle as block zero. Thus 54 successful block checks are required.

On each retained reference box keep a list of target boxes. Initially the list consists of $`[0,1024]^3`$ for the transverse ratios. Only positive ratios are required. The target domain needs both ordering bounds of the reduction. Use the probability and ratio bounds from [F24](F24-ExtremeRatios.md) §4, and the following additional trims. For consecutive labels $`i,j`$ in the order $`1,2,3,0`$,
$$
  r_j\ge a_i r_i,\quad r_i\ge b_i r_j,\qquad
  a_i=\frac{w_i}{w_j}(\xi_j/\xi_i)^{7/12},\quad
  b_i=\frac{w_j}{w_i}(\xi_i/\xi_j)^{7/2}.
$$
Indeed these inequalities are just the two target ordering bounds. Both coefficients are at most one by the same bounds for the reference. By [F24](F24-ExtremeRatios.md) §2, $`b_i=(X_i/X_j)^5`$ is unchanged at the same physical ray. Also $`a_i=(w_i X_j/(w_j X_i))^{5/6}`$, so .99832 times a trial lower bound suffices at the root by [F24](F24-ExtremeRatios.md) (3). Use $`\xi_i/\xi_0=s^{19/14}z_i N_i`$ and $`w_i=s^{9/4}z_i W_i`$ on the trial for transverse indices. Lower bounds on $`z_i/z_j`$ are used where required. The computation uses the resulting lower bounds on $`a_i,b_i`$, never division by a vanishing lower bound.

Use $`d_0=\sum_{i>0}g_i^2 r_i`$, $`r_0=1+(P/w_0)(1-d_0)`$, and $`\sum w_i r_i=1`$ to trim further. For $`d_0`$ one may subtract a common scalar from all three ratios and add it back to the result since the coefficients sum to one. The bound $`d_0\ge2^{-17}`$ from the reduction may be imposed. A reversal of lower and upper endpoints proves emptiness. All further tests either apply to a whole box of positive feasible inputs or split again. A target box deferred for more precise reference fields is copied to **both** reference children, with any valid previous trims. Only a successful test or emptiness removes a box. The order and choice of tests and subdivision directions need no analytic estimates of their efficiency.

### D2. Interpreting the tests

Use $`u_i=r_i-1`$ with $`i>0`$ here. On a given reference cell, unless it is split outright, the interval data are available including all transfers of Parts B and C. The following list identifies the positive exit tests. The codes in the output line beginning with “causes” also count intermediate failures that require further subdivision. Those counts are diagnostic only.

* Code 12 uses [F25](F25-EqualWeights.md) (1) when $`\max|u_i|\le1/64`$.
* Code 11 applies the scalar test [F24](F24-ExtremeRatios.md) (7)–(9). Code 13 retains the transverse plane by Part A §4 and uses its positive root formula. In the latter code take $`\lambda=\Gamma p_l`$ rounded down with $`p_l`$ a lower bound for $`\bar w_0`$. Both use the axis tangent of [F24](F24-ExtremeRatios.md) (8), and use a certified upper bound for $`f(.2)^3/\mathfrak f(\Pi)`$.
* Code 15 is the compression of Part B, with one common lower bound $`E\le0`$ for the transverse diagonal correction by monotonicity of $`K'`$. The lower trial eigenvalue bound after subtracting $`eI`$ and the upper diagonal bound after adding $`eI`$ are both verified by positive definiteness. The proposed diagonal upper bound must itself pass as a matrix inequality, with fallback to a separately verified scalar bound. Use the elementary bounds $`r_0 d\le 1/(4Pw_0)`$ and $`r_0 d=d-(P/w_0)(d-1)d`$, with $`d=d_0`$. For each transverse correction in [F24](F24-ExtremeRatios.md) (6) use its interval value over the box, intersecting $`d_i`$ with $`[1/2,2]`$ by $`w_i,\bar w_i\le1/2`$. The choice of $`h`$ in Part B (2) is a proposal in $`[0,.8)`$.
* Code 14 uses Part A §5. Sign checks on $`3\times3`$ and $`2\times2`$ matrices bound the ordered eigenvalues. In the positive two-coordinate test the computation bounds the compressed diagonals from below and the absolute off-diagonal entry from above in the smaller-eigenvalue formula. A single-coordinate bound may improve the largest coefficient separately.
* Code 9 uses [F25](F25-EqualWeights.md) §§3–5 on an origin-centered box containing the target box, including Part A §6 for the sharper loss and the transfer for $`C_0`$. Positive definiteness of the resulting quadratic form suffices, even if some ratios are exactly one.
* Code 10 uses Part A (2) at the eight corners. Its scalar lower support is the direct center value with linear derivative and the minimum of the Taylor quadratic on the box. For $`C=-\Pi`$ the terms involving $`\Pi+C`$ vanish. Code 6 uses only the positivity portion of the corner test, after subtracting the required lower bound on $`m`$. Code 7 checks the affine minimum against the price with factor 1.8 using upper bounds on all ratios.
* Code 8 uses Parts A §§3,6,7. Code 6 uses the same lower estimate before the last correction. More detail follows.

### D3. Center estimates and quadratic bounds

Write a displaced target as $`u=u_c+v`$, $`|v_i|\le h_i`$. Use [F25](F25-EqualWeights.md) (6) at the center for $`\Psi,T-S`$ with Part C's bounds. Use $`Q_C=\Psi+C:(T-S)`$ for any fixed $`C`$ and its first derivative at the center by direct differentiation. Here “fixed” means independent of the displacement inside the target box, so $`C`$ may include reference data. In [F25](F25-EqualWeights.md) (7) the identities $`a_i'=K''-s_i t'`$ and $`b_i'=\bar w_i t'-s_i t`$ are used. For the bounds on the quadratic terms and the secant representation $`T=T_c+\sum G_i v_i`$, use Part A §6. Intersect the interval results for $`L`$ and its first derivative with those using [F24](F24-ExtremeRatios.md) (6). The direct derivative of its $`i`$-th correction in $`x=d_i-1`$, omitting the multiplier $`c_i`$, is
$$
  (B_i-2.4 s_i x)K'-2.4 s_i K+
               (\bar w_i/1.2-w_i\ell_i)t'-s_i t/1.2 ,
$$
where $`B_i`$ is at the reference. For $`\Psi`$ use the Part C matrix $`H`$ and center $`u_c`$ in its quadratic term. Its gradient there is $`2Hu_c`$, with each entry covered by the bilinear error in Part C.

To bound $`m`$ away from zero one can use (8) in Part A or the following direct adaptation of [F25](F25-EqualWeights.md) (10). For $`C=I/2-\Pi`$ the function
$$
        L+\tfrac12\operatorname{tr} T=1+o^t u+Q_C+C:S
$$
is used with its Taylor coefficients. The remaining term $`-\operatorname{tr}|T|/2`$ is $`\sqrt3/2`$-Lipschitz in Frobenius norm. At the center use $`L_c+\operatorname{tr}(T_c)_-`$, or use $`L_c+\operatorname{tr}(T_c)/2`$ with the absolute trace term at the midpoint matrix and its Lipschitz error. For the displacement use $`\sqrt3/2`$ times the norm bound of $`\sum G_i v_i`$ from its Gram matrix. At equality the two independent bounds for the minimum use [F25](F25-EqualWeights.md) §5. A Gram factor for the negative spectral trace is always verified as in that section or replaced by the trivial Frobenius estimate.

For codes 6 and 8 take a proposed scale $`s=s_c+l^t v`$ with verified positive lower bound $`s_l`$. Use Part A (5) with $`P_0`$ the midpoint of the trial $`\Pi`$ interval and $`R`$ a proposed symmetric matrix. Check both bases and their complements positive definite. The quantity $`e`$ bounds $`\|S-S_0\|_F`$ by using the difference between $`S_0`$ and the midpoint of the trial $`S`$ interval plus the Frobenius bound for that midpoint. The scale bound for $`\exp(2.5e)`$ is as in Part A §6. Write
$$
 U=U_c+\sum_i(G_i-l_iS)v_i,\qquad
 \Delta=U_c-s_c(A-S_0)+\sum_i[G_i-l_i(S+A-S_0)]v_i .
$$
In each of the two lines of (5), combine the term $`\Psi`$ and any fixed multiple $`C:U`$ before taking the Taylor bounds. This uses exactly $`Q_C`$, with the affine addition $`(1-s)C:S`$. Terms $`\|\Delta\|^2`$ and weighted analogues are quadratic in the displayed secant coordinates, with interval coefficients. Bound a factor $`1/s`$ in an adverse quadratic by $`1/s_l`$. For the reciprocal alternative use a positive diagonal lower bound for $`T+s(S_0-S+2.5I)`$. With interval argument $`B`$ and positive chosen weights $`w_i'`$, take diagonal entries $`B_{ii}-\sum_{j\ne i}|B_{ij}|w'_j/w'_i`$ at their lower bounds. This works by the weighted square inequality. Invert this bound and use positivity in the trace pairing with the positive factor $`R`$. Similarly the $`J_A`$ alternative uses its exact matrix formula. All independent alternatives may be chosen by estimates of their tightness.

Include the entropy terms of (4) using the center Taylor rule of Part A §6. For their constant terms the minimum over a center interval of a scalar ratio occurs at the closest value to $`s_c`$. Use [F25](F25-EqualWeights.md) §4 to bound each resulting interval quadratic on the box. In detail the lower bound for $`a+b^t v+v^t Qv`$ uses the constant and for each $`i`$ the minimum on $`[0,1]`$ of
$$
 h_i\big[(Q_{ii}h_i-\sum_{j\ne i}|Q_{ij}|h_j)t^2-|b_i|t\big]
$$
with adverse endpoints. This follows by scaling to the unit box and using $`2|t_i t_j|\le t_i^2+t_j^2`$. Negate for the maximum. Use these bounds for $`W\in[w_m,w_p]`$ and the lower estimate $`q`$ in (4) before its last correction. With $`q>0`$, it suffices to have the affine minimum strictly larger than all three numbers
$$
      10^{-14},\qquad w_p,\qquad
       \tfrac12[\max(w_p,0)+\max(w_p^2,w_m^2)/q].
$$
That is just (4), with an extra positive cutoff. Or use Part A (9) with $`P=\max(w_p,0),\,N=\max(-w_m,0)`$, bounding $`L_l,L_h`$ by the same Taylor rule. One may increase $`b_-`$ in both occurrences in Part A (9), as the identical proof then gives $`F'(\log(1+N/b_-))>0`$. The computation uses the rounded-up value in that test.

### D4. Arithmetic and constants

The first stage uses the [F22](F22-FixedRoot.md) §6 and [F24](F24-ExtremeRatios.md) §6 enclosures with the exact normalizations above. Take the same Chebyshev coefficient algebra, rational powers, parity factors and tail rules in those inputs for all new fields. In monomial multi-index storage for the Chebyshev series, after dropping to order zero discard coefficients by the threshold at precision 27, any degree over 18 or total degree over 24, charging their absolute values to the remainder. Convert to tensor Bernstein coefficients at unit $`2^{-31}`$, including the rounding allowance of the conversion. The code checks the parity of all fields and stores one uniform error per field in integer units. Use the same signed-shift de Casteljau bound as F24, adding the degree of the split direction to the parent error. Control values including errors have magnitude less than $`2^{42}`$ in integer units, checked on input and subdivisions. Thus the split additions fit in signed 64 bits. The extra affine-centering allowance in Part C is $`10^{-10}`$. The signed corner sums are exact integers of magnitude less than $`2^{45}`$, all rescaled coefficients and slopes have magnitude below 2048, and there are at most three products by affine coordinates and three subtractions with at most three operations in each coordinate computation. The allowance exceeds the roundoff even summing their absolute error bounds.

The second stage uses the same binary64 center-radius bounds as [F24](F24-ExtremeRatios.md) §6 and [F25](F25-EqualWeights.md) §5. In particular use relative padding $`2^{-46}`$ plus absolute padding $`2^{-970}`$ in the scalar operations of the interval class. Round to nearest, without contraction, reassociation or fast-math options. Conversions, extraction of endpoints, products, reciprocal and positive square root bounds use that same padding. Bounds by magnitudes on a single short dot product, norm or absolute-entry quadratic form have at most 32 operations with nonnegative terms before final padding, so the relative error factor is below $`2^{-46}`$. For these sums the absolute term covers underflows. The magnitudes in a quadratic form in box radii use radii below $`2^{12}`$, so even an absolute rounding error in a partial product subsequently multiplied by that bound is covered. For the upper Euclidean norms evaluated by **len**, the return value is also rounded up to at least $`2^{-460}`$. Indeed the sum of at most nine squares has absolute underflow allowance $`20\cdot 2^{-1074}`$ in addition to the relative errors. Taking a square root costs at most $`2^{-534}`$ for that allowance by $`|\sqrt a-\sqrt b|\le\sqrt{|a-b|}`$. Above $`2^{-461}`$ this is already smaller than $`2^{-70}`$ of the norm, and below it the explicit floor suffices. Other square root bounds of the interval class first enclose their arguments. Fixed nonbinary decimal coefficients in tests are enclosed or have slack as in F24–25. Numerical eigenvectors, approximate inverses used for proposals, candidate scales and the split heuristics do not certify inequalities. Only explicit tests with verified bounds do. Where positive rational powers use floating proposals, verify their order by interval integer powers as in F24. No overflow, invalid operation or division by zero is allowed.

For logarithms write the positive binary64 input as $`2^n y`$ with $`1\le y<2`$, using exact exponent extraction. Evaluate $`n\log2`$ plus the odd series for $`2\operatorname{arctanh}((y-1)/(y+1))`$ through degree 35. The series remainder is at most $`2(1/3)^{37}/(37(1-1/9))`$, also giving the decimal enclosure for $`\log 2`$ by evaluation at $`1/3`$. The computed argument has absolute error below $`2^{-51}`$. In Horner form the arguments of the polynomial in its square lie below .112, the coefficients are at most one, and all partial polynomials have magnitude below 1.13. Thus even allowing $`10^{-14}`$ per step and accumulating without contraction of the errors gives error below $`3\cdot10^{-13}`$ in this term. The $`\log 2`$ constant error is below $`2^{-51}`$ and $`|n|\le1074`$. With the multiplication and final addition roundoff, $`5\cdot10^{-12}`$ padding on the logarithm suffices. For $`K`$ of a center interval in $`x=d-1`$ use the endpoint values, the possible minimum zero and the upper bound $`xK'(d)`$ by convexity. The code allows another $`10^{-10}`$ in the endpoint bounds. For $`x`$ near $`-1`$ the addition $`1+x`$ at an endpoint is exact by the binary subtraction lemma. Otherwise $`d\ge1/2`$, $`|K'|\le1`$ and $`d\le 2048`$ here, well within that allowance. For $`dK'(d)`$ the monotonicity check in Part A §5 follows from $`(.08)^{19}>(2/21)^{21}`$.

A bound on $`\log(f(.2)^3/\mathfrak f(\Pi))`$ comes from F24, direct determinants or Taylor expansion of $`-\log\mathfrak f`$ at the trial interval midpoint $`P_0`$. For the latter check $`P_0`$ in the spectral interval $`[.12,.5]`$ and charge
$$
  \|.2P_0^{-1}-.8(I-P_0)^{-1}\|_F\epsilon_\Pi
                          +8.7\epsilon_\Pi^2 ,
$$
where $`\epsilon_\Pi`$ bounds $`\|\Pi-P_0\|_F`$. Indeed $`.2/.12^2+.8/.5^2<17.4`$ bounds the Hessian on the segment. When a nonlogarithmic price smaller than 1.8 is proposed, its logarithm is checked against the upper bound. The positive definiteness checks on symmetric matrices use the leading minors and the sign choices of [F24](F24-ExtremeRatios.md) §6. For the determinant lower bounds in the product test, replace the diagonal entries by their lower endpoints. Check positivity and bound the determinant of this lowered matrix by the same leading-minor and determinant formulas. Adding back a nonnegative diagonal preserves positive definiteness and increases the determinant weakly, by congruence with the inverse square root. All interval intersections combine enclosures for the same quantity.

Some details about the rounding margins are useful. The constants .0068 and .002 used as plain radii can also be taken strictly smaller. From the two .00292 bounds of [F24](F24-ExtremeRatios.md) §3, the error on $`S`$ is at most $`.00292(1.2\cdot11/9+(2/15)6)<.00663`$ and on $`\Pi`$ at most $`.29\cdot.00663<.00193`$. The unrounded .0193 in Part C has slack greater than .0005 by its displayed formula. For **Cap** the parameters $`\Gamma,u_0`$ are the exact proposed binary numbers. The scalar sum of the .0068 radius and $`\Gamma`$ in the identity coefficient can thus also absorb roundoff on that sum. The .0033 radius used with the product of $`\Pi_t,S_t`$ exceeds the .0024 operator bound of [F24](F24-ExtremeRatios.md) (5). In **Fit** one can use the .0024 bound itself, as it is evaluated there by an enclosed constant. The same strict slack in [F24](F24-ExtremeRatios.md) §2 covers the plain weight and normalized exponential radii. When taking the mean of the three target ratios after subtracting their minimum or maximum, the extra $`10^{-10}`$ covers rounding of these three differences of numbers in $`[0,1024]`$, since the averaging coefficients are nonnegative with sum one.

### D5. Reproduction

Use an isolated directory and the [F21](F21-TrialCheck.md) §8 platform with assertions enabled. Use little-endian inputs, IEC 60559 binary64 and round-to-nearest. Leave EXTRA unset. The four previous inputs are as follows.

* [F20](F20-AxisEnd.md) §8 **axis48-v1.json**, 82008 bytes without final LF.
* [F21](F21-TrialCheck.md) §8 **cert.cc**.
* [F21](F21-TrialCheck.md) §8 **cert.py** saved unchanged as **trial.py**.
* [F22](F22-FixedRoot.md) §8 **force.py**.

Take all source blocks of the appendix using their indicated filenames and **including** the final LF in each. The two Python scripts for the block runs and summary are conveniences. One can instead run the same 54 processes sequentially and inspect each exit and output independently. The batch runner uses at most two such processes at a time and requires new output paths.

~~~sh
g++ -std=c++17 -O3 -march=native -fPIC -shared cert.cc -o cert.so
g++ -std=c++17 -fno-fast-math -ffp-contract=off -frounding-math -O3 -march=native region42.cc -o region42
python3 -B fields3.py 10 9 8 7
python3 -B fields3.py 11 12 13 14 15
python3 -B run42.py 7 8 9 10 11 12 13 14 15
python3 -B validate42.py
~~~

Each process uses **region42** with arguments panel, block, step cap 200000000, subdivision factor 1, reporting level 2. Require process exit zero and **state 1** for every block. An outside block is vacuous. An unresolved box, a cap, or a failed assertion is not a successful check. The program itself checks the two finite subdivision trees. The first has a maximum reference depth of 42 and a limit of 5000000 visited nonexcluded references per block. Every time the second tree splits a target box the code covers the two closed subintervals, or produces the list for continued checking at child references. A target that cannot be resolved at depth 80 or the minimum-width test must transfer or fail. No randomness is used. Numerical proposals can affect counts. Only complete coverage and success on all blocks count.

For a byte comparison the generated first-stage files have these SHA-256 digests on this platform. The files are generated anew from the four earlier inputs and the appendix.

~~~text
086a818b3d1800295b9d3bb69a2491f728ceb7cfb3d29d19bf6c84e37c249907  cache/leaf37_07.bin
cd160e9382da6b291c5f3f7610af23f168f68d38707d8262268fbc9b215038ea  cache/leaf37_08.bin
8833e193e1df7c251b8d785a8ac5e26d31d48217df1abee31f7b7017ee76161c  cache/leaf37_09.bin
d4bde6065b396821d15c080660fa34e0a4bb7a8fb8710a619a906dc2674c14d1  cache/leaf37_10.bin
f8121b61cf001753037e4893182343674c8dbe2c922d10fa2e8af8d652e6f444  cache/leaf37_11.bin
69209044725573cd48a983aaf9a112aa65d4c8dae80b400215fb7274fc11934e  cache/leaf37_12.bin
f92ff26bdb0bf88beb928ff68e207d0ef922dd6e8c15de2d283793fdc90099db  cache/leaf37_13.bin
450b56fa8b7ab5ef2c39b7f7847d08e6862b2ed82a4a24d49fcdd60baeb2f028  cache/leaf37_14.bin
170d62808c29239c934cce6e8e88040a972d08a1fef0112baec1e37c937ee30d  cache/leaf37_15.bin
~~~

### D6. Results of the computation

The full run used GCC 13.3.0 on x86-64 and Python 3.12.3, with the compiler options in D5. The nine first-stage outputs each had 84 fields. In panel order their numbers of stored Bernstein coefficients were 4921, 8699, 14434, 27951, 42191, 33270, 32463, 28075 and 25682. The largest initial uniform errors in integer units were respectively 184, 284, 329, 589, 1284, 993, 892, 786 and 1552.

The second stage gave all 54 required normal exits with state 1, including the vacuous checks. The table gives the numbers of nonexcluded reference visits, target steps after trimming, and successful terminal checks, followed by the maximum reference and target depths. Counts include the work of revisiting boxes after a reference subdivision. A terminal check can include a vacuous case when the test itself proves an empty target range. The counts indicate the scale of the check. The criterion is success in D5.

| Panel | Blocks | References | Target steps | Terminal checks | Reference depth | Target depth |
|---|---|---|---|---|---|---|
| 7 | 1 | 7999 | 871213 | 434736 | 20 | 23 |
| 8 | 1 | 19724 | 1211666 | 604830 | 21 | 22 |
| 9 | 16 | 77716 | 4794508 | 2393697 | 26 | 25 |
| 10 | 16 | 665839 | 38115376 | 19037800 | 30 | 27 |
| 11 | 16 | 770774 | 66788723 | 33369540 | 32 | 31 |
| 12 | 1 | 211682 | 7507155 | 3742574 | 27 | 18 |
| 13 | 1 | 116684 | 3994924 | 1985106 | 27 | 18 |
| 14 | 1 | 34481 | 1431694 | 703943 | 25 | 18 |
| 15 | 1 | 1764 | 116653 | 55045 | 21 | 17 |
| Total or maximum | 54 | 1906663 | 124831912 | 62327271 | 32 | 31 |

The second-stage CPU time was about 3683 seconds summed over the blocks. No step or depth cap was reached.

## Limitations of the individual tests

The product test alone loses the sign near equality. At $`r_i=1`$ take $`Y=\Pi`$ and $`T=S`$. The affine function then agrees with the determinant expression at $`Y`$. If at least two of the three eigenvalues $`t_j`$ are nonzero and $`m>0`$, the inequality from fixed product probabilities in A2 is strict at this $`Y`$. Indeed equality would require the values $`a_I`$ to factor multiplicatively over the three bits. But $`a_\varnothing a_{\{i,j\}}-a_{\{i\}}a_{\{j\}}=-t_i t_j`$. Hence A2 (2) fails there. For instance this happens in the algebraic test with $`\Pi=I/7`$ and $`S=(7/15)I`$. This explains the separate tests retaining equality. The example makes no assertion about the actual reference attaining those data.

Another invalid shortcut is to combine two verified diagonal upper bounds for a matrix by taking coordinatewise minima. Both $`\operatorname{diag}(3,.5)`$ and $`\operatorname{diag}(.5,3)`$ strictly dominate the matrix with zero diagonal and both off-diagonal entries one, but $`.5I`$ does not. This is why the proposed diagonal bound in D2, code 15, requires a fresh matrix test.

## Inputs and scope

* Note [F14](F14-PressureError.md) §§1–3,6, paired coordinates, admissible ratio bounds, exact comparison and symmetry hypotheses.
* Note [F20](F20-AxisEnd.md) §§2,8, the exact dyadic trial and axis data.
* Note [F21](F21-TrialCheck.md) §§2,5,6,8, physical derivatives and verified Chebyshev and Bernstein enclosure operations.
* Note [F22](F22-FixedRoot.md) F2 and §§4,6,8, stationary body, full zero index and nullity, trial fields and enclosures.
* Note [F23](F23-CompactTest.md) §§2–5, comparison in matrix coordinates, scale minimization and identification by paired weights.
* Note [F24](F24-ExtremeRatios.md) F1–2 and §§2–6, vertex frame, coefficient transfer, interval arithmetic, extreme ratios and small radial mean.
* Note [F25](F25-EqualWeights.md) F1–2 and §§2–6, local margin, matrix and derivative identities, necessity of strict negativity.
* Note [F26](F26-Harmonic.md) F2 and §3, effective polar exclusion and covariance identities.
* Note [J2](J2-Critical.md) J2 (2), full-space local area deficit at zero index and nullity for the original cube.
* Note [S1](S1-Stability.md) §§2,7, Hausdorff comparison and fixed-wall compactness and upper semicontinuity.

The comparison is for the original cube with zero volume coefficient. The existence of the stationary reference in its neighborhood, all symmetry and regularity transfers for global maximizers, and the previous comparison results are used as stated in the cited notes. The area claim concerns the full compact convex class. No claim concerns a different functional, a general polytopal container or the classification of nonglobal stationary points.

## Appendix. Source blocks

**region42.cc**

```cpp
#include "tree42.hh"
#include <cfenv>
#include <ctime>
using namespace enclosure;
inline v splits(const Leaf& q){
    v l=q.low(),h=q.high();
    return v{q.id<0?0:q.rad[0]*(2.2+q.pt[0]*2.4), (sqrt(h[1])-sqrt(l[1]))*.85, (sqrt(h[2])-sqrt(l[2]))*.85};
}
inline int pick(v x){int a=0;loop(i)if(x[i]>x[a])a=i;return a;}
struct Task {
   v l{},h{1024,1024,1024};
   int depth=0;
};
struct Work{
   long refs=0,out=0,steps=0,tests=0,passed=0,cap=1000000,maxList=0;
   long counts[24]{},levels[52]{},phases[16]{};
   int dbg=0,maxdepth=0,level=0;
   double coarsen=1;
   double begin=clock();
   double elapsed()const{return (clock()-begin)/CLOCKS_PER_SEC;}
   long refstep=0;
   void print(const Leaf& q, int p=0){
      printf("panel %d state %d refs %ld out %ld count %ld tests %ld passed %ld maxList %ld max depths %d,%d time %.2f\n",q.id,p,refs,out,steps,tests,passed,maxList,level,maxdepth,elapsed());
      printf("causes");for(int k=0;k<16;k++)printf(" %ld",phases[k]);printf("\n");
      if(dbg){
        for(int k=0;k<52;k++)if(levels[k])printf("%d:%ld ",k,levels[k]);
        printf("\n");
      }
      fflush(stdout);
   }
};
struct Stage{
    const Leaf& q;
    Work& s;
    Region r;
    Fit f;
    Tree t;
    vector<Task> pend;
    Stage(const Leaf& a,Work& b):q(a),s(b),r(q),f(r),t(f){}
    int test(Task w){
        v& l=w.l;v& h=w.h;
        if(!t.trim(l,h)){s.out++;return 1;}
        if(++s.steps>s.cap)return -1;
        s.maxdepth=max(s.maxdepth,w.depth);
        v u,e,vq;
        loop(i){
            b x=b::two(l[i],h[i])-1;
            u[i]=x.x;e[i]=x.e;vq[i]=x.mag();
        }
        auto done=[&](int k){s.phases[k]++;s.passed++;return 1;};
        auto defer=[&](int k){s.counts[k]++;pend.push_back(w);return 1;};
        double height=vmax(vq);
        if(height<=.015625)return done(12);
        if((vmax(h)>10 || ip(l,r.D[0]).lo()<.075)&&t.t.ok&&t.t.price(l,h))return done(11);
        if((vmax(h)>3||ip(l,r.D[0]).lo()<.5)&&t.pc.check(l,h))return done(13);
        if(vmax(h)>1.75&&t.pr.check(l,h))return done(15);
        if(vmax(h)>2.7&&t.pn.check(l,h))return done(14);
        if(height<.40 && t.near.check(vq))return done(9);
        if(height<.25&&f.radS>.08)return defer(0);
        double dir=max(.01,norm(vq));
        double err=norm(e)/dir;
        double scale=f.radS*s.coarsen*(height>1.5?min(7.,sqrt(height)*1.3):1);
        if(q.lev<36 && height>3.){
          // preempt subdivision when one reference direction is nearly forced
          double z=f.radS-0.00679;
          if(vmax(l)>8 && z*sqrt(vmax(l))>.19 && err<.43)return defer(5);
          if(dir>9 && z>.032 && err<.12)return defer(5);
        }
        if(f.radS>.016&&err<.3*scale)return defer(1);
        Shape p(t.a,u,e);
        Mover mover(p);
        s.tests++;s.levels[q.lev]++;
        if(height>1.4&&p.ok&&product(p,t.price))return done(10);
        if(mover.check(0))return done(mover.why);
        s.phases[mover.why]++;
        if(w.depth>=80||vmax(e)<2e-6){
            if(q.lev<36)return defer(2);
            printf("FAIL ref %d pos (%g,%g,%g) lev %d step %d at u(%g,%g,%g) h(%g,%g,%g) depth %d\n",q.id,q.pt[0],q.pt[1],q.pt[2],q.lev,mover.why,u[0],u[1],u[2],e[0],e[1],e[2],w.depth);
            mover.check(1);puts("");fflush(stdout);
            return 0;
        }
        double wgt=.45+min(.9,1.5/dir);
        double threshold=(mover.why==5?4.5:2.0)*scale*wgt;
        if(q.lev<35 && f.radS>.012&& err<threshold)return defer(3);
        if(q.lev<35&&height<.22 && f.radS>.047 && mover.why==5)return defer(4);
        int k=0;
        v d=e;
        double drad=max(.00001,1+dot(r.D[0].mid(),u));
        loop(i)d[i]*=sqrt(.08+r.w[i+1].x)/sqrt(.6+abs(u[i]))+1.6*r.D[0][i].x/drad;
        loop(i)if(d[i]>d[k])k=i;
        double z=(l[k]+h[k])*.5;
        if(h[k]+2>3*(l[k]+2))z=sqrt((l[k]+.5)*(h[k]+.5))-.5;
        assert(z>l[k]&&z<h[k]);w.depth++;
        Task left=w;left.h[k]=z;
        int j=test(left);if(j!=1)return j;
        l[k]=z;
        return test(w);
    }
    int visit(const vector<Task>& in){
       if(!t.t.ok || !t.a.good || f.radS>.16 || !t.near.good){
          pend=in;return 1;
       }
       f.center_fields(q);
       for(auto& d:in){
          int j=test(d);if(j!=1)return j;
       }
       return 1;
    }
};
int row(const Leaf& q,const vector<Task>& in,Work& s){
    if(q.outside()){s.out++;return 1;}
    s.refs++;s.level=max(s.level,q.lev);
    if(s.refs>5000000)return -1;
    if(s.dbg>=2&&q.lev<=8){printf("progress lev%d path %llu ref %ld steps %ld t%.3g\n",q.lev,q.path,s.refs,s.steps,s.elapsed());fflush(stdout);}
    if(q.lev<34&&q.id>=11){
       v lo=q.low(),hi=q.high();
       if(q.pt[0]*(1+(1-hi[1])*(1-hi[2]))>1.00001){
          Leaf L,R;q.split(0,L,R);if(R.outside())return row(L,in,s);
       }
       if(q.pt[1]>(1-q.pt[1])*hi[2]+.00001){
          Leaf L,R;q.split(1,L,R);if(R.outside())return row(L,in,s);
       }
    }
    auto step0=s.steps;
    vector<Task> rem;
    {
       Stage a(q,s);
       int j=a.visit(in);if(j!=1)return j;
       rem.swap(a.pend);
    }
    s.maxList=max(s.maxList,long(rem.size()));
    if(s.dbg>=3&&s.refs<60)printf("lev %d %.5g %.5g %.5g got %zu left %zu work %ld\n",q.lev,q.pt[0],q.pt[1],q.pt[2],in.size(),rem.size(),s.steps-step0);
    if(rem.empty())return 1;
    if(q.lev>=42)return 0;
    Leaf L,R;int i=pick(splits(q));q.split(i,L,R);
    int j=row(L,rem,s);if(j!=1)return j;
    return row(R,rem,s);
}
int main(int argc,char** argv){
    static_assert(numeric_limits<double>::is_iec559);
    static_assert((-3LL>>1)==-2);
    static_assert(sizeof(long)>=8&&sizeof(int)==4);
    assert(fegetround()==FE_TONEAREST);
    assert(argc>=3);
    int panel=atoi(argv[1]),block=atoi(argv[2]);
    assert(panel>=7&&panel<=15);
    int n=(panel>=9&&panel<=11)?4:0;
    assert(0<=block&&block<(1<<n));
    Leaf q;q.read("cache",panel);
    for(int k=n-1;k>=0;k--){
        Leaf l,r;int j=pick(splits(q));q.split(j,l,r);
        q=(block>>k)&1?std::move(r):std::move(l);
    }
    printf("block %d %d\n",panel,block);
    Work s;s.cap=argc>3?atol(argv[3]):200000000;
    s.coarsen=argc>4?atof(argv[4]):1;
    s.dbg=argc>5?atoi(argv[5]):1;
    int ret=row(q,vector<Task>{Task{}},s);
    s.print(q,ret);
    assert(!(fetestexcept(FE_DIVBYZERO|FE_OVERFLOW|FE_INVALID)));
    if(ret!=1)return 2;
    return 0;
}
```

**tree42.hh**

```cpp
#pragma once
#include "rank42.hh"
namespace enclosure{
struct Count{
 long n=0,passed=0,empty=0;int depth=0;long phase[16]{},cap=100000;
};
struct Tree{
  const Fit& f;
  const Region& r;
  Tail t;
  const Relative a;
  Near near;Cap pc;Direct pn;Rank pr;double price;
  Count st;
  Tree(const Fit& base):f(base),r(f.r),t(r),a(f),near(f),pc(t),pn(f,t,f.good?lnprice(f):1),pr(f,t,f.good?lnprice(f):1){price=f.good?lnprice(f):1; double cst=exp(price)*1.000001;if(cst<1.8&&logdown(cst).lo()>price)t.cost=cst;}
  bool trim(v& l,v& h){
     if(!t.ok)return true;
     loop(k)h[k]=min(h[k],t.maxr[k+1]);
     b den=r.P/r.w[0];
     double low=(b(t.pmin)/r.w[0]).lo(),high=t.maxr[0];
     auto y=r.D[0];
     for(int it=0;it<2;it++){
        // d is a weighted mean of transverse r
        double mn=max(t.dmin,max(0x1p-17,ip(l,y).lo()));
        double mx=min(t.dmax,ip(h,y).hi());
        if(mn>mx)return false;
        high=min(high,(1+den*(1-b(mn))).hi());
        low=max(low,(1+den*(1-b(mx))).lo());
        for(int k=2;k>=0;k--){
            double b1=k==2?high:h[k+1],b2=k==2?low:l[k+1];
            if(r.ratio[k]>0)h[k]=min(h[k],(b(b1)/r.ratio[k]).hi());
            l[k]=max(l[k],(b(b2)*r.lc[k]).lo());
            if(h[k]<l[k])return false;
        }
        loop(k){
            if(k<2){
               if(r.lc[k]>0)h[k+1]=min(h[k+1],(b(h[k])/r.lc[k]).hi());
               l[k+1]=max(l[k+1],(b(l[k])*r.ratio[k]).lo());
            }
            if(r.w[k+1].lo()>0){
                b z=1-r.w[0]*max(low,(b(l[2])*r.ratio[2]).lo());
                loop(j)if(j!=k)z=z-r.w[j+1]*l[j];
                h[k]=min(h[k],(z/r.w[k+1]).hi());
            }
            if(h[k]<l[k])return false;
        }
     }
     return true;
  }
};
}
```

**rank42.hh**

```cpp
#pragma once
#include "direct42.hh"
namespace enclosure{
inline b lf1(b p){return freq(.2)*ln(p)+freq(.8)*ln(1-p);}
inline b affineG(b j,b beta){
    b p=(beta-j)/(1-j);
    return j-beta*ln(p)-(1-beta)*ln(1-p)-j*ln(j/p);
}
struct Rank{
 const Fit& f;
 const Region& r;
 const Tail& t;
 bool ok=false;
 b base,ap,kap,ell,lin0,q,h,S0;
 v tr,di;
 b rad,tau0,mix0;v pos;
 double price;
 Rank(const Fit& ff,const Tail& tt,double pr):f(ff),r(f.r),t(tt),price(pr){
    if(!f.good||!t.ok||r.id<0||f.radS>.32)return;
    h=r.axis0;
    b hmin=r.rw0;
    b inv=1/hmin;
    b dp=freq(.00103)*positive(inv-1)+freq(.00103)*min(r.P.hi(),r.w[0].hi())*inv*inv*inv;
    b err=freq(.0068)*inv*inv+freq(1.2)*dp*(freq(2.003)*inv+dp)+freq(.00102)*h.mag();
    mat low=r.frame-err.hi()*id(),high=r.frame+err.hi()*id();
    auto eg=eigen(r.frame.mid()).d;
    double m1=vmin(eg)-normop(r.frame.rad())-err.hi()-1.e-6;
    if(m1<=.01||!robust(low-m1*id()))return;
    // Refine the smallest eigenvalue bound.
    double mx=vmax(eg)+normop(r.frame.rad())+err.hi()+1.e-6;
    if(!robust(mx*id()-high))return;
    for(int it=0;it<4;it++){
       double val=.5*(m1+eg[0]);
       if(val>m1&&robust(low-val*id()))m1=val;else eg[0]=val;
    }
    ap=m1;
    mat diff=r.frame-r.tau*id();
    b delta0=freq(.00204)*bound(diff);
    rad=b(err.hi())+delta0;
    tau0=r.tau-rad;
    vec zz0=diff*r.g;
    mix0=err.hi()+b(len(mag(zz0)));
    loop(i)pos[i]=1;
    q=r.qlin;
    loop(i){
       b wi=r.w[i+1];
       b er=raw_error(r,i+1)+freq(.00202)*r.D[0][i]*q.mag();
       if(i<2)pos[i]=(freq(1.00201)*power((r.NN[i]/r.W[i])*(r.W[2]/r.NN[2]),7,5)).hi();
       tr[i]=mixin(r.resid[i],er.hi()).lo();
       double v1=high[i][i].hi();
       loop(j)if(i!=j)v1+=high[i][j].mag();
       di[i]=min(mx,v1+1e-10);
    }
    if(!robust(mm(diag(di))-high))loop(i)di[i]=mx;
    lin0=f.lin[0].lo();
    ell=f.ell[0];
    kap=r.c[0]*rr0;
    S0=freq(.68)+q+lin0;
    base=3*lf1(freq(.2))-price-1+2*affineG(delta,freq(.2));
    ok=true;
 }
 // C+A x+B x^2 +D (1+sigma x-d^sigma)
 static b minax(b C,b A,b B,b D,double l,double u){
    b x=b::two(l,u)-1;
    double z=x.x;
    double a=A.x,b0=B.lo(),d=max(0.,D.lo());
    for(int i=0;i<4;i++){
       double t=max(l,min(u,1+z)),c=sig*pow(t,sig-1);
       double g=a+2*b0*z+d*(sig-c);
       double gp=max(.001,2*b0+(1-sig)*d*c/t);
       z=clamp(z-g/gp,l-1,u-1);
    }
    b p=b(1)+z;
    if(p.lo()<=0)return b(-1e10);
    if(D.lo()>0){
       b d0=power(p,2,21)/p;
       C=C+D.lo()*(1-d0*(1+(1-sigma)*z));
       A=A+D.lo()*sigma*(1-d0);
    }else{
       b T1=1+sigma*(b(l)-1)-power(b(l),2,21);
       b T2=1+sigma*(b(u)-1)-power(b(u),2,21);
       C=C+b(D.lo())*max({0.,T1.hi(),T2.hi()});
    }
    if(B.lo()>0){
       C=C-b(B.lo())*square(b(z));
       A=A+2*b(B.lo())*z;
    }else C=C+b(B.lo())*square(x);
    return C+A*x;
 }
 b axis(double dl,double dh,double a,int neg)const{
    b x=b::two(dl,dh)-1;
    b w=r.w[0],P=r.P;
    b diff=neg?(h-a):b(0);
    b f0=(freq(.2)+neg)/at;
    b y=w*(f0-ell);
    b C=S0-w*diff;
    b A=q-P/w*lin0-(w-P)*diff+kap*(1-sigma)*y;
    b B=P*(freq(.776)*h+diff-kap*(1-sigma)*f0);
    b D=kap*(r.B[0]/sigma+y-P*x*(kappa/sigma+f0));
    return minax(C,A,B,D,dl,dh);
 }

 bool check(v lo,v hi,int db=0)const{
    if(!ok)return false;
    const auto& g=r.D[0];
    double cl=vmin(lo),ch=vmax(hi);
    double dl=max({0x1p-17,t.dmin,below(ip(lo,g)),cl});
    double dh=min({t.dmax,above(ip(hi,g)),ch});
    v vl=lo,vh=hi;
    loop(i){vl[i]-=cl;vh[i]-=ch;}
    dl=max(dl,(b(cl)+ip(vl,g)-1e-10).lo());
    dh=min(dh,(b(ch)+ip(vh,g)+1e-10).hi());
    if(dl>dh)return true;
    double pl=max(t.pmin,(1-r.P*dh).lo()),pu=min(t.pmax,(1-r.P*dl).hi());
    if(pl>pu)return true;
    b add;
    double a=ap.lo(),E=0;
    loop(i){
       int j=i+1;
       b w=r.w[j];
       double p=min(t.p[j],(w*hi[i]).hi());
       double d1=max(.5,((1-b(p))/r.sw[j]).lo());
       double d2=min(2.,((1-w*lo[i])/r.sw[j]).hi());
       if(d2<d1)return true;
       b ss=b::two(d1,d2);
       b K=adjK(ss),tk=adjL(ss);
       if((w*lo[i]).lo()>p)return true;
       b pp=b::two(max(0.,(w*lo[i]).lo()),p);
       b cb=r.c[j]*((r.B[j]+kappa*(pp-w))*K+tk*(pp/L0-w*f.ell[j]));
       add=add+cb;
       E=min(E,(r.c[j]*w/r.sw[j]/at*dk1(b(d1))).lo());
       b wu=w;
       if(lo[i]>3&&i<2&&lo[i]>hi[2]){
          double ub=(b(pos[i])*r.w[3]*power(b(hi[2])/lo[i],12,5)).hi();
          wu=b(min(w.hi(),ub));
       }
       auto atp=[&](double x){
          b B=wu*square(b(x)-1);
          double ub=B.hi();
          return b(tr[i])*x-freq(.776)*di[i]*ub;
       };
       b v1=atp(lo[i]),v2=atp(hi[i]);
       add=add+min(v1.lo(),v2.lo());
    }
    a=(ap+E).lo();
    if(a<=.01)return false;
    b tau1=tau0+E;
    b qa=tau1-square(mix0)/a;
    b discr=b(a)*max(a,(2*tau1-a).lo());
    a=max(a,qa.lo());
    b q0=axis(dl,dh,a,0),q1=axis(dl,dh,a,1);
    b M=add+min(q0.lo(),q1.lo());
    auto atd=[&](double d){
        return (h-a-kap/at)*d+(kap/at)*power(b(d),2,21);
    };
    double y=max(0.,(b(pl)*min(atd(dl).lo(),atd(dh).lo())).lo());
    if(db)printf("rank a %.4g H %.4g d=[%.4g %.4g] ax %.4g/%.4g add %.4g M %.4g b %.4g perp %.4g ",a,h.x,dl,dh,q0.lo(),q1.lo(),add.lo(),M.lo(),y,vmax(di));
    if(M.lo()<=0)return false;
    // h = y*lambda*(1-p(-y*lambda)) ; .84-h = lambda*M
    double v=0;
    if(y>0){
       double l=0,u=.8;
       for(int it=0;it<10;it++){
           double c=.5*(u+l);
           double g=(.84-c)*y/M.lo();
           if(c<g*(1-pp(-g)))l=c;else u=c;
       }
       v=(l+u)*.5;
    }
    b lift=v>0?affineG(b(v),freq(.8))+b(v)*ln(b(y)):-lf1(freq(.2));
    b exp0=freq(.84)-v;
    b dm=b::two(dl,dh);
    b rg=dm-(r.P/r.w[0])*(dm-1)*dm;
    double gr=min((b(pu)*dh/r.w[0]).hi(),rg.hi());
    if(r.P.lo()>0)gr=min(gr,(.25/(r.P*r.w[0])).hi());
    b gap=base+delta*(ln(discr)-ln(b(gr)))+
            lift+exp0*(1+ln(b(M.lo())/exp0));
    if(db)printf("log gap %.5g\n",gap.lo());
    return gap.lo()>0;
 }
};
}

```

**direct42.hh**

```cpp
#pragma once
#include "cap42.hh"
namespace enclosure{
// Log bound on optimized determinant for eigenvalue lower list and affine lower constant.
inline bool cone(double l,v eig,b price,int db=0){
    b m=l;
    loop(i)if(eig[i]<0)m=m+eig[i];
    if(m.lo()<=0)return false;
    if(logdown(m.lo()).lo()>price.hi())return true;
    double sc=max(m.lo(),l+.2*sum(eig));
    for(int k=0;k<6;k++){
        v r=eig/sc;
        v y=pp(r);
        double g=l+dot(y,eig)-sc,der=1;
        loop(i)der-=bit(r[i])/(.2/bit(y[i])+.8/bit(1-y[i]));
        double s2=sc+g/max(.25,der);
        sc=clamp(s2,m.lo(),max(l+sum(ab(eig)),2*m.lo()));
    }
    if(!isfinite(sc)||sc<1e-10)return false;
    // family Y minimization at sc. Compare actual minimizer via F23
    b lo=b(l)-sc+b(sc)*(ln(b(sc))-price);
    b f=freq(.2)*(ln(freq(.2))+4*ln(freq(.8)));
    b W=b(l)-sc;
    loop(i){
        b w=b(eig[i])/sc;
        b y=(w.x>=0?freq(.4)/(1+w+root(square(w+freq(.6))+freq(.64))):1-freq(1.6)/(1-w+root(square(w+freq(.6))+freq(.64))));
        if(y.lo()<=0||y.hi()>=1)return false;
        b yy=b(eig[i])*y;
        lo=lo+yy+b(sc)*(f-freq(.2)*(ln(y)+4*ln(1-y)));
        W=W+yy;
    }
    if(!(W.hi()<m.lo()))return false;
    b result=lo-square(W)/(2*m-max(W.hi(),0.));
    if(db)printf("cone l %.4g e=[%.4g %.4g %.4g] m %.4g sc %.4g gap %.4g\n",l,eig[0],eig[1],eig[2],m.lo(),sc,result.lo());
    return result.lo()>0;
}
inline b adjK(b d){
   if(!(d.lo()>0))return b(0,1.e20);
   double dl=d.lo(),dh=d.hi();
   b l=KP(dl),h=KP(dh);
   return b::two(max(0.,dl>=1?l.lo():dh<=1?h.lo():0.),max({0.,l.hi(),h.hi()}));
}
inline b adjL(b d){
    if(d.lo()>=.08)return b::two(DK(d.lo()).lo(),DK(d.hi()).hi());
    return rr0*(d-power(d,2,21));
}
struct Direct{
   const Fit& f;
   const Region& r;
   const Tail& t;
   double price;
   b maxS;
   mat D,P,K;
   bool good=false;
   Direct(const Fit& ff,const Tail& tt,double pr):f(ff),r(f.r),t(tt),price(pr){
     if(!f.good||!t.ok||f.radS>.28)return;
     mat eye1=id();
     auto bds=r.P/(1+r.rw0)/r.rw0;
     P=r.Diam[0];
     mat J=eye1+bds*P;
     D=sym(J*(r.St-r.aS0*eye1)*J);
     K=sym(r.Z*(r.St+r.aS0*eye1)*transpose(r.Z));
     double mx=vmax(eigen(r.St.mid()).d)+f.radS+1.e-6;
     maxS=robust((b(mx)-r.aS0)*eye1-r.St)?max(0.,mx):1.2;
     good=true;
   }
   bool check(v lo,v hi,int db=0)const{
      if(!good)return false;
      const auto& g=r.D[0];
      double dl=max({0x1p-17,t.dmin,below(ip(lo,g)),vmin(lo)});
      double dh=min({t.dmax,above(ip(hi,g)),vmax(hi)});
      if(dl>dh)return true;
      double pl=max(t.pmin,(1-r.P*dh).lo()),pu=min(t.pmax,(1-r.P*dl).hi());
      if(pl>pu)return true;
      b d=b::two(dl,dh);
      if(vmin(hi)<=0)return true;
      b r0a=b::two(pl,pu)/r.w[0],r0b=1+(r.P/r.w[0])*(1-d);
      if(r0a.hi()<r0b.lo()||r0a.lo()>r0b.hi())return true;
      b r0=meet(r0a,r0b);
      if(r0.lo()<=0)return false;
      b L=freq(.68)+r0*f.lin[0];
      mat Q=D;
      vec du;
      b z0=0,rs=r0.hi();
      for(int k=0;k<3;k++){
          int j=k+1;
          b w=r.w[j];
          b p=b::two(lo[k],hi[k]);
          b db0=1-(w/r.sw[j])*(p-1);
          double al=max(.5,db0.lo());
          double ah=min(2.,db0.hi());
          if(al>ah)return true;
          b di=b::two(al,ah),z0i=w*p;
          if(z0i.lo()>1||z0i.hi()<0)return true;
          b ub=b::two(max(0.,z0i.lo()),min(1.,z0i.hi()));
          b B=r.B[j]+kappa*w*(p-1);
          b val=B*adjK(di)+adjL(di)*(ub/L0-w*f.ell[j]);
          L=L+p*f.lin[j]+r.c[j]*val;
          Q[k][k]=Q[k][k]+(r.c[j]/at*w/r.sw[j]*dk1(b(al))).lo();
          du[k]=p-1;
          rs=rs*hi[k];
          z0=z0+w*square(du[k]);
      }
      z0=z0+r.w[0]*square(r0-1);
      b B=r.B[0]+kappa*r.P*(1-d);
      b zt=b::two(pl,pu)/L0-r.w[0]*f.ell[0];
      b mark=min(quad(K,du).hi(),(maxS*z0).hi());
      b K0=adjK(d),T0=adjL(d);
      L=L-freq(.776)*mark+r.c[0]*(B*K0+T0*zt);
      if(db)printf("direct dl %.4g dh %.4g r0[%.4g,%.4g] L %.4g charge %.4g ",dl,dh,r0.lo(),r0.hi(),L.lo(),mark.x);
      if(!(L.lo()>0&&rs.lo()>0))return false;
      // Seek negative and positive eigenvalue lower bounds
      b y0=(r.c[0]*dk1(b(dl))/at).lo();
      b shift=(r.P/pu).lo();
      // if no eigenvalue exceeds -L can stop
      double m=L.lo();
      auto pos=[&](double v){
          mat H=Q+(y0+v*shift)*P;
          loop(i)H[i][i]=H[i][i]+b(v)/hi[i];return robust(H);
      };
      if(!pos(m))return false;
      double a=0,b0=m;
      if(pos(0))b0=0;
      else for(int i=0;i<5;i++){
          double c=.5*(a+b0);
          if(pos(c))b0=c;else a=c;
      }
      // Positive eigenvalues via a fixed minor of Q+y0P
      mat H=Q+y0*P;
      v lower{-b0,-b0,-b0};
      double best=-2*m;
      for(int i=0;i<3;i++)for(int j=0;j<i;j++){
          b A=H[i][i].lo(),B=H[j][j].lo(),E=H[i][j].mag();
          b C=.5*(A+B-root(square(A-B)+4*square(E)));
          b den=1+(r.w[i+1]*hi[i]+r.w[j+1]*hi[j])/pl;
          if(C.lo()>=0){
              double e1=(C*lo[i]/den).lo(),e2=(C*lo[j]/den).lo();
              if(e1+e2>best){
                 lower[0]=max(e1,e2);lower[1]=min(e1,e2);best=e1+e2;
              }
          }
      }
      loop(i)if(H[i][i].lo()>0){
          double e=(b(H[i][i].lo())*lo[i]/(1+r.w[i+1]*hi[i]/pl)).lo();
          lower[0]=max(lower[0],e);
      }
      if(lower[1]<0){
         for(int it=0;it<4;it++){
           double c=b0*(.2+.2*it);
           mat V=Q+(y0+c*shift)*P;
           loop(i)V[i][i]=V[i][i]+b(c)/hi[i];
           bool pass=false;
           loop(i)for(int j=0;j<i;j++)if(V[i][i].lo()>0&&(V[i][i]*V[j][j]-square(V[i][j])).lo()>0)pass=true;
           if(pass){lower[1]=-c;lower[0]=max(lower[0],-c);break;}
         }
      }
      if(db)printf("ev %.4g/%.4g/%.4g ",lower[0],lower[1],lower[2]);
      return cone(m,lower,b(price)+delta*ln(rs),db);
   }
};
}

```

**cap42.hh**

```cpp
#pragma once
#include "mover42.hh"
namespace enclosure{
struct Cap {
 const Tail& t;
 const Region& r;
 double lin[4]{},h=0,u=0,gam=0;
 bool ok=false;
 b base;
 explicit Cap(const Tail& p):t(p),r(p.r){
     if(!p.ok||r.P.hi()>.5)return;
     // Keep a positive projected part, paying only on the radial line.
     auto test=[&](double k0,double u0){
        mat A=r.St-(r.aS0+k0)*id()+(rr0/at*r.c[0]*r.w[0]+u0+k0)*r.Diam[0];
        return robust(A);
     };
     gam=.385;
     if(!test(gam,.75)){gam=.18;if(!test(gam,.75))return;}
     double bot=0;u=.75;
     for(int k=0;k<8;k++){
        double m=(bot+u)*.5;
        if(test(gam,m))u=m;else bot=m;
     }
     mat H=freq(.776)*(r.St+r.aS0*id());
     h=max(0.,vmax(eigen(H.mid()).d)+normop(H.rad()))+1.e-6;
     if(!robust(b(h)*id()-H))return;
     base=t.rest-t.h+h;
     mat J=r.Pt*r.St;
     loop4(i)lin[i]=(delta-quad(J,r.V[i])-freq(.0033)*r.sw[i]).lo();
     ok=true;
 }
 // max of (f(y)/f(.2))^25/(v+gamma y)^2
 static b costfactor(double v,double g){
    assert(v>=0&&g>0);
    b c0=freq(.12)*g-v;
    b d=root(square(c0)+freq(.736)*v*g); // 4 * .2 * .92
    b y=c0.x>=0?(c0+d)/(freq(1.84)*g):(freq(.4)*v)/(d-c0);
    assert(y.lo()>0 && y.hi()<1);
    return ipow(5*y,5)*ipow(1.25*(1-y),20)/square(v+g*y);
 }
 bool check(v low,v high,int db=0)const{
     if(!ok)return false;
     double dl=max({0x1p-17,t.dmin,below(ip(low,r.D[0]))});
     double dh=min(t.dmax,above(ip(high,r.D[0])));
     if(dl>dh)return true;
     if(dl>1.5&&vmax(high)<6)return false;
     double pl=max(t.pmin,(1-r.P*dh).lo());
     double pu=min(t.pmax,(1-r.P*dl).hi());
     if(pl>pu)return true;
     double g=(b(pl)*gam).lo();
     double l[4],m[4],a[4],slope;
     l[0]=(b(pl)/r.w[0]).lo();m[0]=min(t.maxr[0],(b(pu)/r.w[0]).hi());
     b cost=base+t.axis(dl,dh,pl,pu,slope);
     b add=b(slope)-b(u)*pu/r.w[0]-freq(.2)*g;
     a[0]=(b(lin[0])-b(h)*pu).lo();
     loop(i){
        l[i+1]=low[i];m[i+1]=min(t.maxr[i+1],high[i]);
        if(r.D[0][i].lo()>0)
            m[i+1]=min(m[i+1],above(b(dh)/r.D[0][i]));
        if(l[i+1]>m[i+1])return true;
        double pp0=min(t.p[i+1],above(r.w[i+1]*m[i+1]));
        a[i+1]=(b(lin[i+1])+add*r.D[0][i]-b(h)*pp0).lo();
     }
     double w=t.cost;
     double v0[4]{};
     // Any b_i>=0 with b0>0 work. The prices below are proposals.
     for(int k=0;k<3;k++){
        double f=1;
        loop4(i){
           double g0=i?g:0;
           double lo=max(1e-10,l[i]),hi=max(lo,m[i]);
           double a1=w*de/hi-g0*pp(g0*hi/w);
           double a2=w*de/lo-g0*pp(g0*lo/w);
           double z=max(i?0.:1e-10,max(a1,min(a[i],a2)));
           if(z<1e-10&&i)z=0;
           v0[i]=z;
           double b0=.12*g0-z;
           double y=g0?(b0>=0?(sqrt(b0*b0+.736*z*g0)+b0)/(1.84*g0):.4*z/(sqrt(b0*b0+.736*z*g0)-b0)):.2;
           double x=w*de/(z+g0*y);
           f*=clamp(x,lo,hi)*pow(y/.2,2.5)*pow((1-y)/.8,10);
        }
        w=t.cost*pow(f,de);
     }
     loop4(i)cost=cost+(b(a[i])-v0[i])*(a[i]>=v0[i]?l[i]:m[i]);
     if(db)printf("cap g=%.4g u=%.4g d=[%.4g,%.4g] cost %.4g ",g,u,dl,dh,cost.lo());
     if(!(cost.lo()>0))return false;
     b L=ipow(cost/freq(.68),17)*square(b(v0[0]));
     b R=ipow(b(t.cost),25)*ipow(delta,8);
     loop(i)R=R*costfactor(v0[i+1],g);
     if(db)printf("log gap %.4g\n",log(L.lo()/R.hi())/25);
     return isfinite(L.lo())&&isfinite(R.hi())&&L.lo()>R.hi();
 }
};
}

```

**mover42.hh**

```cpp
#pragma once
#include "gram42.hh"
namespace enclosure{
// -tr|T| from a free positive definite majorant
inline double shiftedMinimum(const Shape& p,const eigen& eg){
    mat T=p.r.S+p.Tdiff;
    mat U=mm(sym(T.mid())),D=T-U;
    v a;
    loop(i){
       v x=tran(eg.V)[i],c=T.rad()*ab(x);
       loop(k)c=c+p.h[k]*(ab(p.G[k].mid()*x)+p.G[k].rad()*ab(x));
       a[i]=max(.08,sqrt(bit(eg.d[i])+dot(c,c)));
    }
    mat R=mm(sym(eg.op(a)));
    if(!pd(R))return -1.e6;
    mat B=invs(R),A=.5*(id()-sym(B*U)),C=A-p.r.Pi;
    b q=.25*(inn(U,B*U)-trace(R));
    b m=p.base+inn(C,T);
    m=meet(m,p.lv+inn(A,T));
    Loss pen=Loss(D,p.G,B,id()).times(.25);
    vec g=p.f.os+p.deriv(C);
    auto g1=p.ld+dirprod(A,p.J);
    loop(i)g[i]=meet(g[i],g1[i]);
    mat Q=p.c.Q2(C,false);
    return lowerq(q+m-pen.q,g-pen.g,Q-pen.Q,p.h);
}
// Separate the two scale directions. All comparisons retain m>0.
inline bool localCost(const Shape& p,double m,double wp,double wm,double sl,double low){
    if(!(m>0&&low>0))return false;
    double pos=max(0.,wp),neg=max(0.,-wm);
    double c1=max(pos,(.5*(b(pos)+square(b(pos))/low)).hi());
    double c2=(.5*square(b(neg))/low).hi();
    if(m>max(c1,c2))return true;
    const auto& r=p.r;
    mat Q=-freq(.776)*sym(r.Z*r.S*transpose(r.Z));
    loop4(i){
       const auto& d=p.c.dp[i];
       Q=Q+(.5*r.c[i]*(d.ff-d.ag*inn(r.Pi,r.Diam[i])/at))*sq(r.D[i]);
    }
    double ll=lowerq(p.lv,p.ld,Q,p.h),lh=upperq(p.lv,p.ld,Q,p.h);
    if(!(ll>max(c1,c2)))return false;
    auto improved=[&](b u){
        b z=freq(.6)-u*(b(lh)-m)/sl;
        b gain=.5*(1+z/root(square(z)+freq(.64)));
        return (b(m)+gain*(b(ll)-m)).lo();
    };
    if(c1>=m&&!(improved(1)>c1))return false;
    if(c2>=m&&!(improved(1+b(neg)/c2)>c2))return false;
    return true;
}
struct Mover{
    const Shape& p;
    const Relative& a;
    const Region& r;
    v h;
    int why=0;
    explicit Mover(const Shape& s):p(s),a(s.a),r(s.r),h(s.h){}
    static b linentropy(b x,double dx,b s,double sy){
       // secant factor: smallest at maximum x and s
       b u=x.hi(),y=b(u.hi())+dx;
       b z=sy;
       b A=u*z,B=s*y;
       return square(s)*(7*A+8*B)/(3*u*(square(A)+6*A*B+3*square(B)));
    }
    bool check(int db=0){
       auto fail=[&](int k){why=k;return false;};
       if(!p.ok)return fail(1);
       double m=p.minaff(db);
       bool ext=vmax(ab(p.u)+p.h)>1.25;
       eigen eg(r.St.mid()+p.Tdiff.mid());
       if(m<.35)m=max(m,shiftedMinimum(p,eg));
       if(!(m>0)&&!ext)return fail(2);
       b pm=1;
       loop4(i)pm=pm*(b(p.rt[i].hi())+var0(r.A[i],h));
       if(b(m).lo()>(freq(1.8)*power(pm,2,25)).hi()){why=7;return true;}
       // choose a scale and a target matrix
       double sc=p.getscale(eg);
       if(!(sc>.005&&sc<1.e5))return fail(3);
       mat R=mm(sym(eg.op(pp(eg.d/sc))));
       if(!pd(R)||!pd(id()-R))return fail(3);
       mat SA=pinv(R),D=SA-a.S0,Y=gder(R);
       mat C=Y-a.Pi0;
       b qw=inn(SA,R)-inn(a.S0,a.Pi0)-inn(Y,D);
       b deltaS=qw-inn(C,r.S)-1;
       vec gw=p.deriv(C)+p.f.os;
       v ds=gw.mid()/max(.18,-deltaS.x);
       if(dot(ab(ds),h)>.30*sc)ds=ds*(.30*sc/dot(ab(ds),h));
       vec slope=vv(ds);
       double hs=var0(slope,h);
       if(!(hs<.35*sc))return fail(3);
       const double sl=(b(sc)-hs).lo(),sh=(b(sc)+hs).hi();
       mat ds0=r.S+D;
       mat Uc=p.Tdiff+(1-b(sc))*r.S;
       mat V=Uc-b(sc)*D;
       mat M[3],M0[3];
       loop(k){M[k]=p.G[k]-slope[k]*ds0;M0[k]=p.G[k]-slope[k]*r.S;}
       b v2=inn(V,V);
       vec v1=2*dirprod(V,M);
       mat v0=gram(M);
       // W
       b wn=p.base-b(sc)+inn(C,Uc)+b(sc)*qw;
       gw=gw+deltaS*slope;
       mat Qw=p.c.Q2(C,false);
       b cal=freq(.3125)/b(sl);
       mat U0=gram(M0);
       b up=freq(.625)*a.e*(b(bound(Uc))+root(b(var2(U0,h))));
       double wp=upperq(wn+up,gw,Qw,h);
       double wm=lowerq(wn-up-cal*v2,gw-cal*v1,Qw-cal*v0,h);
       if(ext&&wm<-.12){
          auto w1=Loss(V,M,jrad(R),id()).times(1/b(sl));
          wm=max(wm,lowerq(wn-up-w1.q,gw-w1.g,Qw-w1.Q,h));
       }
       if(db)printf("scale %.5g hs %.5g W [%.5g,%.5g] up %.5g ",sc,hs,wm,wp,up.hi());
       if(wp>=m&&m<=0&&!ext)return fail(4);
       // lower gap at chosen scale
       mat c1=a.lambda*(R-a.Pi0);
       b qs=a.lambda*(a.lf0-logphi(R))+inn(c1,a.S0);
       b qc=p.psi+inn(c1,Uc)+b(sc)*qs;
       vec g=p.deriv(c1)+(qs-inn(c1,r.S))*slope;
       b pen=freq(.145)*a.lambda/b(sl);
       Loss l0=Loss(v2,v1,v0).times(pen);
       if(ext){
          mat W0=a.S0+2.5*id();
          mat Rc{},R1[3];
          loop(i)R1[i]=M[i]+slope[i]*(SA+2.5*id());
          if(lowerdiag(Uc+b(sc)*W0,R1,h,Rc)){
             auto u1=Loss(V,M,R,Rc).times(a.lambda);
             if(u1.estimate(h)<l0.estimate(h))l0=u1;
          }
       }
       mat Q=p.c.Q2(c1,false)-l0.Q;
       qc=qc-l0.q;g=g-l0.g;
       if(db)printf("q0=%.5g+-%.5g ",qc.x,qc.e);
       loop4(i){
           b x=p.rt[i];double dx=var0(r.A[i],h);
           qc=qc+delta*entropy(x,sc);
           g=g+delta*((1-b(sc)/x)*r.A[i]-ln(x/sc)*slope);
           Q=Q+delta*linentropy(x,dx,sc,sh)*sq(r.A[i]-(x/sc)*slope);
       }
       qc=qc+freq(.68)*entropy(1,sc);
       g=g+freq(.68)*ln(b(sc))*slope;
       Q=Q+freq(.68)*linentropy(1,0,sc,sh)*sq((1/b(sc))*slope);
       double low=lowerq(qc,g,Q,h);
       if(!(low>0))return fail(5);
       b w2=.5*(b(max(0.,wp))+square(b(max(abs(wm),abs(wp))))/b(low));
       if(db)printf("qc=%.5g+-%g grad %.5g qlow=%.5g w2=%.5g\n",qc.x,qc.e,var0(g,h),low,w2.hi());
       double cutoff=max({wp,w2.hi(),1e-14});
       if(m>cutoff||localCost(p,m,wp,wm,sl,low)){why=8;return true;}
       if(m>=.35&&localCost(p,shiftedMinimum(p,eg),wp,wm,sl,low)){why=8;return true;}
       if(ext&&product(p,0,0,cutoff)){why=6;return true;}
       return fail(4);
    }
};
}

```

**gram42.hh**

```cpp
#pragma once
#include "gm42.hh"
namespace enclosure{
struct Loss{
   b q;vec g;mat Q;
   Loss(b l0,vec l1,mat l2):q(l0),g(l1),Q(l2){}
   Loss(mat V,const mat *M,const mat& P,const mat& R){
      mat H=P*V*R;q=inn(V,H);g=2*dirprod(H,M);
      loop(i){
         mat H1=P*M[i]*R;
         for(int j=0;j<=i;j++) Q[i][j]=Q[j][i]=inn(M[j],H1);
      }
   }
   Loss times(b k)const{return Loss(k*q,k*g,k*Q);}
   double estimate(v h)const{return (q+var0(g,h)+var2(Q,h)).hi();}
};
inline mat jrad(mat R){
   mat d=R-freq(.2)*id();
   return .25*R*(id()-R)*invs(d*d+freq(.16)*id());
}
inline bool lowerdiag(mat A,const mat* M,v h,mat& out){
    loop(k)loop(i)loop(j)A[i][j]=mixin(A[i][j],bigger(h[k]*M[k][i][j].mag()));
    v t;loop(i){if(A[i][i].lo()<=0)return false;t[i]=1/sqrt(A[i][i].x);}
    loop(i){
       b r=A[i][i];loop(j)if(i!=j)r=r-b(A[i][j].mag())*t[j]/t[i];
       if(r.lo()<=0)return false;
       out[i][i]=reciprocal(b(r.lo()));
    }
    return true;
}
}

```

**gm42.hh**

```cpp
#pragma once
#include "middle42.hh"
namespace enclosure{
inline double lodet(mat A){
    loop(i)A[i][i]=b(A[i][i].lo());
    if(A[0][0].x<=0||A[1][1].x<=0||A[2][2].x<=0)return -1;
    auto q=A[0][0]*A[1][1];
    if((q-square(A[0][1])).lo()<=0)return -1;
    b g=A[0][1],h=A[1][2],f=A[0][2];
    b out=q*A[2][2]+2*g*h*f-A[0][0]*square(h)-A[1][1]*square(f)-A[2][2]*square(g);
    if(out.lo()>0)return out.lo();
    return -1;
}
inline b logdown(double x){assert(x>0);return b(lnab(x),6e-12);}
inline b logup(double x){assert(x>0);return b(lnab(x),6e-12);}
inline double lnprice(const Fit& f){
    auto P=f.r.Pi;auto d=det3(P).lo(),g=det3(id()-P).lo();
    b cost=freq(.6)*(ln(freq(.2))+4*ln(freq(.8)));
    b rat=ln(freq(1.8));
    if(d>0&&g>0)rat=b(min(rat.hi(),(cost-freq(.2)*(logdown(d)+4*logdown(g))).hi()));
    mat H=mm(f.r.Pt.mid());
    b dlog=b(bound(pinv(H)))*f.radPi+freq(8.7)*square(b(f.radPi));
    // H and Pi both in [.12,.5] on retained tail boxes
    if(pd(H-freq(.12)*id())&&pd(freq(.5)*id()-H))
       return min(rat.hi(),(cost-logphi(H)+dlog).hi());
    return rat.hi();
}
inline bool product(const Shape& p,double cost,int dbg=0,double requested=-1){
    // Lower bound L on box by Taylor with C=-Pi
    auto& r=p.r;
    mat C=-1.*r.Pi;
    mat T=r.S+p.Tdiff;
    mat Q=-freq(.776)*sym(r.Z*r.S*transpose(r.Z));
    loop4(i){
       const auto& d=p.c.dp[i];
       Q=Q+(.5*r.c[i]*(d.ff-d.ag*inn(r.Pi,r.Diam[i])/at))*sq(r.D[i]);
    }
    b L=p.lv+lowerq(0,vec{},Q,p.h)-max(0.,requested);
    vec g=p.ld;
    if(L.lo()<=0)return false;
    b z=cost;vec prices;
    if(requested<0)loop4(i){
        double x=p.rt[i].x;
        if(!(x>0))return false;
        z=z+delta*(logup(x)+p.rt[i]/x-1);
        prices=prices+(delta/b(x))*r.A[i];
    }
    for(int k=0;k<8;k++){
        v u=p.h;loop(i)if(k>>i&1)u[i]*=-1;
        b l=L+ip(u,g);double ll=l.lo();
        if(!(ll>0))return false;
        mat X=T+combo(u,p.G);
        b full=l+trace(X);
        if(!(full.lo()>0))return false;
        mat L1=X,L2=-1.*X;
        loop(i){
             L1[i][i]=X[i][i]+l;
             L2[i][i]=X[(i+1)%3][(i+1)%3]+X[(i+2)%3][(i+2)%3]+l;
        }
        double d1=lodet(L1),d2=lodet(L2);
        if(!(d1>0&&d2>0))return false;
        if(requested>=0)continue;
        b gc=64*logdown(ll)+16*logdown(d1)+4*logdown(d2)+logdown(full.lo());
        double gap=(gc/125-z-ip(u,prices)).lo();
        if(dbg)printf("gm l %g d1 %g d2 %g z %g gc/125 %g gap %g\n",ll,d1,d2,z.x,gc.x/125,gap);
        if(!(gap>0))return false;
    }
    return true;
}
}

```

**middle42.hh**

```cpp
#pragma once
#include "near38.hh"
namespace enclosure{
inline double lnab(double x){
   assert(x>0&&isfinite(x));int n;
   double y=2*frexp(x,&n);--n;
   double z=(y-1)/(y+1),t=z*z,q=1./35;
   for(int i=33;i>=1;i-=2)q=1./i+t*q;
   return n*.693147180559945309417232121+2*z*q;
}
inline b ln(b x){
   return b::two(lnab(x.lo())-5.e-12,lnab(x.hi())+5.e-12);
}
inline b logphi(mat p){
   return freq(.2)*(ln(det3(p))+4*ln(det3(id()-p)));
}
inline mat pinv(mat p){
    return freq(.2)*invs(p)-freq(.8)*invs(id()-p);
}
inline b entropy(b y,double s){
   if(y.lo()<=s&&s<=y.hi())return 0;
   b t=y.lo()>s?y.lo():y.hi();
   return t-s-b(s)*ln(t/s);
}
inline b Kbox(b x,b k1){
   auto l=x.lo(),h=x.hi();
   b a=KP(l+1),q=KP(h+1);
   double floor=(l>0?a.lo():(h<0?q.lo():0));
   auto both=b::two(max(0.,floor-1e-10),max({0.,a.hi(),q.hi()})+1e-10);
   return meet(both,b::two(0,max(0.,(x*k1).hi())));
}
inline mat gder(mat p){
    mat d=p-freq(.2)*id();
    mat z=d*d+freq(.16)*id();
    return freq(.8)*p*p*invs(z);
}
struct Relative {
   const Fit& f;
   mat Pi0,S0;
   b lf0,lambda;
   double e;
   bool good=false;
   Relative(const Fit& base):f(base){
      if(!f.good)return;
      Pi0=mm(f.r.Pt.mid());
      S0=pinv(Pi0);lf0=logphi(Pi0);
      e=(b(f.radS)+bound(S0-mm(f.r.St.mid()))).hi();
      if(!(e<.3))return;
      lambda=1/ipow(1-b(2.5/16)*e,16);
      good=true;
   }
};
struct Shape {
    const Relative& a;
    const Fit& f;
    const Region& r;
    v u{},h{};
    mat Tdiff,J[3],G[3];
    Curvature c;
    b psi,base,rt[4];
    vec grad,ld;
    b lv;
    bool ok=false;
    Shape(const Relative& r0,v u0,v h0):a(r0),f(a.f),r(f.r),u(u0),h(h0),c(f){
       if(!a.good)return;
       if(!c.boxes(u,h))return;
       vec vu=vv(u), z=transpose(r.Z)*vu;
       Tdiff=combo(u,f.ST)-sym(r.S*sq(z));
       loop(k)J[k]=f.ST[k]-sym(r.S*(outer(r.Z[k],z)+outer(z,r.Z[k])));
       vec hu=f.H*vu;
       psi=dot(vu,hu);grad=2*hu;
       b du=ip(u,r.D[0]);
       b normz=square(r.P*du)/r.w[0];
       loop(i) normz=normz+r.w[i+1]*square(b(u[i]));
       psi=meet(psi,mixin(f.core(vu),(b(f.dH)*normz).hi()));
       b zval=meet(quad(f.Lmat,vu),mixin(quad(r.St,z),(b(r.aS0)*normz).hi()));
       lv=freq(.68)-freq(.776)*zval;
       ld=f.Lgrad-freq(1.552)*(f.Lmat*vu);
       vec g2=2*(r.Htr*vu);
       loop(i)grad[i]=meet(grad[i],mixin(g2[i],(b(2*f.dH)*root(normz)*f.zzf[i]).hi()));
       loop4(i){
          b s=r.sw[i],x=dot(r.D[i],vu);
          if(!i){
             v y=u;sort(y.a,y.a+3);
             double m0=y[1];
             x=meet(x,m0+dot(r.D[0],vu-vv(v{m0,m0,m0})));
             x=meet(x,dot(vu+vv(v{1,1,1}),r.D[0])-1);
          }
          b d=1+x;
          if(d.lo()<=1.e-9)return;
          b w=r.w[i],y=w-s*x;
          rt[i]=i?b(1)+u[i-1]:meet(1+dot(r.A[0],vu),y/w);
          if(rt[i].lo()<=0)return;
          b B=r.B[i]-kappa*s*x;
          b pw=power(d,-19,21),kp=rr0*(1-pw),k=Kbox(x,kp);
          b kpp=kpp0*pw/d,lp=rr0*(1-sigma*pw),l=d*kp;
          b a1=y*kp,al=y*l,ad=kpp-s*lp,ald=y*lp-s*l;
          b lc=y/L0-w*f.ell[i];
          lv=lv+rt[i]*f.lin[i]+r.c[i]*(B*k+lc*l);
          ld=ld+r.c[i]*(B*kp-kappa*s*k+lc*lp-s*l/L0)*r.D[i];
          b ff=B*k-s*x*l*f.ell[i],fd=B*kp-kappa*s*k-s*(l+x*lp)*f.ell[i];
          mat Y=r.Pi*reciprocal(at);
          vec YU=dirprod(Y,r.U[i]);
          b yc=dot(vu,YU);
          psi=psi+r.c[i]*(ff-a1*yc);
          grad=grad+r.c[i]*((fd-ad*yc)*r.D[i]-a1*YU);
          b M=r.c[i]/at;
          Tdiff=Tdiff+M*(al*r.Diam[i]-a1*c.Dc[i]);
          mat W=ald*r.Diam[i]-ad*c.Dc[i];
          loop(j)J[j]=J[j]+M*(r.D[i][j]*W-a1*r.U[i][j]);
       }
       base=1+ip(u,f.os)+psi;
       lv=meet(lv,base-inn(r.Pi,r.S+Tdiff));
       vec d0=deriv(-1.*r.Pi)+f.os;
       loop(i)ld[i]=meet(ld[i],d0[i]);
       c.secant(h,J,G,false);
       ok=true;
    }
    vec deriv(mat C) const{return grad+dirprod(C,J);}
    b value(mat C)const{return psi+inn(C,Tdiff);}
    double minaff(int db=0)const{
       mat T=r.S+Tdiff,C=.5*id()-r.Pi;
       mat Q=c.Q2(C,false);
       vec g=f.os+deriv(C);
       b mcen=lv+trmin(T);
       // Also use the Gram shift at the midpoint to avoid double use of T radius
       mat Tc=mm(sym(T.mid()));
       b mc2=base+inn(C,T)-.5*trace(Tc)+trmin(Tc)-freq(.866026)*bound(T-Tc);
       b m=max(mcen.lo(),mc2.lo());
       auto diff=gram(G);
       b lo=b(lowerq(m,g,Q,h))-freq(.866026)*root(b(var2(diff,h)));
       if(db)printf("m[%g, %g] lo %g ",m.x,m.e,lo.lo());
       return lo.lo();
    }
    double getscale(const eigen& eig)const{
       auto t=eig.d;
       double l=base.x-inn(r.Pi.mid(),r.S.mid()+Tdiff.mid());
       double s=base.x;
       if(s<.01)s=.2;
       for(int iter=0;iter<5;iter++){
          auto b0=t/s,y=pp(b0);
          double res=l+dot(t,y)-s;
          if(abs(res)<1.e-12)return s;
          v der{};
          loop(k)der[k]=bit(b0[k])/(.2/bit(y[k])+.8/bit(1-y[k]));
          double n=s+res/max(.2,1-sum(der));
          s=clamp(n,.06,2000.);
       }
       return s;
    }
};
}

```

**near38.hh**

```cpp
#pragma once
#include "bounds38.hh"
namespace enclosure{
struct Curvature{
    const Fit& f;
    Deriv dp[4];
    mat Dc[4];
    Curvature(const Fit& a):f(a){}
    bool boxes(v u,v h){
        const Region& r=f.r;
        loop4(i){
             auto d=r.D[i];double dh=var0(d,h);
             b x=ip(u,d)+zz(dh);
             if(!i){
                x=meet(x,b::two((b(vmin(u))-vmax(h)).lo(),(b(vmax(u))+vmax(h)).hi()));
                x=meet(x,ip(u+v{1,1,1},d)-1+zz(dh+1e-10));
             }
             dp[i]=Deriv(x,r.w[i],r.sw[i],r.B[i],f.ell[i]);
             if(!dp[i].ok)return false;
             Dc[i]=combo(u,r.U[i]);
        }
        return true;
    }
    mat Q2(mat C,bool zero)const{
        const Region& r=f.r;
        mat Q=f.H-sym(r.Z*r.S*C*transpose(r.Z));
        mat Y=(C+r.Pi)*reciprocal(at);
        loop4(i){
            const auto& a=dp[i];vec d=r.D[i];
            b coeff=a.ff+a.ag*inn(C,r.Diam[i])/at;
            if(!zero)coeff=coeff-a.al*inn(Y,Dc[i]);
            vec y=dirprod(Y,r.U[i]);
            Q=Q+r.c[i]*(.5*coeff*sq(d)-a.af*sym(outer(d,y)));
        }
        return Q;
    }
    void secant(v h,const mat* J,mat* G,bool zero)const{
        const Region& r=f.r;
        vec e;
        loop(i)e[i]=zz(h[i]);
        vec z=transpose(r.Z)*e;
        loop(k){
            auto y=r.Z[k];
            G[k]=J[k]-.5*sym(r.S*(outer(y,z)+outer(z,y)));
        }
        loop4(i){
            const auto& a=dp[i];vec d=r.D[i];
            b dh=dot(d,e);mat De=combo(h,r.U[i]);
            loop(k)loop(j){
               b q;
               loop(l)q=q+h[l]*b(r.U[i][l][k][j].mag());
               De[k][j]=zz(q.hi());
            }
            mat R=a.ag*r.Diam[i];
            if(!zero)R=R-a.al*Dc[i];
            b scale=.5*r.c[i]/at;
            R=dh*R-a.af*De;
            loop(k)G[k]=G[k]+scale*(d[k]*R-a.af*dh*r.U[i][k]);
        }
    }
};
struct Near {
 const Fit& f;
 mat J[3];
 v slope{};
 mat KB[3],HB[3],CC;
 b rcost;
 bool good=false;
 double maxr=0;
 int failed=0;
 Near(const Fit& base):f(base){
      const auto& r=f.r;
      if(!f.good||f.mzero.x<=0)return;
      loop(k)J[k]=f.ST[k];
      loop4(i){
          b x=r.c[i]*r.w[i]*kpp0/at;
          loop(k)J[k]=J[k]+(x*r.D[i][k])*r.Diam[i];
      }
      vec g=f.os+dirprod(f.C0,J);
      slope=g.mid()/max(.25,1+inn(f.C0.mid(),r.S.mid()));
      mat P=mm(r.Pt.mid());
      mat R=invs(P),L=invs(id()-P);
      mat S0=freq(.2)*R-freq(.8)*L;
      mat d=P-freq(.2)*id();
      CC=d*P*(id()-P)*invs(d*d+freq(.16)*id());
      b er=(b(f.radS)+bound(S0-mm(r.St.mid())));
      if(!(er.hi()<.5))return;
      rcost=1/ipow(1-b(2.5/16)*er,16);
      eigen E(P.mid());
      loop(k){
         m H=tran(E.V)*(J[k].mid()-slope[k]*r.S.mid())*E.V;
         loop(i)loop(j)H[i][j]/=.2/(E.d[i]*E.d[j])+.8/((1-E.d[i])*(1-E.d[j]));
         KB[k]=mm(sym(E.V*H*tran(E.V)));
         HB[k]=freq(.2)*R*KB[k]*R+freq(.8)*L*KB[k]*L;
      }
      good=true;
 }
 bool check(v h,int db=0){
      failed=0;
      if(!good)return false;
      const auto& r=f.r;
      double hs=var0(vv(slope),h);
      if(hs>=.55)return false;
      double sx=(1+b(hs)).hi(),sl=(1-b(hs)).lo();
      Curvature c(f);
      if(!c.boxes(v{},h))return false;
      mat G[3];c.secant(h,J,G,true);
      // affine minimum m
      mat C=.5*id()-r.Pi;
      mat Qm=c.Q2(C,true);
      vec gm=f.os+dirprod(C,J);
      auto A0=gram(G);
      double mlo=(b(lowerq(f.mzero,gm,Qm,h))-freq(.866026)*root(b(var2(A0,h)))).lo();
      if(db)printf("m0=%g m=%g hs=%g ",f.mzero.x,mlo,hs);
      failed=1;
      if(mlo<=0)return false;
      vec ds=vv(slope);
      loop(k)G[k]=G[k]-ds[k]*r.S;
      mat A=gram(G);
      vec gw=f.os+dirprod(CC,J)-(1+inn(CC,r.S))*ds;
      loop(k)gw[k]=mixin(gw[k],(b(f.CostP)*bound(G[k])).hi());
      mat Qw=c.Q2(CC,true);
      mat wloss=freq(.3125)/b(sl)*A;
      double wup=upperq(0,gw,Qw,h);
      if(db)printf("w=%g gw=%g error=%g ",wup,norm(gw.mid()),norm(gw.rad()));
      failed=2;if(wup>=mlo)return false;
      b cost=reciprocal(2*b(mlo)-max(0.,wup));
      mat Q=c.Q2(mat{},true);
      // Exact log entropy at (1,1) with F23 rational lower
      loop4(i){
           b x=1+b(var0(r.A[i],h));
           b coef=(7*b(sx)+8*x)/(3*(square(b(sx))+6*b(sx)*x+3*square(x)));
           Q=Q+delta*coef*sq(r.A[i]-ds);
      }
      b coef=(7*b(sx)+8)/(3*(square(b(sx))+6*b(sx)+3));
      Q=Q+freq(.68)*coef*sq(ds);
      // W is enclosed by an interval linear functional of u
      auto U=Qw-wloss;
      loop(i){
         b d;
         loop(j)d=d+h[j]*b(max(U[i][j].mag(),Qw[i][j].mag()));
         gw[i]=mixin(gw[i],d.hi());
      }
      Q=Q-cost*sq(gw);
      failed=3;
      if(db){
          printf("Qlow est=%g Qmid est=%g\n",vmin(eigen(Q.mid()-diag(Q.rad()*v{1,1,1})).d),vmin(eigen(Q.mid()).d));
          if(db>1)loop(i){loop(j)printf("%9.5g(%8.4g) ",Q[i][j].x,Q[i][j].e);puts("");}
      }
      if(robust(Q-freq(.145)/b(sl)*A))return true;
      b z=freq(2.5)*root(b(var2(A,h)))/sl;
      if(z.hi()>=2.95)return false;
      mat diff[3];loop(k)diff[k]=G[k]-HB[k];
      mat X=freq(.29)*gram(diff);
      loop(i)loop(j)if(i>=j){
         b d=inn(KB[i],G[j])+inn(KB[j],G[i])-inn(KB[i],HB[j]);
         X[i][j]=X[j][i]=X[i][j]+d;
      }
      X=(.5*rcost/(b(sl)*(1-z/3)))*X;
      if(db)printf("extra eta %.4g Qlow est %g\n",z.hi(),vmin(eigen((Q-X).mid()-diag((Q-X).rad()*v{1,1,1})).d));
      return robust(Q-X);
 }
};
}

```

**bounds38.hh**

```cpp
#pragma once
#include "tail37.hh"
namespace enclosure{
inline b trace(const mat& a){return a[0][0]+a[1][1]+a[2][2];}
inline b invdet(const mat& a){return reciprocal(det3(a));}
inline mat invs(const mat& a){
    b q=invdet(a);mat r{};
    loop(i)loop(j)if(i<=j){
        int p=(i+1)%3,k=(i+2)%3,h=(j+1)%3,l=(j+2)%3;
        r[i][j]=r[j][i]=q*(a[h][p]*a[l][k]-a[h][k]*a[l][p]);
    }
    return r;
}
inline double bigger(double x){return x+widen(x);}
// Floor for the square root of the absolute errors of subnormal squares.
inline double len(v a){return max(0x1p-460,bigger(sqrt(dot(a,a))));}
inline double len(m a){return max(0x1p-460,bigger(sqrt(inn(a,a))));}
inline v mag(vec a){v d;loop(i)d[i]=a[i].mag();return d;}
inline m mag(mat a){m d;loop(i)d[i]=mag(a[i]);return d;}
inline double bound(mat a){return len(mag(a));}
inline b zz(double d){return b(0,d);}
inline mat combo(v u,const mat* a){return u[0]*a[0]+u[1]*a[1]+u[2]*a[2];}
inline vec dirprod(mat a,const mat* g){return vec{inn(a,g[0]),inn(a,g[1]),inn(a,g[2])};}
inline mat gram(const mat* a){
    mat q;
    loop(i)loop(j)if(i>=j)q[i][j]=q[j][i]=inn(a[i],a[j]);
    return q;
}
inline double var0(vec g,v h){return bigger(dot(mag(g),h));}
inline double var2(mat Q,v h){return bigger(quad(mag(Q),h));}
inline double minbox(b q,vec g,const mat& Q,v h){
    loop(i){
       b d=b(Q[i][i].lo())*h[i];loop(j)if(j!=i)d=d-b(Q[i][j].mag())*h[j];
       double k=d.lo(),f=g[i].mag();
       q=q+(2*k>f? -(b(f)*f)/b(4*k):b(k)-f)*h[i];
    }
    return q.lo();
}
inline double lowerq(b q,vec g,const mat& Q,v h){return minbox(q,g,Q,h);}
inline double upperq(b q,vec g,const mat& Q,v h){return -minbox(-q,g,-1.*Q,h);}
// Lower bound trace of negative part at a point or on interval data.
inline double trmin(const mat& S){
    eigen a(S.mid());
    double e=normop(S.rad())+1.e-8;
    v t;loop(k)t[k]=sqrt(max(0.,e-a.d[k]));
    mat L=mm(a.V*diag(t)),U=L*transpose(L);
    if(robust(S+U))return -trace(U).hi();
    return -(freq(1.733)*bound(S)).hi();
}
const b kappa=freq(2.4),sigma=freq(2./21),kpp0=rr0*(1-sigma);
inline b dk1(b d){return rr0*(1-power(d,-19,21));}
inline b dk2(b d){return kpp0*power(d,-40,21);}
inline b pickbound(double x,double y){return b::two(min(x,y),max(x,y));}
struct Deriv{
    b af,al,ag,ff;
    bool ok=false;
    // a(b)=barw K', l(b)=barw d K', f=B K−s b d K' ell, d=1+b
    Deriv(){}
    Deriv(b x,b w,b s,b B,b ell){
         b d=1+x;
         if(!(d.lo()>0))return;
         b t=power(d,-19,21),kp=rr0*(1-t),kpp=kpp0*t/d,kppp=(sigma-2)*kpp/d;
         b lp=rr0*(1-sigma*t);
         af=kpp-s*lp;                         // a'
         al=kppp-s*sigma*kpp;                 // a''
         ag=sigma*(w-s*x)*kpp-2*s*lp;         // l''
         ff=(B-s*x*(kappa+sigma*ell))*kpp-2*s*(kappa*kp+ell*lp);
         ok=true;
    }
};
// Correlated slopes in each panel coordinate for a scalar Bernstein table
struct Centered {
   b c[4];
   Centered(const Tab& t) {
      auto a=t.D;
      const int jump[3]={a[1]*a[2],a[2],1};
      const double scale=1./Tab::unit;
      v d;
      loop(k){
         double val=0;
         for(int s=0;s<8;s++){
             int j=0;loop(l)if((s>>l)&1)j+=jump[l]*(a[l]-1);
             val+=((s>>k)&1?1.:-1.)*t.t[j];
         }
         d[k]=val*(scale/8.);
         c[1+k]=b(d[k]);
      }
      double z[3][19];
      loop(k)for(int j=0;j<a[k];j++)z[k][j]=a[k]==1?0.:d[k]*(2.*j/(a[k]-1)-1);
      double lo=1e9,hi=-1e9;int index=0;
      for(int i=0;i<a[0];i++)for(int j=0;j<a[1];j++)for(int k=0;k<a[2];k++){
          double e=t.t[index++]*scale-z[0][i]-z[1][j]-z[2][k];
          lo=min(lo,e);hi=max(hi,e);
      }
      c[0]=b::two(lo-t.e*scale-1e-10,hi+t.e*scale+1e-10);
   }
};
inline b raw_error(const Region& r,int i){
    b dw=freq(.00202)*b(min(r.w[i].hi(),r.sw[i].hi()));
    b ha=freq(.2)*r.sw[i]+r.raw[i]-delta;
    return freq(.2)*dw+freq(.00201)*ha.mag();
}
struct Fit {
   const Region& r;
   b ell[4],mzero,lin[4];
   mat Lmat;
   vec Lgrad;
   mat ST[3],H,C0;vec os,zzf;
   double dH=.0193;mat HC[4];bool centers=false;
   void center_fields(const Leaf& q){
      if(!good||q.id<0)return;
      int k=40;
      loop(i)for(int j=i;j<3;j++){
          Centered t(q.fields[k++]);loop4(n)HC[n][i][j]=HC[n][j][i]=t.c[n];
      }
      centers=true;
   }
   b core(vec u) const {
      b z=quad(r.Htr,u);
      if(!centers)return z;
      b a=quad(HC[0],u);
      loop(i)a=mixin(a,quad(HC[i+1],u).mag());
      return meet(z,a);
   }
   bool good=false;
   double radS,radPi,CostP;
   Fit(const Region& input):r(input){
       if(!r.valid)return;
       const auto I=id();
       radS=(b(len(r.St.rad()))+r.aS0).hi();radPi=(b(len(r.Pt.rad()))+r.aP0).hi();
       if(radS>.6||radPi>.2)return;
       mat pi0=mm(r.Pt.mid());
       if(!pd(pi0)||!pd(I-pi0))return;
       mat d0=pi0-freq(.2)*I;
       mat P=d0*d0+freq(.16)*I;
       if(!pd(P))return;
       mat c0=d0*pi0*(I-pi0)*invs(P);
       // |(j' o slope - id)'| <= 1.8 on [0,1].
       CostP=(freq(1.8)*radPi).hi();
       C0=widenmat(c0,CostP);
       loop4(i){
          ell[i]=meet(inn(r.Pi+freq(.2)*I,r.Diam[i])/at,b::two(1.33,2.92));
          mat st=sym(r.S*sq(r.V[i]));
          loop(k)ST[k]=ST[k]+r.A[i][k]*st;
          os=os+delta*r.A[i];
       }
       mat J0=r.Pt*r.St;
       loop4(i){
          lin[i]=delta-mixin(quad(J0,r.V[i]),(freq(.0024)*r.sw[i]).hi());
          b wi=r.w[i];
          b dw=i?freq(.0052)*root(wi*r.P)/(1+r.rw0):freq(.0042)*r.P;
          b er=raw_error(r,i);
          lin[i]=meet(lin[i],mixin(r.raw[i],er.hi()));
          b dd=i?(dw+freq(.00202)*wi)/r.sw[i]:b(.00102);
          ell[i]=meet(ell[i],mixin(r.le[i],((freq(.002)+.5*dd)/at).hi()));
          Lgrad=Lgrad+lin[i]*r.A[i];
       }
       Lmat=sym(r.Z*r.S*transpose(r.Z));
       mat j=widenmat(J0,.0033);
       H=-1.*sym(r.Z*(j+freq(.776)*r.S)*transpose(r.Z));

       b ue=freq(.00146)+freq(.00101)/r.rw0;
       b ha=b(.00241)+freq(.776)*freq(.00681);
       b hnorm=bound(j+freq(.776)*r.S);
       dH=min(dH,(freq(1.0071)*(ha*square(1+ue)+hnorm*ue*(2+ue))).hi());
       loop(i){
          b wi=r.w[i+1];
          zzf[i]=root(wi*(1+wi/r.w[0]));
          b dw=freq(.0052)*root(wi*r.P)/(1+r.rw0)+freq(.0042)*r.P*wi/r.w[0];
          b width=freq(.0068)*(r.sw[i+1]+r.P*wi/r.w[0])+freq(1.2)*dw;
          ST[i]=meet(ST[i],widenmat(r.RT[i],width.hi()));
       }
       loop(i)loop(k) H[i][k]=meet(H[i][k],mixin(r.Htr[i][k],(b(dH)*zzf[i]*zzf[k]).hi()));
       // m at equality, Lipschitz for sum of the three spectral terms
       mat Sc=mm(r.St.mid());

       if(!pd(pi0)||!pd(I-pi0))return;
       mat Sc2=freq(.2)*invs(pi0)-freq(.8)*invs(I-pi0);
       b loss2=freq(1.386)*(b(radS)+bound(Sc-Sc2));
       b m1=1-trace(pi0*Sc2)+trmin(Sc2)-loss2;
       b m2=1-trace(j)+trmin(Sc)-freq(1.733)*radS;
       mzero=max(m1.lo(),m2.lo());
       good=true;
   }
};
}

```

**tail37.hh**

```cpp
#pragma once
#include "geo37.hh"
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
  int phase=0; double cost=1.8;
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
     double cost_=this->cost;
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
     double w=cost_;
     for(int j=0;j<4;j++){
        double y=1;
        loop4(i)y*=clamp(a[i]>0?min(u[i],max(l[i],de*w/a[i])):u[i],1.e-7,1.e7);
        w=cost_*pow(y,de);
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
     b R=ipow(b(cost_),25)*ipow(delta,8);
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

**geo37.hh**

```cpp
#pragma once
#include "range37.hh"
namespace enclosure{
struct Region{
  int id;
  b axis0,tau,raw[4],le[4],qlin,resid[3];mat frame;
  b P,rp,w[4],rw0,sw[4],c[4],xi[4],B[4];
  vec g,z,n,wn,A[4],D[4],V[4],W,NN;
  mat Htr,RT[3],S,Pi,St,Pt,Diam[4],Z,U[4][3];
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
       Htr[i][j]=Htr[j][i]=field(40+k);
       loop(l)RT[l][i][j]=RT[l][j][i]=m*field(46+l*6+k);
       frame[i][j]=frame[j][i]=m*field(64+k);
       k++;
    }
    axis0=field(70);tau=field(71);
    loop4(k){raw[k]=field(72+k);le[k]=field(76+k);}
    raw[0]=freq(.08)+(raw[0]-freq(.08))*om;
    qlin=field(80);loop(k)resid[k]=field(81+k);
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
      Htr=widenmat(mat{},1.e-13);
      loop(l)RT[l]=widenmat(sym(St*sq(unitv(l))),.0005);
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

**range37.hh**

```cpp
#pragma once
#include "leaf37.hh"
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

**leaf37.hh**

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
    array<Tab,84> fields;
    void read(const char* root,int n){
        char file[1024];snprintf(file,sizeof(file),"%s/leaf37_%02d.bin",root,n);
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
        for(int i=0;i<84;i++)fields[i].split(dim,L.fields[i],R.fields[i]);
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

**fields3.py**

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
    HM=sym(lambda i,j:P*d[i]*d[j]*(Q[i][j]-F(12,5)*Zr[i][j]-F(2,25)*G[i][j]))
    RM=[]
    for k in I:
        b0=(P*Z[k]*W[k])/w
        m2=sym(lambda i,j:J[i][k]*J[j][k]-b0*P*xy[i]*xy[j])
        Q0=sym(lambda i,j:(dot(S[i],m2[j])+dot(S[j],m2[i]))*F(1,2))
        RM.extend([Q0[i][j] for i,j in pairs])
    # diagonal splitting and exact trial prices
    g0=[z*t for z,t in zip(g,n)]
    sp=sym(lambda i,j:e[i]*Zr[i][j]*e[j]*F(25,6))
    rad=dot(g0,mv(sp,g0))
    tau=(sum(diag3(S))-w*rad)*F(1,2)
    shift=tau-rad
    frame=sym(lambda i,j:sp[i][j]+shift*g0[i]*g0[j])
    r1=dot(n,mv(R,n))/(w0*w)
    l1=dot(n,mv(L,n))/(w0*w)
    raw=[P*(F(1,5)-F(2,15)*r1)]
    lp=[l1]
    for i in I:
        si=1-P*Z[i]*W[i]
        raw.append(F(1,5)*si-F(2,15)*R[i][i]/W[i])
        lp.append(L[i][i]/(W[i]*si))
    lin=[F(2,25)-v for v in raw]
    qlin=(sum(raw[1:])-3*w*(F(1,5)-F(2,15)*r1))*F(1,2)
    small=[lin[i+1]-qlin*g0[i]*g0[i] for i in I]
    out=F0+F1+F2+[HM[i][j] for i,j in pairs]+RM
    out.extend([frame[i][j] for i,j in pairs]+[shift,tau]+lin+lp+[qlin]+small)
    assert len(out)==84
    for i,f in enumerate(out):
        j=i-28 if i<64 else (i-64 if i<70 else -1)
        assert f.m==(0 if j<0 or (12<=j<18) else (1<<pairs[j%6][0])^(1<<pairs[j%6][1]))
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
    coeff=fields(choose(i)); path=rt/'cache'/('leaf37_%02d.bin'%i)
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
    for i in list(map(int,sys.argv[1:])) or [10,9,8,7,11,12,13,14,15]:save(i)
```

**run42.py**

```python
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess,sys
def task(z):
    p,k=z
    path=Path("r42")/("p%02d_%02d.log"%(p,k))
    with path.open('xb') as f:
        out=subprocess.run(["./region42",str(p),str(k),"200000000","1","2"],stdout=f,stderr=subprocess.STDOUT)
    end=path.read_text().splitlines()[-3:]
    print(p,k,out.returncode,*end[:1],flush=True)
    return out.returncode==0
if __name__=="__main__":
    Path("r42").mkdir(exist_ok=True)
    work=[]
    for z in sys.argv[1:]:
        p,_,a=z.partition(':')
        for k in (list(map(int,a.split(','))) if a else range(16 if 9<=int(p)<=11 else 1)):
            work.append((int(p),k))
    assert work and len(work)==len(set(work))
    with ThreadPoolExecutor(max_workers=2) as pool:
        ok=list(pool.map(task,work))
    assert all(ok)

```

**validate42.py**

```python
from pathlib import Path
import re,sys
folder=Path('r42')
line=re.compile(r'panel (\d+) state (-?\d+) refs (\d+) out (\d+) count (\d+) tests (\d+) passed (\d+) maxList (\d+) max depths (\d+),(\d+) time ([\d.]+)\Z')
def display(provisional=False):
    totals=[]
    for panel in range(7,16):
        blocks=16 if 9<=panel<=11 else 1
        data=[]
        waiting=[]
        for block in range(blocks):
            path=folder/('p%02d_%02d.log'%(panel,block))
            rows=path.read_text().splitlines() if path.exists() else []
            if not rows or rows[-1].startswith('progress '):
                waiting.append(block); continue
            assert rows[0]=='block %d %d'%(panel,block)
            match=line.fullmatch(rows[-3])
            assert match and len(rows)>=4, (path,rows[-3:])
            raw=list(map(int,match.groups()[:-1]))
            assert raw[:2]==[panel,1],(path,rows[-3:])
            assert rows[-2].startswith('causes ')
            assert all(x.startswith("progress ") for x in rows[1:-3])
            data.append(raw[2:]+[float(match[11])])
        if not provisional:assert not waiting,(panel,waiting)
        if data:
            acc=[max(r) if i in (5,6,7) else sum(r) for i,r in enumerate(zip(*data))]
            print(panel,len(data),*acc[:-1],round(acc[-1],1),('open '+','.join(map(str,waiting))) if waiting else '')
            totals.append(acc)
        else:print(panel,0)
    print("totals",*[max(r) if i in (5,6,7) else round(sum(r),2) for i,r in enumerate(zip(*totals))])
if __name__=="__main__":display(len(sys.argv)>1)
```

# Note F25. A certified neighborhood of equal weights in the four-cube comparison

## 1. Statement

Keep the original four-cube $`[-1,1]^4`$, generalized affine area and zero volume coefficient. Take the stationary reference $`M`$ of Note [F22](F22-FixedRoot.md) F2. Use the algebraic comparison of Note [F14](F14-PressureError.md) (4)–(5) at its strictly ordered points, with the largest reference label numbered zero and the transverse labels in increasing order as in Note [F24](F24-ExtremeRatios.md). Use strictly positive target weights of sum one, $`r_i=\bar w_i/w_i`$. Put $`u=(r_i-1)_{1\le i\le3}`$.

**F1.** There is an absolute $`\gamma>0`$ for this reference such that
$$
  \boxed{\quad \|u\|_\infty\le1/64,\qquad 0\le Y\le I
       \quad\Longrightarrow\quad
      \mathcal G\ge\gamma\big(|u|^2+\|Y-\Pi\|_F^2\big).\quad}               \tag{1}
$$
The ratio bounds of [F14](F14-PressureError.md) (2) are unnecessary on this part of the domain. The constants are uniform up to the sides and vertices by the finite estimates below. We do not give a numerical value for $`\gamma`$.

**F2.** Consequently, if a global maximizing body $`N`$ in this cube differs from $`M`$, on a set of positive measure in paired dual coordinates one must have simultaneously
$$
       \|u\|_\infty>1/64,\qquad \max_{0\le i\le3} r_i<1024,\qquad
                   d_0=(1-\bar w_0)/(1-w_0)>2^{-17},\qquad \mathcal G<0
                                                                            \tag{2a}
$$
where the two-sided ratio bounds of [F14](F14-PressureError.md) (2) hold. In particular to force equality of every maximizing pair it suffices to show **nonnegativity** on this remaining region for all independent matrices and weights with both ratio bounds. We do not prove this remaining sign.

## 2. A scalar and matrix reduction

Use [F23](F23-CompactTest.md) §§2,4, dividing the homogeneous quantities by its common positive factor $`t`$, and the notation $`v_i,D_i,F_i,S,K,c_i`$ of F24. Write $`s_i=1-w_i,\ \delta=.08,\ k=2.4,\ \sigma=2/21,\ \rho=152/875`$. To avoid confusion, reserve $`s`$ in this paper for a free positive scale, distinct from the physical coordinate of F24. Use
$$
 \begin{split}
 z&=\sum_i\sqrt{w_i}r_i v_i,\qquad
 N=\sum_i r_i v_iv_i^t-zz^t=B_*B_*^t,\\
 E&=\sum_i c_i K'(d_i)F_i/.24,\qquad
 T=\operatorname{sym}((S+E)N),\qquad D=B_*^t(S+E)B_*,\\
 \Psi&=-z^t S(\Pi+.776I)z+
 \sum_i c_i\{K(d_i)[b_i^*+k(\bar w_i-1/4)]+
            K'(d_i)\operatorname{tr}(l(\Pi)F_i(N-d_i I))\},\\
 L&=1+\delta\sum_i(r_i-1)+\Psi-\Pi:T,\qquad
 m=L+\operatorname{tr} T_- .
 \end{split}                                                             \tag{2}
$$
Here $`N`$ denotes a matrix within the calculation, $`T_-`$ is the nonpositive part and $`l(\Pi)=(\Pi+.2I)/.24`$. From [F23](F23-CompactTest.md) (10)
$$
     \mathcal G=L+D:Y-(\textstyle\prod_i r_i)^\delta
                                   \mathfrak f(Y)/\mathfrak f(\Pi).
$$
Replacing $`D`$ by $`T`$ suffices for lower bounds on the **minimum** of the log ratio of affine to determinant terms. This is the diagonal transfer in [F23](F23-CompactTest.md) §4. In particular $`L+D:Y\ge m`$.

Use $`p,G,j`$ of [F23](F23-CompactTest.md) §4, with $`G'=p,\ j(x)=xp(x),\ \Pi=p(S)`$. Set
$$
 \begin{split}
   V&=T-sS,\qquad W=L+s\operatorname{tr}j(T/s)-s,\qquad
           C_0=j'(S)-\Pi,\\
   d_s(x)&=\frac{(x-s)^2(7s+8x)}{3(s^2+6sx+3x^2)} .
 \end{split}
$$
For $`m>0,\ W<m`$, the scaled log ratio, with multiplier $`s`$, has lower bound
$$
 \Psi+.68 d_s(1)+\delta\sum_i d_s(r_i)
       -\frac{.145}{s}\|V\|_F^2-\frac{W^2}{2m-\max(0,W)} .                \tag{3}
$$
Indeed in [F23](F23-CompactTest.md) §4 use the scalar Taylor lower bound on $`G(y)`$ at $`x`$ with quadratic term $`-.145(y-x)^2`$ by $`-.29\le p'\le0`$ in [F24](F24-ExtremeRatios.md) §3. Apply it with the eigenvalues of $`T/s,S`$, summing with squared overlaps. This gives
$`s\operatorname{tr}G(T/s)\ge s\operatorname{tr}G(S)+\Pi:V-.145\|V\|_F^2/s`$.
Use [F23](F23-CompactTest.md) (11) and the entropy inequality following it. This variant needs no lower eigenvalue hypothesis for $`T/s`$. Similarly $`-.625\le j''\le0`$ yields
$$
 -\frac{.3125}{s}\|V\|_F^2
 \le W-\left(1+\delta\sum_i(r_i-1)+\Psi-s+C_0:V\right)\le0.              \tag{4}
$$

## 3. Exact decomposition

Write $`P=1-w_0,\ g_i=\sqrt{w_i/P}`$ on the transverse triple, and use column vectors $`A_i,H_i`$ given by
$$
 A_0=-(P/w_0)(g_i^2)_i,\quad A_i=e^{(i)}\ (i>0),\qquad
 H_i=-(w_i/s_i)A_i,\qquad
 r_i=1+A_i^t u,\quad x_i=d_i-1=H_i^t u .
$$
Thus $`H_0=(g_i^2)_i`$, and $`|r_0-1|\le3\|u\|_\infty`$. All $`d_i`$ are positive in (1). Define the matrices $`Z,U_i`$ by
$$
 z=Z^t u,\qquad
 U_i(u)=\frac{\sqrt{w_i}}{s_i}\operatorname{sym}
                     \{v_i z^t(I-D_i)\}=\sum_j u_j U_{ij}.
$$
In F24's geometry code row $`j`$ of $`Z`$ is $`\sqrt{w_j}(e^{(j)})^t J^{-1/2}`$ since $`v_0=-\sqrt P g`$. For $`i=0`$ the formula for $`U_{0j}`$ becomes
$$
        U_{0j}=-\sqrt{w_0}g_j
           \operatorname{sym}(g(e^{(j)}-g_j g)^t).
$$
In particular these matrices stay bounded. We have $`Nv_i=r_i(v_i-\sqrt{w_i}z)`$ and $`v_i^tz=\sqrt{w_i}(r_i-1)`$ by the frame identities in [F24](F24-ExtremeRatios.md) §2. Hence
$$
       \operatorname{sym}(F_i N)=\bar w_i(d_iD_i-U_i(u)),\qquad
                         \operatorname{tr}U_i=0.                          \tag{5}
$$

Put $`\ell_i=l(\Pi):D_i,\ B_i=b_i^*+k(w_i-1/4)`$. With the label fixed, write $`d=1+x,\ t=dK'(d)`$ and
$$
   a_i(x)=(w_i-s_i x)K'(d),\qquad b_i(x)=(w_i-s_i x)t,\qquad
   f_i(x)=(B_i-ks_i x)K(d)-s_i x t\ell_i .
$$
Evaluate at $`x=x_i`$. From (2),(5), for any fixed symmetric $`C`$,
$$
 \begin{split}
 T-S={}&\sum_j u_j R_j-\operatorname{sym}(Szz^t)
             +\sum_i(c_i/.24)(b_i D_i-a_i U_i(u)),\\
 R_j={}&\sum_i A_{ij}\operatorname{sym}(S v_i v_i^t),\\
 Q_C:={}&\Psi+C:(T-S)\\
     ={}&\sum_j u_j C:R_j-z^t S(\Pi+.776I+C)z\\
        &+\sum_i c_i\{f_i+b_i C:D_i/.24-a_i(\Pi+C):U_i(u)/.24\}.           \tag{6}
 \end{split}
$$
The term $`-s_i x t\ell_i`$ in $`f_i`$ uses $`\bar w_i-w_i=-s_i x`$. The $`I`$ part in $`l(\Pi):U_i`$ vanishes. The small parameter factors are thus retained even when a label approaches zero.

At $`u=0`$, $`T=S,\ \Psi=0,\ \nabla\Psi=0`$, and the derivatives of $`T`$ are
$$
 T_j=R_j+\sum_i c_i w_i K''(1)H_{ij}D_i/.24 .
$$
For the Taylor enclosures with argument $`x`$ on the segment from zero to $`x_i`$, use $`t'=\rho(1-\sigma d^{\sigma-1}),\ t''=\sigma K''`$, so
$$
 \begin{split}
 a_i'&=K''-s_i t',\qquad a_i''=K'''-s_i\sigma K'',\\
 b_i''&=\sigma(w_i-s_i x)K''-2s_i t',\\
 f_i''&=(B_i-s_i x(k+\sigma\ell_i))K''-2s_i(k K'+\ell_i t').
 \end{split}                                                             \tag{7}
$$
In particular an interval matrix $`P_C`$ for the quadratic Taylor coefficient of $`Q_C`$ is
$$
 -\operatorname{sym}\{Z S(\Pi+.776I+C)Z^t\}
  +\sum_i c_i\left\{
   (f_i''+b_i'' C:D_i/.24)H_iH_i^t/2
                -a_i'\operatorname{sym}(H_i y_i^t)\right\},
       \quad y_{ij}=(\Pi+C):U_{ij}/.24 .                                  \tag{8}
$$
Indeed $`a_i(0)=0`$, so the linear factor $`U_i(u)`$ needs only a first difference of $`a_i`$. Thus $`Q_C`$ is enclosed by $`\sum_j u_j C:T_j+u^t P_C u`$.

For the matrix change itself use
$`T-S=\sum_j u_j G_j`$ with interval enclosures
$$
 G_j=T_j-\tfrac12\operatorname{sym}\{S(Z_j z^t+z Z_j^t)\}
   +\sum_i \frac{c_i}{.48}
       \big[H_{ij}(x_i b_i''D_i-a_i'U_i(u))-x_i a_i'U_{ij}\big],            \tag{9}
$$
where $`Z_j`$ is row $`j`$ as a column. This follows by the same Taylor expansions. The two terms with $`a_i'`$ split the product equally. In (8),(9) all interval occurrences can be taken independently.

## 4. Checking the quadratic form on a whole box

Here are the precise tests performed by the code. Bars around vectors and matrices below can denote entrywise absolute values when comparing entries. Use $`h=(1,1,1)^t/64`$, so $`|u_i|\le h_i`$. Write $`o=\delta\sum A_i`$. Choose any scale $`s=1+\lambda^t u`$ with $`s_l=1-|\lambda|^th>0,\ s_h=1+|\lambda|^th`$. The proposal in the code aims to make the linear term in (4) close to zero. This is optional.

First bound $`m_0=1-\operatorname{tr}j(S)+\operatorname{tr}S_-`$ from below. Let $`C_m=I/2-\Pi`$. The trace of the negative part of $`T`$ minus half its trace is the minimum of $`B:T`$ over symmetric $`-I/2\le B\le I/2`$. Hence for $`m`$ we have the lower estimate
$$
 m_0+\sum_j u_j(o_j+C_m:T_j)+u^t P_{C_m}u
        -(\sqrt3/2)\sqrt{|h|^t |\operatorname{Gram}(G)|\,|h|},             \tag{10}
$$
using entrywise upper bounds for the absolute Gram entries $`G_i:G_j`$. Write $`m_l>0`$ for the resulting checked lower bound.

Set $`V_j=G_j-\lambda_j S,\ A=\operatorname{Gram}(V_j)`$ and
$$
 g_j=o_j+C_0:T_j-(1+C_0:S)\lambda_j,\qquad
             U=P_{C_0}-(.3125/s_l) A .
$$
By (4) an upper bound $`W_h`$ is obtained from $`g^tu+u^tP_{C_0}u`$. Check $`W_h<m_l`$. The absolute difference between $`W`$ and $`g^tu`$ is at most $`\sum_i |u_i|e_i`$ for
$$
                 e_i=\sum_j h_j\max\{|U_{ij}|,|(P_{C_0})_{ij}|\}.
$$
Thus we can write $`W=\widetilde g^tu`$ with $`\widetilde g_i`$ in the $`e_i`$-enlargement of the interval for $`g_i`$. The entries can depend on $`u`$. In (3) the entropy coefficient
$`b(x,s)=(7s+8x)/(3(s^2+6sx+3x^2))`$
decreases separately in both positive arguments, by differentiation. Consequently check positive definiteness of the interval matrix
$$
 \begin{split}
 P_0&+\delta\sum_i b(1+|A_i|^th,s_h)(A_i-\lambda)(A_i-\lambda)^t
                   +.68 b(1,s_h)\lambda\lambda^t\\
    &\hspace{12mm}-(.145/s_l)A-
             \widetilde g\widetilde g^t/(2m_l-\max(0,W_h)),               \tag{11}
 \end{split}
$$
where $`P_0`$ is (8) with $`C=0`$. This verifies a strictly positive quadratic lower bound in $`u`$ for (3).

For the elementary box bounds used here, to minimize $`q+g^tu+u^tQ u`$ from below set $`d_i=Q_{ii}^{\rm low}h_i-\sum_{j\ne i}|Q_{ij}|h_j`$. Apply $`2ab\le a^2+b^2`$ to the normalized magnitudes $`|u_i|/h_i`$ in each off-diagonal term. This gives
$$
        q^{\rm low}+\sum_i h_i\min_{0\le t\le1}(d_i t^2-|g_i|t)
$$
using upper bounds for magnitudes. Negate for the maximum.

## 5. Certificate details

Use the [F24](F24-ExtremeRatios.md) §§5–6 fields, end and interval arithmetic, with the same coordinate order and transfer bounds. Every box must have valid enclosures, split, or be excluded by those same geometric tests. In the derivatives of (7), $`K'=\rho(1-d^{\sigma-1}),\ K''=\rho(1-\sigma)d^{\sigma-2}`$, and $`K'''=(\sigma-2)K''/d`$. For (8) the reference term $`S\Pi`$ uses the .0033 allowance in [F24](F24-ExtremeRatios.md) §5. For (9) bound $`U_i(u)`$ entrywise by $`\sum h_j |U_{ij}|`$. For the end and all other panels the code checks $`s_l>.45`$. All inner products in the Gram matrices use the full symmetric arrays.

Here is how the two scalar spectral functions enter the computation. Use the centers $`S_c,\Pi_c`$ of the trial interval fields before the transfer widening, including the end centers where applicable. Denote the bounds for the Frobenius distances to $`S,\Pi`$ by $`\epsilon_S,\epsilon_\Pi`$, obtained by adding the scalar transfer allowance to the Frobenius norm of the array of field radii. Use the actual spectral range from [F24](F24-ExtremeRatios.md) F1. The matrix $`\Pi_c`$ is separately checked between 0 and $`I`$.

* For $`C_0`$ take the rational function $`p(1-p)(p-.2)/((p-.2)^2+.16)`$ of $`\Pi`$, by the scalar slope equation. Its derivative is $`.32 p(1-p)/((p-.2)^2+.16)^2-1`$, bounded in absolute value by 1.8 on $`[0,1]`$. For $`p\le.32`$ use the numerator bound $`.32^2\cdot.68`$ and denominator lower bound $`.16^2`$. Otherwise use .08 and $`(.12^2+.16)^2`$. Thus evaluate at $`\Pi_c`$ and allow $`1.8\epsilon_\Pi`$ by squared overlaps as in [F24](F24-ExtremeRatios.md) §3.
* For $`m_0`$ write $`S_c'=.2\Pi_c^{-1}-.8(I-\Pi_c)^{-1}`$. The scalar $`\min(y,0)-j(y)`$ is .8-Lipschitz from $`0<j'<1,\ j'(0)=.2,\ j''\le0`$. Its spectral trace is $`1.386`$-Lipschitz in Frobenius norm by the same overlaps and Cauchy–Schwarz. Thus use $`1-\Pi_c:S_c'+\operatorname{tr}(S_c')_-`$ with error $`1.386(\epsilon_S+\|S_c-S_c'\|_F)`$. Another lower bound uses the interval trace of $`j(S)`$ directly and $`\operatorname{tr}(S_c)_-`$ with error $`1.733\epsilon_S`$. In either case to bound $`\operatorname{tr}B_-`$ below, any proposed matrix $`U`$ of the form $`L L^t`$ with $`B+U\succeq0`$ gives the bound $`-\operatorname{tr}U`$ by the minimum over $`0\le Y\le I`$ of $`B:Y`$. If its verification fails one can use $`-1.733\|B\|_F`$.

The type for intervals, integer subdivision and definite-matrix tests are those of [F24](F24-ExtremeRatios.md) §6. The extra magnitude sums and norm estimates use that same padding after at most 32 nonnegative products, additions and square roots. The denominator used for (11) uses the lower bound (10) throughout. The code includes branches for off-center Taylor expansions which are unused here. The success flags in §8 certify the stated tests at every retained box, hence uniformly by finiteness.

## 6. The target matrix and the global implication

For completeness the margin in $`u`$ controls the actual independent matrix too. Write $`A(Y)=L+D:Y`$, and $`B(Y)=(\prod r_i)^\delta\mathfrak f(Y)/\mathfrak f(\Pi)`$. We have $`m_l\le A(Y)\le C`$ with uniform positive bounds by (2),(5)–(6),(10), using that all $`r_i,d_i`$ are near 1. In particular $`B_*=I+O(|u|)`$ in [F14](F14-PressureError.md) (4). Indeed $`w_0\ge1/4,\ \bar w_0\ge(1-3/64)/4`$, and the square roots of the transverse entries change by $`O(|u|)`$ in Euclidean norm. The rank-one square root formulas from F24 give the bound. Thus $`D=S+O(|u|)`$. The positive bounds on $`s`$ and on the smallest eigenvalue in (11) are uniform by the finite checks.

Take $`0<Y<I,\ \theta=\log(s/A(Y))`$. In [F23](F23-CompactTest.md) §4 apply the scalar log representation to the **original** matrix $`D`$. With the target-independent constants included, write
$$
  F(\theta)=e^\theta L-s-s\theta+s\operatorname{tr}G(e^\theta D/s)
                +s\log s-s\delta\sum_i\log r_i+s\log\mathfrak f(\Pi).
$$
At the chosen $`\theta`$,
$$
 s\log(A(Y)/B(Y))\ge
             F(\theta)+c\|Y-p(e^\theta D/s)\|_F^2.                       \tag{12}
$$
Indeed $`p(e^\theta D/s)`$ minimizes the trace pairing minus log determinant terms, and $`-\log\mathfrak f`$ has Hessian bounded below by the identity. For the latter, each inverse-factor congruence by $`Y^{-1/2}`$ or $`(I-Y)^{-1/2}`$ increases the Frobenius norm. Constants $`c>0`$ here can decrease between bounds.

By the minimization in F23 and the diagonal transfer of §2, $`F(\theta)\ge\inf_{\tau} F(\tau)\ge c|u|^2`$ by (3),(11). The infimum over $`\tau`$ is the infimum of the scaled log ratio, since the two minimizations commute. Also $`F''(\tau)\ge m_l e^\tau`$ as in [F23](F23-CompactTest.md) (11), and $`F'(0)=O(|u|)`$ by $`D=S+O(|u|),\ s=1+O(|u|)`$ and the bounded derivative of $`p`$. The chosen $`\theta`$ is uniformly bounded, hence $`F(\theta)\ge c\theta^2-C|u|^2`$ by Taylor expansion and Young's inequality. Taking a small positive fraction of this estimate and the remaining fraction of the first gives $`F(\theta)\ge c'(|u|^2+\theta^2)`$. The Frobenius difference between $`p(e^\theta D/s)`$ and $`\Pi`$ is at most $`C(|u|+|\theta|)`$. This proves the claimed quadratic margin for the log ratio. Since $`A(Y)\ge m_l`$ and the discrepancy in (1) is bounded above, the identity $`A-B=A(1-\exp(-\log(A/B)))`$ gives (1). Extend to the endpoints by continuity.

For F2 take a global maximizing $`N`$. By [F14](F14-PressureError.md) §§1,6 its paired weights are continuous, with the required two-sided bounds, and the dual coordinate ranges over all of $`\mathbb R^3`$. Suppose $`\mathcal G\ge0`$ almost everywhere. As in [F23](F23-CompactTest.md) §5, [F14](F14-PressureError.md) (8) with zero interior pressure error now implies $`\mathcal G=0`$ almost everywhere because $`\Omega(N)\ge\Omega(M)`$. In any strict ordering chamber consider the continuous function $`\|u\|_\infty`$ of the dual coordinate. It tends to zero at the origin since the two weight vectors there equal $`(1/4,\ldots,1/4)`$ by symmetry. It cannot take a value strictly between zero and $`1/64`$, since a nonempty open subset with such values would contradict (1). By connectedness it is zero throughout the chamber. Continuity gives agreement of the weight maps everywhere, and [F23](F23-CompactTest.md) §5 then gives equality of the bodies by log support and the unit intercepts. Thus a distinct maximizing body requires a positive-measure set of strict negativity. Equations (1) and [F24](F24-ExtremeRatios.md) F2 confine it to (2a), proving F2.

## 7. Inputs and limits

* Note [F14](F14-PressureError.md) §§1–3,6, paired coordinates, formula and integral identity.
* Note [F22](F22-FixedRoot.md) F2, the stationary reference in its prescribed neighborhood.
* Note [F23](F23-CompactTest.md) §§2,4–5, matrix transfer and logarithmic minimization, entropy bound and equality.
* Note [F24](F24-ExtremeRatios.md) F1–2 and §§2–8, trial-to-root transfer, panel data, arithmetical enclosures and extreme ratios with both ratio bounds.

The comparison here is local in the relative weights and unrestricted in the target matrix interval. No global maximum claim for $`M`$, no tie and no uniqueness result is asserted.

## 8. Running the computation

Use the [F24](F24-ExtremeRatios.md) §8 inputs, exact source blocks and build instructions through generating the sixteen arrays in **cache** with **fields.py**. The previously checked arrays can be reused if identical. Keep **alg.hh**, **leaf.hh**, **range.hh**, **geo.hh** and **tailfix.hh** unchanged from F24. Add the source files below, each including its final line feed. Use the same platform, floating-point conventions and enabled assertions as F24.

```sh
g++ -std=c++17 -O3 -march=native -fno-fast-math -ffp-contract=off -frounding-math near.cc -o near
./near .015625 -1 16 2500000 >near64.log
```

The arguments specify the box radius, first index, exclusive last index, and a node cap per panel. The log columns are panel, success flag (required 1), nodes after exclusions, accepted leaves, geometric exclusions, maximum tested depth and four counts of subdivisions by stage. Require success on all seventeen rows and normal exit. The output log is included below for comparison. Proposals can affect counts.

**bounds.hh**

```cpp
#pragma once
#include "tailfix.hh"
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
inline double len(v a){return bigger(sqrt(dot(a,a)));}
inline double len(m a){return bigger(sqrt(inn(a,a)));}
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
struct Fit {
   const Region& r;
   b ell[4],mzero;
   mat ST[3],H,C0;vec os;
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
       mat j=widenmat(r.Pt*r.St,.0033);
       H=-1.*sym(r.Z*(j+freq(.776)*r.S)*transpose(r.Z));
       // m at equality, Lipschitz for sum of the three spectral terms
       mat Sc=mm(r.St.mid());
       b loss=freq(1.386)*radS;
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

**near.hh**

```cpp
#pragma once
#include "bounds.hh"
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
             if(!i)x=meet(x,b::two((b(vmin(u))-vmax(h)).lo(),(b(vmax(u))+vmax(h)).hi()));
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
      vec gw=f.os+dirprod(f.C0,J)-(1+inn(f.C0,r.S))*ds;
      mat Qw=c.Q2(f.C0,true);
      mat wloss=freq(.3125)/b(sl)*A;
      double wup=upperq(0,gw,Qw,h);
      if(db)printf("w=%g gw=%g error=%g ",wup,norm(gw.mid()),norm(gw.rad()));
      failed=2;if(wup>=mlo)return false;
      b cost=reciprocal(2*b(mlo)-max(0.,wup));
      mat Q=c.Q2(mat{},true)-freq(.145)/b(sl)*A;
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
      return robust(Q);
 }
};
}

```

**near.cc**

```cpp
#include "near.hh"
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
    Region r(q);Fit f(r);Near t(f);
    v h{tol,tol,tol};
    if(t.check(h)){st.f++;return 1;}
    st.h[t.failed]++;
    if(q.lev>=45){
      printf("FAIL %d at %.10g %.10g %.10g rad %.8g %.8g %.8g\n",t.failed,q.pt[0],q.pt[1],q.pt[2],q.rad[0],q.rad[1],q.rad[2]);
      if(t.good){
          printf("S err %g Pi err %g denom %g\n",f.radS,f.radPi,1+inn(f.C0.mid(),r.S.mid()));
          t.check(h,2);t.check(.5*h,2);t.check(v{},2);
      }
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
    int ret=1;
    for(int i=argc>2?atoi(argv[2]):-1;i<(argc>3?atoi(argv[3]):16);i++){
        Leaf q;q.read("cache",max(i,0));q.id=i;
        if(i<0){q.pt[0]=0x1p-25;q.rad[0]=0x1p-25;}
        Stat s;s.cap=argc>4?atol(argv[4]):30000;
        int j=rec(q,s,argc>1?atof(argv[1]):.01);
        printf("%2d %2d %ld %ld %ld %ld",i,j,s.n,s.f,s.out,s.depth);
        for(int k=0;k<4;k++)printf(" %ld",s.h[k]);
        puts("");fflush(stdout);
        if(j!=1)ret=0;
    }
    assert(!(fetestexcept(FE_DIVBYZERO|FE_OVERFLOW|FE_INVALID)));
    return !ret;
}
```

**near64.log**

```text
-1  1 1499 729 42 13 22 4 0 744
 0  1 1487 723 42 13 23 3 0 738
 1  1 1487 723 42 13 23 3 0 738
 2  1 1487 723 42 13 23 3 0 738
 3  1 1487 723 42 13 23 3 0 738
 4  1 1487 723 42 13 23 3 0 738
 5  1 1487 723 42 13 23 3 0 738
 6  1 1491 725 42 13 23 3 0 740
 7  1 1501 730 42 13 23 3 1 744
 8  1 2007 983 42 14 23 4 3 994
 9  1 8329 4109 112 17 28 6 1 4185
10  1 60050 29726 599 23 94 23 11 30196
11  1 349185 173428 2330 25 99 19 5 175634
12  1 35920 17735 451 18 17 2 1 18165
13  1 28441 13967 508 16 14 3 0 14457
14  1 13176 6295 587 17 7 0 0 6874
15  1 2376 1045 287 14 2 0 0 1329
```

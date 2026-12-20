# Note C4. Variations of the gauge at rough stationary bodies and the exact pressure equation

## 1. Statements

Put $`m=d-1\ge2,\ \beta=1/(m+2),\ b=m\beta,\ k=(m+1)b,\ F(A)=(\det A)^\beta`$. Use ordinary spherical area $`d\omega`$, generalized affine area $`\Omega`$, homogeneous gauges and the stationarity condition of Note [C2](C2-PressureAtoms.md) §1. All walls and bodies are compact convex with interior. Suppose $`M\subseteq H`$ is stationary in $`H`$, including the case of global maximality. Fix $`r_*\mathbb B\subseteq M\subseteq R_*\mathbb B`$, $`0<r_*<R_*`$. Let $`P`$ be the gauge of $`M`$, $`p=P|_{\mathbb S^m}`$, and write
$$
  B(\phi)=\nabla^2_S\phi+\phi I,\qquad A=B(p)_{\rm ac},\qquad f=F(A).
$$
Use the a.e. density before taking determinants. Write $`h_M,\lambda_M`$ for support and support pressure, with the lift of Note [AF3](AF3-FlowStationarity.md) F8 denoted by $`\gamma`$. Scalar functions on the sphere appearing in ambient expressions are extended positively homogeneously of degree one.

**C1.** At differentiability points of $`P`$ put
$$
 r_P(x)=\min\left(1,\inf_{y\in\mathbb S^m,\ y\ne x}
                   \frac{P(y)-\nabla P(x)\cdot y}{|y-x|^2}\right)
                      \qquad(x\in\mathbb S^m).
$$
There are $`\sigma>0,\ C<\infty`$, depending only on $`m,r_*,R_*`$, such that
$$
                    \int f r_P^{-1-\sigma}\,d\omega\le C .                 \tag{1}
$$
This is a rolling bound for the **polar**, in radial directions of $`M`$.

**C2.** For every $`C^2`$ test $`\phi`$,
$$
 \begin{split}
   \chi_P(\phi)
     &:=\int\left[m p^{-m-1}f\phi
                  -\beta p^{-m} f\operatorname{tr}(A^{-1}B(\phi))\right]\,d\omega\\
     &=\int h_M(\xi)\phi(Y)\,d\gamma(\xi,Y).                                \tag{2}
 \end{split}
$$
In particular $`\chi_P`$ is a nonnegative measure supported on $`p=p_H`$ with $`\chi_P(p)=k\Omega(M)`$. Here $`p_H`$ is the spherical gauge of $`H`$. Let $`P_t`$ be the greatest convex degree-one homogeneous minorant of $`P+t\phi`$, and $`M_t=\{P_t\le1\}`$. For small signed $`t`$, uniformly on $`\|\phi\|_{C^2}\le1`$ and after decreasing $`\sigma`$ if needed,
$$
                 \Omega(M_t)=\Omega(M)-t\chi_P(\phi)+O(|t|^{1+\sigma}).     \tag{3}
$$
The changed body need not lie inside $`H`$.

Conversely, for any such enclosed $`M`$ with $`A>0`$ a.e. and $`f\operatorname{tr}(A^{-1})\in L^1`$, the three conditions
$$
       \chi_P\ge0,\qquad
       \operatorname{supp}\chi_P\subseteq\{p=p_H\},\qquad
       \chi_P(p)=k\Omega(M)                                                \tag{4}
$$
suffice for stationarity. Here define the distribution by the first line of (2) and evaluate it on $`p`$ as a measure once nonnegativity is known. The scalar normalization cannot be dropped for this class, even with $`A=I`$ a.e. and $`M=H`$. This is a stationarity test, without global sufficiency.

**C3.** In the whole-space graph setting of Note [C3](C3-DiffuseContacts.md), $`m\ge3`$, write $`A=D^2_{\rm ae}U,\ f=F(A)`$, and let $`\mu`$ be the positional pressure of Note [W6](W6-GraphPressure.md). The bound (1) holds on each fixed ball with ordinary Lebesgue measure and
$$
 r_U(x)=\min\left(1,\inf_{y\in\mathbb R^m,\ y\ne x}
          \frac{U(y)-U(x)-\nabla U(x)\cdot(y-x)}{|y-x|^2}\right).
$$
With smooth compactly supported scalar test $`\phi`$, let $`U_t`$ be the ordinary convex envelope of $`U+t\phi`$. Then
$$
 \begin{split}
       -\beta\,\operatorname{div}\operatorname{div}(f A^{-1})&=\mu
                                   &&\text{in distributions},\\
        \mathcal E(U_t)-\mathcal E(U)
                     &=t\int\phi\,d\mu+O(|t|^{1+\sigma}) .                 \tag{5}
 \end{split}
$$
Here the constants including $`\sigma>0`$ may depend on $`m`$, the common model and obstacle bounds of Note [C3](C3-DiffuseContacts.md) and the fixed balls for observation or support, uniformly for $`\|\phi\|_{C^2}\le1`$.

## 2. Rolling in primal coordinates

Use first the Euclidean chart functions $`u`$ of Note [C3](C3-DiffuseContacts.md) §§2–5, on a fixed bounded observation ball. Thus $`u(y)=P(e+y)`$ in a body chart, or $`u=U`$ in the graph problem, and in this section $`A=D^2_{\rm ae}u,\ f=F(A),\ T=f\operatorname{tr}(A^{-1})`$. For $`0<s\ll1`$ consider the differentiability points $`x`$ in the ball at which some distinct $`y`$ in the ball satisfies
$$
             u(y)-u(x)-\nabla u(x)\cdot(y-x)<s|y-x|^2 .                    \tag{6}
$$
Denote this set by $`E_s`$, measurable by testing on a countable dense set with the strict inequality. We claim
$$
                     \int_{E_s} f\le C s^{1+\delta},
                               \qquad \delta=(1-b)\eta>0                  \tag{7}
$$
using Note [C3](C3-DiffuseContacts.md) (1) on sufficiently large bounded regions.

For each such pair put $`z=(1-\tau)x+\tau y`$ with the fixed small $`\tau`$ of Note [C3](C3-DiffuseContacts.md) §5. Choose the centered section at $`z`$ of height $`h=8s|x-y|^2`$. Apply that paper's §2 selection in decreasing dyadic height bins with disjoint $`\rho`$-copies. In case multiple pairs give the same center, include all their sections. The proof only uses the comparison between individual sections, so this is allowed. Each listed center $`z`$ is covered by a selected $`\tfrac12 S_i`$ with $`h_i\ge h/2`$. For clarity about this factor of two, we take $`\tau`$ small enough that $`C_m\tau\le1/8`$ in Note [C3](C3-DiffuseContacts.md) (4). With $`g_i=\ell_i-u`$ as there, we have
$$
       g_i(z)\ge h_i/2,\qquad
         0\le g_i(z)-(1-\tau)g_i(x)-\tau g_i(y)\le h/8\le h_i/4.
$$
Thus $`g_i(x)\ge h_i/8>0`$ by the global upper bound $`g_i(y)\le C_m h_i`$, and $`x\in S_i`$. Also $`g_i(y)\ge-C h_i`$, so contracting $`y`$ toward the center of $`S_i`$ by a fixed factor puts it in $`S_i`$. In particular for the pair defining each **selected** section we have
$$
       R_i=\operatorname{diam}S_i\ge c\sqrt{h_i/s},\qquad
       K_{T,i}=\zeta_i R_i^2/h_i\ge c (R_i^2/h_i)^{1-b}
                                      \ge c' s^{-(1-b)},
         \qquad \zeta_i=h_i^b |S_i|^{-2\beta}.
$$
The middle bound uses $`|S_i|\le C R_i^m`$. By Note [C3](C3-DiffuseContacts.md) (6)–(7) the affine area on each $`S_i`$ is at most $`C\zeta_i |S_i|`$ and on a fixed fraction of its disjoint small copy $`T\ge c K_{T,i}`$. Consequently
$$
        \int_{E_s} f\le C\sum_i\zeta_i|S_i|
           \le C s\sum_i K_{T,i}|S_i|
           \le C' s^{1+\delta}\int T^{1+\eta}\le C''s^{1+\delta}.
$$
The last integration is on a fixed bounded region containing the sections. This proves (7).

For graphs and bounded $`x`$, all witnesses to (6) for the full-space infimum are uniformly bounded, since the growth at infinity is uniformly of order $`|y|^{m^2/2}`$ with positive leading coefficient, and gradients at bounded $`x`$ are bounded. For bodies a witnessing pair on the sphere obeys
$`\nabla P(x)\cdot x\ge 1/R_*,\ \nabla P(x)\cdot y\ge1/R_*-4s`$
and $`|\nabla P(x)|\le1/r_*`$. Thus one of finitely many chart axes $`e`$ has both $`e\cdot x,e\cdot y`$ uniformly positive. Pass to $`x/(e\cdot x)-e,\ y/(e\cdot y)-e`$. These charts are uniformly bi-Lipschitz there, and the supporting-plane gap divides by $`e\cdot y`$. Therefore the chart estimate with $`C s`$ in place of $`s`$ gives the same order on the sphere, using the comparability of determinants and measures in Note [C3](C3-DiffuseContacts.md) §2. Summation over dyadic thresholds gives (1) and its graph counterpart for any $`0<\sigma<\delta`$. In either setting the norm of the inverse matrix is at most $`C/r_P`$ or $`C/r_U`$ a.e. by testing short chords in the quadratic expansion.

## 3. Convexification away from the exceptional sets

Use tests of $`C^2`$ norm at most one. For a body the minorant $`P_t`$ exists and satisfies
$$
             (1-C|t|)P\le P_t\le (1+C|t|)P
$$
by comparison with the left homogeneous gauge. Thus it is a gauge and $`d_H(M_t,M)=O(|t|)`$. At a differentiability point $`x`$ on the sphere with $`r_P(x)>L|t|`$ for a sufficiently large fixed $`L`$,
$$
                P_t(x)=P(x)+t\phi(x).
$$
Indeed the homogeneous tangent linear form on the right supports the perturbed data globally. The tangent error of $`\phi`$ is bounded by $`C|y-x|^2`$ on the sphere, using the $`C^2`$ bound near $`x`$ and bounded values and derivatives elsewhere. Equality gives equality also of the a.e. Hessian matrices on this good set, since two functions having quadratic expansions and agreeing on a set have equal jets at density points of that set.

Exactly the same argument applies to the graph envelope when $`r_U(x)>L|t|`$, using ordinary affine supports. We have $`|U_t-U|\le |t|`$. Moreover the change is supported in a fixed bounded set. At any sufficiently large $`x`$, every affine support to $`U`$ there lies uniformly below $`U-1`$ on the ball of the test support. Otherwise a supporting slope would be bounded by testing on a slightly larger ball, impossible by the uniform superlinear growth and the bound at zero. Thus such supports still give equality for the envelope outside the large ball. The graph cost change is the negative change of graph area by Note [W2](W2-Obstacle.md) §2.

On a good set the relative Hessian change has norm at most $`C|t|/r_P`$ or $`C|t|/r_U`$, at most $`1/2`$ by choice of $`L`$. The error in the first-order expansion of the area integrand is bounded by
$$
                        C f (|t|/r)^{1+\sigma}
$$
where $`r=r_P`$ or $`r_U`$, reducing $`\sigma\le1`$. This follows by ordinary Taylor expansion of the determinant power at the identity after conjugating by $`A^{-1/2}`$, and of the uniformly positive scalar weight in the body case. On the remaining set the **new** area integrand is nonnegative, and the integral of the absolute value of the old integrand and its linear term is bounded by
$$
        C\int_{\{r\le L|t|\}} f(1+|t|/r)\le C' |t|^{1+\sigma}
$$
by (1) or its graph version. Ignore null sets as usual. Therefore
$$
 \begin{split}
       \Omega(M_t)-\Omega(M)&\ge-t\chi_P(\phi)-C|t|^{1+\sigma},\\
       \mathcal E(U_t)-\mathcal E(U)
            &\le-t\beta\int f A^{-1}:D^2\phi + C|t|^{1+\sigma}.            \tag{8}
 \end{split}
$$
The graph line only integrates the compact change. In particular these bounds require no assumption on the second derivatives of the convexified data in the exceptional set.

## 4. Recovering test values at pressure contacts

For a body take an incident pair $`(\xi,Y)`$ with $`Y\in F_M(\xi)`$. Set $`s=|t|`$, $`D_\xi=\operatorname{diam}C_{L_1 s}(\xi)`$ for the closed cap of Note [C3](C3-DiffuseContacts.md), with $`L_1`$ sufficiently large compared with the ball bounds. Then
$$
        0\le 1+t\phi(Y)-P_t(Y)\le C s D_\xi .                               \tag{9}
$$
In fact the linear form
$$
            (1+t\phi(Y)-C s D_\xi)\ \xi/h_M(\xi)
$$
lies below $`P+t\phi`$. Test it at $`Y'\in\partial M`$, writing $`z=\xi\cdot Y'/h_M(\xi)\le1`$. For $`z<1/2`$ the gap is positive for small $`s`$ by uniform bounds. For $`z\ge1/2`$ the gap is
$$
              (1-z)(1+t\phi(Y))+t(\phi(Y')-\phi(Y))+C s D_\xi z .
$$
Outside the cap the first term dominates the possible negative term for large $`L_1`$. Inside the cap use the uniform Lipschitz bound on $`\partial M`$ of the homogeneous extension of $`\phi`$. This proves (9).

Note [C3](C3-DiffuseContacts.md) (2) and bounded pressure mass give $`\int D_\xi\,d\lambda_M\le C s^\epsilon`$ for some $`\epsilon>0`$. By Note [AF3](AF3-FlowStationarity.md) F8 (5), using $`d_H(M_t,M)=O(s)`$ and $`|M_t\triangle M|=O(s)`$,
$$
       \Omega(M_t)-\Omega(M)
                  \le -t\int h_M(\xi)\phi(Y)\,d\gamma+O(s^{1+\epsilon})
$$
with $`\epsilon\le1`$. Compare with (8) for the two signs of $`t`$, giving equality of linear coefficients. This proves (2)–(3) after reducing the exponent.

The right side of (2) acts on continuous spherical tests via their degree-one extensions. It is positive on nonnegative tests, and is carried by contact rays since $`\lambda_M`$ is carried by $`h_M=h_H`$. Taking the test $`p`$ in this measure representation gives $`\int h_M\,d\lambda_M=k\Omega(M)`$, proving necessity in (4).

For a graph, at a positional pressure point $`x`$ with slope $`v=\nabla U(x)`$, the affine function
$$
 y\longmapsto U(x)+v\cdot(y-x)+t\phi(x)
                    -s\,\operatorname{diam} C_{2s}(v)
$$
lies below $`U+t\phi`$. This uses the Lipschitz bound one on the cap and the bound one on absolute values off it. Hence $`U_t(x)\ge U(x)+t\phi(x)-s\operatorname{diam}C_{2s}(v)`$. Use Note [W6](W6-GraphPressure.md) (1) together with the slope projection and Note [C3](C3-DiffuseContacts.md) (2). We obtain
$$
          \mathcal E(U_t)-\mathcal E(U)\ge t\int\phi\,d\mu-O(s^{1+\epsilon})
$$
for some $`\epsilon>0`$. Comparing with (8) in both signs proves (5).

## 5. Converse for the body equation

Assume the hypotheses of the converse and (4). Write $`Q`$ for any gauge of a body containing zero in its interior, $`q`$ its spherical restriction, and $`A_q=B(q)_{\rm ac}`$. We have
$$
     \int \beta p^{-m} f A^{-1}:A_q
          \le\int m p^{-m-1}f q-\chi_P(q).                                \tag{10}
$$
Indeed take smooth spherical gauges $`q_j`$ by averaging rotations of $`q`$ with a smooth nonnegative approximate identity. The functions converge uniformly. The positive matrix measures $`B(q_j)`$ are rotational convolutions of $`B(q)`$, and their densities tend to $`A_q`$ a.e. For example take kernels in rotation balls of radius $`1/j`$, bounded by the reciprocal volume times a fixed constant. Projection by the rotation action gives kernels in spherical balls of radius $`1/j`$ bounded by $`Cj^m`$ in local frames, by the smooth submersion onto the sphere. The transported frame errors are $`O(1/j)`$ times the convolution of the trace measure. Differentiation of measures gives the stated convergence. Apply the test identity defining $`\chi_P`$ on each $`q_j`$, then use Fatou and positivity on the left. This proves (10).

Concavity on the positive semidefinite cone gives $`F(A_q)-f\le \beta f A^{-1}:(A_q-A)`$. Thus the gauge comparison functional of Note [AF3](AF3-FlowStationarity.md) (3) satisfies
$$
      \mathcal I_M(Q)\le (m-b)\Omega(M)-\chi_P(q)
                          =\chi_P(p-q),
$$
since $`m-b=k`$. For an enclosed rival, $`q\ge p_H=p`$ on the support of $`\chi_P`$, giving $`\mathcal I_M(Q)\le0`$. Note [AF3](AF3-FlowStationarity.md) F7 yields stationarity. This implication does not use (1) or the pressure conclusion for stationary bodies.

Here is a test of the scalar condition in (4). Take $`P(x)=|x|+\tau|x_1|`$, with $`\tau>0`$ small, and $`H=M=\{P\le1\}`$. Then $`A=I`$ a.e. Put $`w=p^{-m}`$ and write $`\sigma_0`$ for area measure on the equator $`x_1=0`$. As measures,
$$
    \chi_P=m p^{-m-1}d\omega-\beta(\Delta_S w +m w\,d\omega),
                 \qquad
    \Delta_S p=-m(p-1)d\omega+2\tau\sigma_0.
$$
The singular part of $`\Delta_S w`$ is $`-2m\tau\sigma_0`$, by the two one-sided derivatives. Off the equator the density of $`\chi_P`$ tends uniformly to $`k>0`$ as $`\tau\downarrow0`$ since the two formulas on the hemispheres extend smoothly across their closures. Hence the first two conditions hold. Integrating by parts on both hemispheres, including the derivative jumps, gives $`\int p\,d\Delta_S w=\int w\,d\Delta_S p`$ and thus
$$
             \chi_P(p)=k\Omega(M)-2\beta\tau|\mathbb S^{m-1}|
                         < k\Omega(M).
$$
In particular this body is not stationary. The example uses a singular part in the full Hessian of its gauge.

## 6. Inputs and limits

* Note [C3](C3-DiffuseContacts.md), (1)–(2) and §§2–5, including the variable-height covering and the sets in (7).
* Note [AF3](AF3-FlowStationarity.md), F7–8 at an interior origin with the simultaneous lift, and §2 for the chart integral on the sphere.
* Note [W6](W6-GraphPressure.md), §§1–4, pressure and slope projection. Note [W2](W2-Obstacle.md), §2 for the compact change formula. Note [W5](W5-GraphHessian.md), §2 uniform growth.
* Note [SC1](SC1-Stationary.md), (S1) for the smooth precedent. Its sufficient conditions for a global maximum use other hypotheses. Note [RL1](RL1-RollingRadius.md), (R1) concerns physical rolling. The polar bound (1) here is obtained separately.

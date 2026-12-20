# Note W2. A unique whole-space convex graph at the scale of a flat contact

## 1. The graph problem

Write $`m\ge3,\ \beta=1/(m+2),\ a=m^2/2,\ h=a/2,\ q=a/(a-1)`$ and $`\sigma=|\mathbb S^{m-1}|`$. Fix $`C>0`$. On $`\mathbb R^m`$ put $`P(x)=C|x|^a`$ and for $`x\ne0`$ put
$$
 \begin{split}
 A&=D^2P,\quad F(B)=(\det B)^\beta\quad (B\ge0),\quad S=DF(A),\\
 L&=\beta(a C)^{-2\beta}(a-1)^{\beta-1},
             \qquad c=\sigma L\big((m-1)(a-1)-1\big),\\
 D_A(B)&=F(A)+S:(B-A)-F(B).
 \end{split}                                                              \tag{1}
$$
Matrix pairings are by trace. For a finite convex function $`U`$, use its distributional Hessian $`D^2U=B\,dx+\mu_s`$, with $`\mu_s`$ its singular matrix measure. Let $`G`$ be any finite convex function on $`\mathbb R^m`$ with
$$
                   G(0)=0,\qquad G\le\theta P+K\quad
                      (0\le\theta<1,\ K\ge0).
$$
In particular a convex Lipschitz function vanishing at zero is allowed. Set
$$
 \begin{split}
 \mathcal E(U)&=cU(0)+\int_{\mathbb R^m} D_A(B)\,dx
                           +\int_{\mathbb R^m\setminus\{0\}}S:d\mu_s,\\
 \mathcal B(G)&=\inf_{U\ge G}\mathcal E(U)
                       \qquad(U\text{ finite convex on }\mathbb R^m).
 \end{split}                                                              \tag{2}
$$
The Hessian measure of each finite convex graph has no atom at zero. All costs in (2) are nonnegative for admissible $`U`$.

**W1.** There is exactly one minimizer $`U_G`$ in (2), and $`\mathcal B(G)<\infty`$. It is smooth with positive Hessian outside a compact set, and
$$
                        R^{-a}U_G(Rx)\longrightarrow P(x)                  \tag{3}
$$
locally uniformly as $`R\to\infty`$. Its Monge–Ampère measure has no singular part. Its coincidence set with $`G`$ is nonempty and compact. For $`G_i\to G`$ locally uniformly under common $`\theta,K`$, the minima converge and the minimizers converge locally uniformly.

**W2.** In computing the infimum one may use just graphs equal to $`P`$ off a compact set, with $`U\ge G+\eta,\ D^2 U\ge\eta D^2P`$ for some $`\eta>0`$ allowed to depend on the competitor. Singular Hessians are permitted. For any admissible $`U`$ equal to $`P`$ off a compact set,
$$
                     \mathcal E(U)=\int\big(F(A)-F(B)\big)\,dx.            \tag{4}
$$
The two terms on the right are subtracted before integration. No separate finiteness of the two full-space graph areas is implied.

**W3.** Addition of a linear form to $`G`$ preserves the minimum and adds that form to the minimizer. The minimum vanishes precisely when
$$
                     G(x)\le P(x)+b\cdot x\quad\text{for some }b\in\mathbb R^m.
                                                                            \tag{5}
$$
For $`G`$ positively homogeneous of degree one, $`\mathcal B(tG)=t^q\mathcal B(G)`$ for $`t>0`$. Thus every nonlinear convex positively one-homogeneous $`G`$ has strictly positive cost.

These results concern a flat-contact graph model. They make no assertion of uniqueness for a body maximizing affine area in a bounded wall.

## 2. Stress, lower semicontinuity and the Hessian estimate

With $`r=|x|`$, $`\omega=x/r`$, direct differentiation gives
$$
 S=Lr^{2-m}\big(\omega\otimes\omega+(a-1)(I-\omega\otimes\omega)\big),
               \qquad \operatorname{div}\operatorname{div}S=-c\delta_0 .   \tag{6}
$$
This is the radial stress calculation of Note [M1](M1-Moving.md) §4. Indeed test on the spherical mean $`\bar v(r)`$ of a smooth compactly supported function. The integral divided by $`\sigma L`$ is
$`\int_0^\infty(r\bar v''+(m-1)(a-1)\bar v')\,dr=(1-(m-1)(a-1))v(0)`$.
The test identity extends to differences of finite convex functions with compactly supported difference. For each such convex function the Hessian mass on $`B_\rho`$ is $`O(\rho^{m-1})`$ at small radii by local Lipschitz continuity, testing the trace with a scaled cutoff. Thus its $`S`$-weighted mass there is $`O(\rho)`$ by summing on dyadic annuli. This holds uniformly on mollification, so use weak convergence off zero and the small-ball bound. In particular compact changes of $`U`$ of finite cost have energy change exactly the negative of the change in ordinary graph area on a ball containing the modification in its interior. Local graph area is finite since $`F(B)\le C_1|B|^{m\beta}`$ and $`m\beta<1`$. This proves (4).

The function $`F`$ is concave, strictly so on positive definite matrices, by the determinant root inequality and the strictly concave scalar power $`m\beta`$. Its tangent at a positive definite matrix strictly separates it from each different positive semidefinite matrix. In fact for $`Y=A^{-1/2}BA^{-1/2}`$ the normalized gap is
$$
       D_A(B)/F(A)=1-m\beta+\beta\,{\rm tr}\,Y-(\det Y)^\beta
                         \ \asymp\ \min(|Y-I|^2,|Y-I|).                    \tag{7}
$$
Use the arithmetic-geometric mean inequality for strict separation, the negative definite Hessian at the identity for the local estimate and sublinear growth for large $`Y`$. The norm is Euclidean on matrix entries.

We give details about lower semicontinuity including the singular term. Under local uniform convergence of finite convex functions the Hessians converge as measures against compactly supported continuous tests by distributional convergence and local mass bounds. For nonnegative continuous compact weights $`\chi`$, the upper semicontinuity of $`\int\chi F(B)\,dx`$ follows also from the following elementary argument. Use tangent upper bounds
$$
             F(B)\le (1-m\beta)F(H)+DF(H):B\qquad (H>0).
$$
Use a countable dense set of $`H`$'s including arbitrarily large scalar matrices. The pointwise infimum equals $`F(B)`$, including on the singular-matrix boundary by using $`H=B+\epsilon I`$ in the limit. On the singular part of the Hessian measure the infimum of $`DF(H):d\mu_s/d|\mu_s|`$ is zero by the large scalar matrices. Thus the integral against $`\chi`$ equals the infimum of the integrated affine bounds on **the full Hessian measure**, allowing continuous convex combinations with spatially varying coefficients and finitely many of the bounds. Indeed first take the pointwise minimum among the first $`j`$ densities relative to $`dx+|\mu_s|`$, then approximate the measurable choices by continuous simplex-valued functions in $`L^1`$ for the finite weighted sum of those densities on the compact support. This approximation follows by regularity and projection to the simplex. Finally increase $`j`$, using domination by the first bound. Every continuous combination gives a continuous functional under the stated convergence. This proves upper semicontinuity. In consequence the gap integrals including the singular term are lower semicontinuous with compact nonnegative weights away from zero, also for varying reference $`A`$'s converging uniformly to a positive definite field there. Exhaustion and nonnegativity give lower semicontinuity of (2).

Let $`U`$ be admissible with finite energy $`D=\mathcal E(U)`$, and let $`w=U-P`$. By (7), $`A\asymp r^{a-2} I`$, $`F(A)\asymp r^{a-m}`$, there is a splitting
$$
       D^2w=B_2\,dx+B_1,\qquad
       \int r^{4-m-a}|B_2|^2\,dx+\int r^{2-m}d|B_1|\le C_2 D.             \tag{8}
$$
Take the absolutely continuous difference on $`|Y-I|\le1`$ as $`B_2`$, everything else as the matrix measure $`B_1`$. The weight in its bound follows also directly from (6).

## 3. Compactness and growth

Choose $`b_0\in\partial G(0)`$. For the estimates leading to (9), subtract $`b_0\cdot x`$ from $`G,U`$, leaving the energy unchanged, and hence suppose $`U\ge G\ge0`$. The slopes $`b_0`$ are uniformly bounded for common $`\theta,K`$ by evaluation on the unit sphere. We claim for $`\mathcal A_R=\{R/4<|x|<R\}`$,
$$
 \fint_{\mathcal A_R}|w|
       \le C_3(D+\sqrt D\,R^h),\qquad
 \fint_{\mathcal A_R}|w|=o(R^h)\quad(R\to\infty)                          \tag{9}
$$
where the second assertion is for each fixed function. If $`D=0`$, (8) and $`w(0)=0`$ give a linear difference. The inequality $`P+w\ge0`$ at zero forces that linear form to vanish. Assume $`D>0`$.

Use $`R_j=2^j`$ for all integers $`j`$, and the means $`u_j,v_j`$ of $`w,\nabla w`$ on $`\mathcal A_{R_j}`$. Let $`e_j`$ be the square root of the first integral of (8) there and $`d_j`$ the second integral there. Thus $`\sum(e_j^2+d_j)\le C_4 D`$. As in Note [U1](U1-StabilityAll.md) §3, two rescaled $`L^1`$ Poincaré estimates, the first on the gradient of bounded variation, give
$$
 \fint_{\mathcal A_{R_j}}|w-u_j-v_j\cdot x|
   \le C_5(R_j^h e_j+d_j).
$$
Indeed the bound is $`C_5 R_j^{2-m}|D^2w|(\mathcal A_{R_j})`$, followed by Cauchy–Schwarz on the first part. Comparing on the overlaps gives
$$
 |u_{j+1}-u_j|+R_j|v_{j+1}-v_j|
      \le C_6\big(R_j^h(e_j+e_{j+1})+d_j+d_{j+1}\big).                    \tag{10}
$$
Telescoping from $`u_{-\infty}=U(0)\le D/c`$ yields $`|u_j|\le C_7(D+\sqrt D R_j^h)`$, also $`u_j=o(R_j^h)`$ at positive infinity by splitting off any fixed finite upper cutoff in the sum and then using $`e_j\to0`$.

Choose $`R_J\asymp D^{1/a}`$. For $`j\le J`$, $`w\ge- C R_j^a`$ bounds the absolute mean by $`|u_j|+2C R_j^a`$. Hence $`R_J |v_J|\le C_8D`$ by affine approximation. For $`j>J`$, telescope (10) to get
$$
 |v_j|\le C_9\big(D/R_J+\sqrt D\,R_j^{h-1}\big)
                         \le C_{10}\sqrt D\,R_j^{h-1}
$$
since $`h>1`$. In fact $`v_j=o(R_j^{h-1})`$ by the same tail argument. Affine approximation proves (9), extending to all $`R`$ by covering with a bounded number of dyadic annuli.

It follows that any sequence with bounded $`D`$ and common $`\theta,K`$ is locally uniformly precompact. Indeed after the slope subtraction the graphs are nonnegative, their integrals on each fixed ball are bounded by (9) and summation, and convexity bounds interior values and hence local Lipschitz constants. At infinity (9) and convexity give (3) for **every** finite-cost admissible graph, since the rescaled differences tend to zero in $`L^1`$ on every ball and the subtracted slopes are negligible. The rescaled subgradients converge uniformly on compact sets to $`\nabla P`$ by the supporting inequality and differentiability of $`P`$. In the original coordinates the class has finite infimum since $`P+K\ge G`$. Compactness, closure of the obstacle condition and lower semicontinuity now give a minimizer.

## 4. Energy approximation by graphs with a fixed exterior

Given an admissible $`U`$ of finite cost and $`0<\eta<1`$, first replace it by
$$
                U_\eta=(1-\eta)U+\eta(P+K+1).
$$
The cost is at most $`(1-\eta)\mathcal E(U)+\eta c(K+1)`$ by convexity. We have $`U_\eta\ge G+\eta,\ D^2 U_\eta\ge\eta D^2P`$. Write $`w=U_\eta-P`$ without subtracting any linear form. The last part of (9) holds since $`h>1`$. Take a smooth cutoff $`\chi_R(x)=\chi(x/R)`$ between zero and one, equal to one on $`B_R`$, zero outside $`B_{2R}`$. Use $`U_{\eta,R}=P+\chi_R w`$. This preserves the strict obstacle margin at large $`R`$ since $`P-G\to+\infty`$.

On $`R<|x|<2R`$ its Hessian differs from the direct convex combination by an absolutely continuous error $`E_R`$ bounded by $`C_{11}(R^{-1}|\nabla w|+R^{-2}|w|)`$. By (3) and subgradient convergence, $`\|E_R\|_\infty=o(R^{a-2})`$ there. Thus for fixed $`\eta`$ and sufficiently large $`R`$, $`D^2 U_{\eta,R}\ge(\eta/2)D^2P`$. We also have
$$
                \int_{R<|x|<2R} R^{4-m-a}|E_R|^2\,dx=o(1).                \tag{11}
$$

To prove (11), write $`W_R(y)=R^{-h} w(Ry)`$ on $`1/2<|y|<3`$. Its $`L^1`$ norm is $`o(1)`$, its sup norm $`O(R^h)`$, and its Hessian splits into a density of $`L^2`$ norm $`o(1)`$ and a measure of variation $`o(R^{-h})`$ by the tails of (8). Take a nonnegative smooth compactly supported cutoff $`\phi`$ there which is one on $`1\le|y|\le2`$. Put $`\gamma=(m+2)/2,\ T=\|\nabla(\phi^\gamma W_R)\|_2`$. Integration by parts gives
$$
 T^2=\int |\nabla\phi^\gamma|^2 W_R^2
                 -\int\phi^{2\gamma}W_R\,d(\Delta W_R).
$$
This follows also by interior convolution since the function is locally Lipschitz and the Laplacian a measure. The last absolute term is $`o(1)T+o(1)`$ by Sobolev and the two Hessian bounds. The first is at most
$$
 C_{12}\|W_R\|_1^{2/\gamma}
           \|\phi^\gamma W_R\|_{2m/(m-2)}^{2-2/\gamma}
       \le o(1)T^{2-2/\gamma}
$$
by Hölder. Hence $`T=o(1)`$, so $`W_R\to0`$ in $`H^1`$ on the smaller annulus. Changing scales gives (11).

The energy on the transition annulus tends to zero. In (7) the direct convex combination with the identity has gap at most the initial gap. Adding the normalized error $`A^{-1/2}E_R A^{-1/2}`$ costs at most a constant times the initial gap plus the squared normalized error, by (7) and the uniform smallness of this error. Multiplication by $`F(A)`$ and (11) give the bound. The singular part is merely multiplied by the cutoff. Thus $`\limsup_{R\to\infty}\mathcal E(U_{\eta,R})\le\mathcal E(U_\eta)`$, treating the closed annulus in the tail bound for any measure on its boundary spheres. This proves W2 on sending $`\eta\downarrow0`$.

## 5. Equality and the exterior

Every minimizer has $`B>0`$ almost everywhere. Otherwise mix with $`P+K+1`$ as in §4. On a bounded positive-measure set off zero where $`F(B)=0`$, the concavity gain in $`F`$ is at least $`(\eta^{m\beta}-\eta)F(A)`$ by monotonicity on the matrix cone. On the rest the gain is nonnegative. Subtracting these gains from the convex combination of costs beats the minimum as $`\eta\downarrow0`$, impossible. Thus if $`U,V`$ minimize, equality for their midpoint and strict concavity on the positive definite cone give
$$
                   (D^2U)_{\rm ac}=(D^2V)_{\rm ac}\quad\text{a.e.}           \tag{12}
$$
Here and below the ac subscript denotes the density.

We give the singular-measure argument separately. The Monge–Ampère measure of a convex $`U`$ assigns to a Borel set the volume of its subgradient image. Its density is $`\det B`$ by [Trudinger and Wang, *The affine Plateau problem*, Lemma 2.1](https://arxiv.org/pdf/math/0405541v1#page=6). The following is the local improvement of their Lemma 2.3, using only an increase of the graph. If the measure has a singular part, choose an open ball $`D_0`$ containing strictly positive singular mass. Its total measure is finite by local Lipschitz continuity. For small $`\epsilon>0`$, the measure $`(\det B+\epsilon)\,dx`$ has strictly smaller mass on $`D_0`$. Solve the convex Dirichlet problem for this measure in $`D_0`$ with boundary values $`U`$, obtaining $`v`$ continuous on the closed ball by [Mooney, *The Monge–Ampère Equation*, Theorem 1, p. 6](https://arxiv.org/pdf/1806.09945v1#page=6). If $`v\le U`$ throughout, its subgradient image on the open ball would contain that of $`U`$, contradicting the mass inequality. This inclusion follows by sliding each supporting plane of $`U`$ down to $`v`$, using common boundary values, as in §3.2 of the same reference.

Replace $`U`$ in the ball by $`\max(U,v)`$. This remains convex globally. For example first use $`\max(U,v-\delta)`$, unchanged near the boundary for each $`\delta>0`$, and pass to the limit. The obstacle is retained. The area increases strictly on the nonempty open set $`\{v>U\}`$ since the a.e. determinant there has increased by $`\epsilon`$. Outside that set the new graph has the same a.e. Hessian as $`U`$, since two twice differentiable functions agreeing on a set have equal jets through order two at its density points. The resulting area increase contradicts the compact-change identity of §2. This proves the claimed absence of a singular Monge–Ampère part. It does not by itself identify all entries of the Hessian measure.

Every minimizer is affine maximal on the region where $`U>G`$, in the sense of compactly supported convex variations of graphs. Indeed use any variation on a ball there agreed on a boundary collar, and take a sufficiently small positive fraction so the obstacle remains satisfied. Concavity of $`F`$ and the compact-change identity give the full comparison. This is the local definition in [Trudinger and Wang, §2 definition before (2.12)](https://arxiv.org/pdf/math/0405541v1#page=8).

For $`|x|`$ large, the ball of radius $`|x|/4`$ about $`x`$ is free by (3) and the growth of $`G`$. On each segment from $`x`$ to its boundary there is a strict midpoint gap by (3) after scaling by $`|x|`$, since the comparison function $`P`$ has such a gap uniformly on the compact set of rescaled endpoint pairs. Thus after subtracting $`U(x)`$ the graph lies strictly below the degree-one cone from the center to the boundary data except at the center. Equality at any intermediate point would force linearity on that entire segment. By [Sheng, Trudinger and Wang, Lemma 2.3 and Proposition 2.1](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=5), $`U`$ is smooth with positive Hessian in a neighborhood of each such $`x`$. In the dual equation used for that result, the exponent of the determinant in the derivative of (2.11) is $`-1/(m+2)`$, as in [Trudinger and Wang (7.4)](https://arxiv.org/pdf/math/0405541v1#page=28), covered by Lemma 2.2 of Sheng, Trudinger and Wang.

By (12) any two minimizers differ by an affine function in the connected exterior of a large ball. They have the same Monge–Ampère measure everywhere, so Dirichlet uniqueness on that ball after subtracting this affine function gives the same difference globally. Since their Hessians now agree as measures, equal cost implies that the difference has zero constant part.

## 6. Eliminating a linear difference

Suppose $`U\pm b\cdot x`$ both minimize, $`b\ne0`$. The midpoint $`U`$ minimizes too and satisfies
$$
                               U(x)\ge G(x)+|b\cdot x|.
$$
Set $`e=b/|b|`$ and $`V_\tau(x)=(U(x+\tau e)+U(x-\tau e))/2`$, for $`\tau>0`$. Convexity of $`G`$ yields $`V_\tau\ge G+\tau|b|`$. Choose a fixed large $`R`$ so $`U`$ is smooth with positive Hessian and $`U\ge G+1`$ on $`|x|\ge R-1`$. Take the cutoff of §4 and form
$$
                         W_\tau=U+\chi_R(V_\tau-U).
$$
On the closed transition annulus $`V_\tau-U=O(\tau^2)`$ in $`C^2`$. Thus $`W_\tau`$ is convex for sufficiently small $`\tau`$, and $`W_\tau\ge G+\tau|b|`$ everywhere.

By (4) in its compact-change form,
$$
                         \mathcal E(W_\tau)\le\mathcal E(U)+O(\tau^2).
$$
Indeed on the annulus the area difference is $`O(\tau^2)`$ by smoothness and positivity. On $`B_R`$ the new graph area is bounded below by the average of the old areas over the translated balls $`B_R\pm\tau e`$, by concavity applied to the a.e. Hessians. This average differs from the original integral by $`O(\tau^2)`$. To see this, replace the integrand by a smooth compactly supported function agreeing with it on a neighborhood of the sphere. The changes of domain use only that neighborhood, and the two first derivatives in the translation cancel. Subtract the constant $`\tau|b|`$ from $`W_\tau`$. This is still admissible, reducing (2) by $`c\tau|b|`$, a contradiction. Hence the minimizer is unique. Also $`U_G-G\to+\infty`$, and if positive everywhere a constant reduction is possible, proving the contact assertion.

## 7. Dependence and tests

When $`G_i\to G`$ as in W1, use any of the competitors in W2 for $`G`$. It is eventually admissible for $`G_i`$ by uniform convergence on compact sets and $`G_i\le\theta P+K`$ outside. This proves upper semicontinuity of the minimum. The reverse bound follows by §3 compactness and lower semicontinuity, and every subsequential limit of minimizers must be the unique $`U_G`$.

Adding a linear form affects neither the Hessian measure nor the value at zero. Under (5), $`P+b\cdot x`$ has zero cost. Conversely zero cost forces the Hessian $`D^2P`$ as a measure by (7), (6), and no atom at zero, and forces $`U(0)=0`$. Finally the rescaling $`U(x)\mapsto \lambda^{-a}U(\lambda x)`$ multiplies the cost by $`\lambda^{-a}`$ by (1), including for singular measures. It multiplies a homogeneous degree-one obstacle by $`\lambda^{1-a}`$, proving the scaling in W3. Such an obstacle satisfying (5) lies below $`b\cdot x`$ by rescaling to zero, hence equals it by convexity. This finishes the assertions.

## 8. Inputs and limits

* Note [M1](M1-Moving.md), §4 radial stress computation with $`R=C^{1/a}I`$ and unit intercept. Section 2 gives the direct verification.
* Note [U1](U1-StabilityAll.md), §3 annular affine subtraction and estimate (11), with the whole-space telescoping given in §3 above.

The source versions in §5 are Trudinger and Wang arXiv:math/0405541v1, Sheng, Trudinger and Wang author-hosted PDF, and Mooney arXiv:1806.09945v1. This is an analytic argument with literature inputs.

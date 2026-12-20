# Note T1. The leading term at a four-dimensional cube contact

## 1. Statement

Let $`M`$ maximize generalized affine surface area among **all** compact convex subsets of $`[-1,1]^4`$. Write $`\Omega=\Omega(M)=\int_{\partial M}\kappa^{1/5}\,dS`$. At the facet with outward normal $`n`$, write $`x\in n^\perp=\mathbb R^3`$ for the displacement from its center, $`z`$ for inward distance from the facet, and $`z=u(x)`$ for the facing boundary of $`M`$. Then
$$
 \boxed{\quad
 u(x)=C\,|x|^{9/2}(1+o(1)),\qquad
 C=\frac{2}{9}\left(\frac{32\pi}{7\Omega}\right)^{5/2}
                        \left(\frac72\right)^{1/2} .\quad}                \tag{T1}
$$
The error tends to zero uniformly in direction for each $`M`$. The dual formula in original coordinates is
$$
 h_M(n+p)=1+\frac79\left(\frac92 C\right)^{-2/7}
                          |p|^{9/7}(1+o(1)),\qquad p\in n^\perp.           \tag{T2}
$$
Also the affine area of the cap surface $`0\le z\le t`$, divided by $`t`$, tends to $`7\Omega/8`$. Thus any two global maximizers agree to leading order in every one of these charts. No uniqueness, numerical value of $`\Omega`$, estimate for the remainder or global rotational symmetry is asserted.

Inputs are Note [C1](C1-Contacts.md) for $`u\asymp |x|^{9/2}`$ and symmetries, Note [W1](W1-Separation.md) for the smooth positively curved free part and the weak equation, and a standard whole-space Monge–Ampère theorem. References are at the end. The section calculation is motivated by [OpenAI, The affine Bernstein theorem in dimensions three through nine, §§3–4](https://github.com/openai/math/blob/main/preprints/The-affine-Bernstein-theorem-in-dimensions-three-through-nine-September-24-2026/main.pdf#page=10). We derive the needed one-base-variable identity below. The cited tube inequality requires at least two base variables, and its complete-graph theorem does not apply at a singular contact.

## 2. Level support variables

Take $`t>0`$ sufficiently small. In $`x`$ coordinates let $`h(t,e)`$ be the support of $`\{u\le t\}`$ at $`e\in\mathbb S^2`$. These sections are strictly convex with smooth positively curved boundary by the inputs. The gradient of $`u`$ is nonzero off 0 since 0 alone minimizes the convex function. Put
$$
 x=h e+\nabla_e h,\quad J=-h_{tt},\quad R=\nabla_e^2h+h I,\quad
 a=(J/\det R)^{1/5},\quad f=\log(a/h).
$$
Here $`\nabla_e`$ is spherical and $`J>0,\ R>0`$. Indeed $`\nabla u=e/h_t,\ h_t>0`$. With $`A=D^2u`$, differentiation of $`u(x(t,e))=t`$ shows that the pullback of $`h_t A`$ is the block matrix $`\operatorname{diag}(J,R)`$. The Jacobian of $`x`$ is $`h_t\det R`$, so
$$
 \begin{split}
 F&=(\det A)^{1/5}=a/h_t,\qquad w=x\cdot\nabla u=h/h_t,\quad e^f=F/w,\\
 d\mathcal A&=F\,dx=J^{1/5}(\det R)^{4/5}\,dt\,de,\\
 d\mu&=e^{3f/2}d\mathcal A=h^{-3/2}\sqrt{J\det R}\,dt\,de .                \tag{T3}
 \end{split}
$$
Use the metric $`\operatorname{diag}(J,R)/h`$, equivalently $`A/w`$ in $`x`$ coordinates. For scalar functions write
$$
 D_t=\sqrt{h/J}\,\partial_t,\quad T_t=(h/J)\partial_{tt},\quad
 T_e=h R^{-1}:\nabla_e^2 .
$$
Use $`D_e`$ for angular differentials with squared norm and pairing given by $`hR^{-1}`$. Put $`p=D_t\log h,\ d=D_t f,\ q=D_t\log t,\ p_e=D_e\log h,\ d_e=D_e f`$. The scalar $`d`$ used within this calculation is a derivative.

Any smooth compactly supported perturbation in $`(t,e)`$ is admissible in both signs at small amplitude. Indeed $`h_t,J,R`$ stay positive on the compact support, and the level hypersurfaces are nested and unchanged beyond the support. Equivalently their swept graph is convex by the block identity and collar agreement, and the patch is away from the wall. Differentiating (T3), using $`J^{1/5}(\det R)^{4/5}/J=a^{-4}`$ and $`J^{1/5}(\det R)^{4/5}R^{-1}=a\operatorname{cof}R`$, gives
$$
 -\partial_{tt}(a^{-4})+4\operatorname{cof}R:(\nabla_e^2a+aI)=0 .
$$
Here the cofactor is divergence free by the Codazzi identity for $`R`$, or by $`\operatorname{cof}R=(\operatorname{tr}R)I-R`$ on the two-sphere. Substitute $`\log a=f+\log h`$, using $`T_t\log h=-1-p^2`$, $`T_e\log h=2-h\operatorname{tr}R^{-1}-|p_e|^2`$. This yields
$$
 1+T_tf+T_ef-p^2-4(p+d)^2+2\langle p_e,d_e\rangle+|d_e|^2=0 .               \tag{T4}
$$

## 3. A scale-invariant energy

Set
$$
 \theta=9/22,\qquad \widehat f=f+\tfrac23\log t,\qquad
 dW=e^{\theta\widehat f}d\mu,\qquad l=3/2+\theta=21/11 .
$$
For a smooth real cutoff $`\zeta(t)`$ compactly supported in the small positive height range, integrate by parts. With $`g`$ any smooth function on that strip,
$$
 \begin{split}
 \int \zeta^2 T_t g\,dW&=
 \int [\zeta^2(3p+(5/2-\theta)d-\tfrac23\theta q)
                     -2\zeta D_t\zeta]\,D_tg\,dW,\\
 \int\zeta^2 T_e g\,dW&=-\int\zeta^2
       \langle 2p_e+(5/2+\theta)d_e,D_e g\rangle\,dW .                     \tag{T5}
 \end{split}
$$
In fact the coordinate density of $`\mu`$ times $`h/J`$ is $`h^{-3}e^{-5f/2}`$, and times $`hR^{-1}`$ is $`(\operatorname{cof}R)h^2e^{5f/2}`$. These give (T5) with the added weight.

In each of the following three rows the integral of the left column times $`\zeta^2\,dW`$ equals the integral of the right column times $`2\zeta D_t\zeta\,dW`$. The rows follow respectively from $`T_t\log h=-1-p^2`$, $`T_t\log t=-q^2`$ and (T4).
$$
 \begin{array}{ll}
 1+4p^2+(5/2-\theta)pd-\tfrac23\theta p q & p\\
 (1-\tfrac23\theta)q^2+3pq+(5/2-\theta)dq & q\\
 -1+5p^2+5pd+l(d^2+|d_e|^2)+\tfrac23\theta d q & -d .
 \end{array}
$$
Add the first row, one third of the second, and the third. Write $`P=p-2q/9,\ Z=d+2q/3`$. Direct expansion gives
$$
 \begin{split}
 \int\zeta^2\mathcal E\,dW&=2\int\zeta D_t\zeta\,(p-d+q/3)\,dW,\\
 33\mathcal E&=297P^2+234 P Z+63 Z^2+63|d_e|^2 .                           \tag{T6}
 \end{split}
$$
The determinant $`297\cdot63-117^2=5022`$ is positive. Thus $`\mathcal E`$ controls $`P^2+|D\widehat f|^2`$ with the stated metric. The zero directions correspond to the intended powers.

## 4. Control at the ends of the cutoff

We claim a uniform bound, for each fixed body and all sufficiently small $`r>0`$,
$$
                         \int_{r<t<2r} q^2\,dW\le C_0 .                     \tag{T7}
$$
Normalize by $`v(y)=u(r^{2/9}y)/r`$, with new height $`t/r`$. The new $`h`$ equals $`r^{-2/9}h`$ at corresponding levels. The metric pulls back unchanged, $`F`$ changes by $`r^{-1/3}`$, $`w`$ by $`r^{-1}`$, $`f`$ by $`+(2/3)\log r`$, and $`d\mathcal A`$ by $`r^{-1}`$. Thus $`d\mu,dW,q,P,Z,|d_e|`$ are unchanged.

Use $`A,F,w`$ also for the normalized graph in its own coordinates. On any fixed compact annulus $`0<r_1\le |y|\le r_2<\infty`$, $`v\asymp |y|^{9/2}`$, $`|\nabla v|\le C`$ by local convexity bounds, and $`w\ge v\ge c>0`$. This applies to an annulus covering $`1\le v\le2`$. Uniformly on such annuli,
$$
 \int(\operatorname{tr}A+\operatorname{tr}\operatorname{cof}A+
            \det A+F\,\operatorname{tr}A^{-1})\,dy\le C .                   \tag{T8}
$$
For the first three terms use the Jacobian of $`y+\nabla v(y)`$, injective with bounded image. For the last term take $`Q=b_0+\epsilon |y|^2`$ strictly above $`v`$ on the chosen annulus, strictly below it near the boundary of a larger fixed ball. This is possible uniformly by the two-sided growth. Use $`\max(v,(1-\delta)v+\delta Q)`$ in this ball, unchanged outside. It is an inward graph replacement, so admissible in original coordinates for all small $`r`$ and $`0<\delta<1/2`$. Write $`E=\{v<Q\}`$. Maximality implies
$$
 \int_E [(\det(A+\tfrac{\delta}{1-\delta}2\epsilon I))^{1/5}-F]
      \le[(1-\delta)^{-3/5}-1]\int_E F .
$$
This follows by factoring $`(1-\delta)`$ in the Hessian on the selected open set. On the complement the a.e. Hessian equals the old one at density points. The last integral is bounded by the gradient image estimate and Hölder. Divide by $`\delta`$ and use Fatou. This proves (T8), also giving $`\int F^{-2/3}\le C`$ by the matrix arithmetic-geometric mean.

In the normalized annulus the measure $`dW`$ is comparable to $`F^{1+l}dy`$, and $`q^2=w|\nabla v|_{A^{-1}}^2/v^2\le C\operatorname{tr}A^{-1}`$. For $`F\le1`$ use the last term of (T8). For $`F\ge1`$ use $`1+l<5`$, so $`F^{1+l}\operatorname{tr}A^{-1}\le\operatorname{tr}\operatorname{cof}A`$. This proves (T7). No uniform curvature bound has yet been used on a changing domain.

Now take $`\zeta`$ equal to one on a long interval of log heights, vanishing outside it and two adjacent intervals of fixed length, with $`0\le\zeta\le1`$ and $`|D_t\zeta|\le Cq`$. In (T6), $`p-d+q/3=P-Z+(11/9)q`$. Young's inequality absorbs one half of the energy, leaving a bounded multiple of the integral of $`q^2`$ over the two end intervals only. By (T7), letting the lower end go to zero gives
$$
                 \int_{0<t<t_*} (P^2+|D\widehat f|^2)\,dW<\infty .           \tag{T9}
$$

## 5. All limiting graphs are homogeneous

Take any $`r_j\downarrow0`$ and normalized graphs $`v_j(y)=u(r_j^{2/9}y)/r_j`$. After extraction, convexity and the two-sided growth give local uniform convergence on $`\mathbb R^3`$ to $`v\asymp |y|^{9/2}`$. On each fixed compact annulus the energy in (T9) tends to zero for $`v_j`$, since the quantities are preserved and the original height ranges shrink into the integrable tail. Write $`w_j,F_j,A_j`$ for the corresponding data. In these coordinates
$$
 P_j^2=w_j|\nabla v_j|_{A_j^{-1}}^2
             \left(\frac1{w_j}-\frac2{9v_j}\right)^2 .
$$
This follows from $`h_t/h=1/w_j`$ and $`q^2=w_j|\nabla v_j|_{A_j^{-1}}^2/v_j^2`$. Both $`w_j`$ and $`v_j`$ are bounded above and below by positive constants there, and $`|\nabla v_j|\ge c>0`$. By (T8), the sets where $`F_j`$ is smaller than $`\epsilon`$ or $`\operatorname{tr}A_j>1/\epsilon`$ have vanishingly small volume as $`\epsilon\downarrow0`$, uniformly in $`j`$. Elsewhere $`dW_j/dy`$ and $`w_j|\nabla v_j|_{A_j^{-1}}^2`$ are bounded below for fixed $`\epsilon`$. Thus $`w_j-(9/2)v_j\to0`$ in measure. Gradients converge at differentiability points of the limit by convexity. Hence $`y\cdot\nabla v=(9/2)v`$ a.e. Local Lipschitz continuity on rays, Fubini and then continuity give positive homogeneity of degree $`a_0=9/2`$ on the entire space.

The other energy term yields
$$
   \Phi_j=\exp((1+l)\widehat f_j/2)
          =\left(\frac{F_j v_j^{2/3}}{w_j}\right)^{(1+l)/2},
       \qquad
                  \int|\nabla\Phi_j|\,dy\ \longrightarrow 0
$$
on every fixed annulus. Indeed the integral of
$`\nabla\Phi_j^T A_j^{-1}\nabla\Phi_j`$ tends to zero by (T9), since $`v_j,w_j`$ stay in fixed positive ranges and $`|D\widehat f_j|^2=w_j|\nabla\widehat f_j|_{A_j^{-1}}^2`$. Use Cauchy–Schwarz and $`\int\operatorname{tr}A_j\le C`$. The functions $`\Phi_j`$ have bounded $`L^1`$ norm by (T8) and $`(1+l)/2<5`$. Poincaré on connected annuli and a diagonal subsequence imply convergence in $`L^1`$ on each to a common constant. It is positive by the uniform inverse moment of $`F_j`$. Thus for some $`b_0>0`$
$$
                     F_j\to b_0 v^{1/3}\quad\text{in measure}              \tag{T10}
$$
on compact annuli. This alone would not ensure convergence of the full Monge–Ampère measures.

## 6. Identifying the determinant including singular parts

Every point $`y_0\ne0`$ of the limit has an affine supporting function $`\ell`$ whose full contact set is compact and disjoint from 0. In fact every subgradient has dot product $`a_0 v(y_0)`$ with $`y_0`$ by homogeneity, so $`\ell(0)=(1-a_0)v(y_0)<0`$, and growth is superlinear. Choose a small $`c_0>0`$ so $`\{v-\ell\le 2c_0\}`$ is compactly contained in a punctured ball. By convexity and uniform convergence this gives an enclosing fixed annulus for the corresponding sections $`v_j-\ell<c_0`$ for large $`j`$. Indeed positivity of $`v_j-\ell-c_0`$ on the outer sphere and an interior negative value prevent continuation outside, and it is also positive on a fixed ball around 0. On them $`v_j`$ are smooth strictly convex affine maximal graphs with bounded gradients. Thus $`\det A_j`$ is bounded on a fixed neighborhood of $`y_0`$.

For clarity the last smooth estimate is the following local maximum principle, as in STW Lemma 2.2 and Trudinger–Wang (2026) Lemma 2.3. Write $`U=v_j-\ell-c_0<0`$, $`A=D^2 U`$, $`Z=\frac15\log\det A`$, and $`\mathcal L=A^{-1}:D^2`$. Then $`\mathcal L Z=4|\nabla Z|_{A^{-1}}^2`$ since $`e^{-4Z}`$ satisfies the free equation. At an interior maximum of
$$
                         Z+\log(-U)+\epsilon|\nabla U|^2
$$
one has $`\nabla U/U=-\nabla Z-2\epsilon A\nabla U`$, and
$$
 0\ge4|\nabla Z|_{A^{-1}}^2+3/U-|\nabla U/U|_{A^{-1}}^2
            +2\epsilon\operatorname{tr}A+10\epsilon\nabla U\cdot\nabla Z .
$$
The maximum is interior since the whole closed section is smooth for each $`j`$. Bound the subtracted norm by $`2|\nabla Z|_{A^{-1}}^2+8\epsilon^2|\nabla U|_A^2`$, and the cross term below by $`-|\nabla Z|_{A^{-1}}^2-25\epsilon^2|\nabla U|_A^2`$. With $`\epsilon>0`$ small using the uniform gradient bound, $`(-U)\operatorname{tr}A\le3/\epsilon`$ at that maximum. As $`3/5<1`$ and $`|U|`$ is bounded, this bounds the maximum and hence the determinant wherever $`-U`$ is bounded below. This proves the claimed local uniform estimate.

A finite cover, (T10), and weak continuity of Monge–Ampère measures therefore give
$$
              {\rm MA}[v]=b_0^5 v^{5/3}\,dy\qquad\text{off }0 .             \tag{T11}
$$
There is no mass at 0 since $`\partial v(0)=\{0\}`$. Put $`z=v^\lambda`$ with $`\lambda=2/a_0=4/9`$. It is convex, being the square of the gauge of $`\{v\le1\}`$. At positive second-order points Euler's identity gives $`D^2v\, y=(a_0-1)\nabla v`$ by differentiating homogeneity. Thus the rank-one determinant formula gives
$$
 \det D^2 z
 =\lambda^3 v^{3(\lambda-1)}\det D^2v
                   \left(1+(\lambda-1)\frac{a_0}{a_0-1}\right)
 =\lambda^3 b_0^5/(a_0-1)
$$
a.e. Here $`D^2 v`$ is invertible a.e. off 0 by (T11).

There is no singular measure hidden in this new identity. At $`y\ne0`$, the directional derivative formula gives $`\partial z(y)=\lambda v(y)^{\lambda-1}\partial v(y)`$. If $`p\in\partial v(y)`$, the Legendre conjugate satisfies $`v^*(p)=(a_0-1)v(y)>0`$. The whole subgradient image of any null set off 0 for $`z`$ is therefore obtained from that for $`v`$ by the locally Lipschitz map $`p\mapsto\lambda(v^*(p)/(a_0-1))^{\lambda-1}p`$ away from 0. The image is null by (T11). At 0 the only subgradient is 0.

By [Caffarelli's entire-solution theorem, as stated by Caffarelli and Li, Theorem 1.1](https://sites.math.rutgers.edu/~yyli/2001d.pdf#page=2), after scaling the positive constant determinant to one, $`z`$ is quadratic. Indeed an Alexandrov solution with constant positive density is a viscosity solution by convex comparison. For example an upper touching convex test with determinant too small can be increased by a small strictly convex quadratic centered at the touching point and lowered by a smaller constant on a small ball. It remains above on the boundary and falls below at the center, contradicting comparison. The lower test uses the opposite signs and stays convex because its putative determinant is too large. Homogeneity and invariance under the signed tangential permutations now give
$$
                              v(y)=C|y|^{9/2}
$$
for a positive constant $`C`$ still allowed to depend on the subsequence.

## 7. The coefficient from contact pressure

We need to pass the stress to the limit only on annuli. Write
$$
 g(p)=h_M(n+p)-1,\qquad
 g_j(p)=r_j^{-1}g(r_j^{7/9}p).
$$
On each fixed compact set of slopes for large $`j`$, $`g_j`$ is the Legendre transform of $`v_j`$ in the expanding graph patch. Indeed for the unscaled slopes the unique original contact forces maximizing points into the patch. In the scaled variables the growth bounds confine those points to a fixed ball. Thus $`g_j`$ converge locally uniformly to $`g_0=v^*`$. Set $`B_j=D^2g_j`$ and
$$
             T_j=(\det B_j)^{-1/5}\operatorname{cof}B_j.
$$
By Note [W1](W1-Separation.md), for test functions compactly supported in the chart,
$$
                 \int T_j:D^2\psi\,dp=\frac{3\Omega}{8}\psi(0).             \tag{T12}
$$
Indeed $`B_j`$ carries the factor $`r_j^{5/9}`$, giving $`T_j`$ the factor $`r_j^{7/9}`$, exactly the length scale of the normal chart.

We detail the convergence needed in (T12). On compact annuli, $`A_j\to A_0=D^2 v`$ in measure. To see this, integrate
$$
 \operatorname{tr}(A_0^{-1}A_j)-3(\det A_j/\det A_0)^{1/3}\ge0
$$
against nonnegative smooth cutoffs. The first term converges weakly by distributional Hessian convergence and the second in $`L^1_{\rm loc}`$ by (T10)–(T11) and the uniform determinant bound. The difference tends to zero in measure. Where the determinant ratio tends to one, convergence to equality in arithmetic-geometric means forces all three eigenvalues of $`A_0^{-1/2}A_j A_0^{-1/2}`$ to tend to one. The assertion follows by subsequences.

For a fixed compact slope annulus, the inverse points $`y_j=\nabla g_j(p)`$ converge uniformly to $`\nabla g_0(p)`$ by convexity and smoothness of the limit there. They lie on a common compact annulus away from 0. The image under $`\nabla v_j`$ of each exceptional set in this latter annulus has measure bounded by a fixed constant times its original measure by the determinant bound. Thus $`B_j=A_j(y_j)^{-1}\to B_0=D^2 g_0`$ in measure, and $`(\det B_j)^{-1/5}=F_j(y_j)`$ is uniformly bounded. Furthermore the nonnegative $`\operatorname{tr}\operatorname{cof}B_j`$ converge weakly as measures on annuli to the corresponding smooth trace. This follows by extracting the linear coefficient in the determinant polynomials for $`g_j+\sigma |p|^2/2`$ by interpolation at four fixed $`\sigma\ge0`$, using weak continuity of Monge–Ampère measures. Hence on each closed annulus with spherical boundaries, their integrals converge as well. Convergence of the nonnegative traces in measure and of their integrals implies $`L^1`$ convergence. Domination by the traces then gives $`T_j\to T_0`$ in $`L^1`$ there.

Use a radial test in (T12) equal to one near 0 and zero outside a fixed ball. Its Hessian is supported in an annulus. With $`q_0=9/7`$ and $`g_0(p)=K|p|^{q_0}`$ one has $`K q_0=(a_0 C)^{-2/7}`$. The radial eigenvalue of $`T_0`$ is $`L/|p|`$ and each tangential eigenvalue is $`(q_0-1)L/|p|`$, where $`L=(K q_0)^{7/5}(q_0-1)^{-1/5}`$. Integration of the radial test gives
$$
        3\Omega/8=4\pi(1-2(q_0-1))L
                 =\frac{12\pi}{7}(a_0 C)^{-2/5}(7/2)^{1/5}.                \tag{T13}
$$
This fixes $`C`$ as in (T1), independently of the extracted sequence. Local uniform convergence for all scales follows by compactness, proving (T1) and (T2).

Finally the normalized unit cap area equals the original cap area divided by $`r_j`$. The functions $`F_j`$ are uniformly bounded in $`L^5`$ on fixed balls by the gradient image estimate, and converge in measure off 0 by (T10)–(T11) to $`(\det D^2v)^{1/5}`$. Together with sublevel convergence away from a null boundary, the normalized cap areas tend to
$$
 \int_{\{v\le 1\}}(\det D^2v)^{1/5}\,dy
           =4\pi(a_0 C)^{-2/5}(7/2)^{1/5}=7\Omega/8 .
$$
This completes the proof.

## 8. Provenance and checks

* Note [C1](C1-Contacts.md), (1)–(2), and Note [W1](W1-Separation.md), statements 1 and 3. Use their scopes for the 4D cube. The C11 interpretation is that the two supporting planes are distinct and the corresponding faces may coincide.
* [OpenAI affine Bernstein preprint](https://github.com/openai/math/blob/main/preprints/The-affine-Bernstein-theorem-in-dimensions-three-through-nine-September-24-2026/main.pdf#page=10). The level coordinates, invariant measure, stationarity and weighted integration in (T3)–(T5) adapt §§4.1–4.3. We use a single base direction, weight by $`e^{(9/22)\widehat f}`$, and also integrate the log-height equation to obtain (T6). The source is important prior work for attribution.
* [Sheng–Trudinger–Wang, Lemma 2.2](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=5), and [Trudinger–Wang, Lemma 2.3](https://arxiv.org/pdf/2610.09385#page=12), motivate the smooth estimate. Its required form is proved in §6. The external entire-solution theorem is [Caffarelli–Li, p. 550](https://sites.math.rutgers.edu/~yyli/2001d.pdf#page=2). The conventional weak continuity, density and comparison facts for Alexandrov measures use ordinary Lebesgue measure of subgradient images.
* Reproduction checks include substituting $`h=\text{constant}\cdot t^{2/9}`$ in (T6), factoring the quadratic form, splitting the two ranges $`F\le1,F\ge1`$ in (T7), and checking the flux on a compactly supported test constant near the pole. Merely knowing the two powers from Note [C1](C1-Contacts.md) gives neither homogeneity of tangent limits nor convergence of cofactor stresses. This is a written argument with no claim of formal certification.

# Note Lat-R2. Free points of enclosed affine-area maximizers in arbitrary dimension

## 1. Statements

Let $`d=m+1\ge3`$, $`\theta=1/(m+2)`$, $`r=1-\theta`$, $`\gamma=1-m\theta`$. Let $`M`$ maximize
$$
             \Omega(N)=\int_{\partial N}\kappa_N^\theta\,d\mathcal H^m
$$
over compact convex subsets of a convex body $`K\subset\mathbb R^d`$, using generalized curvature a.e. and zero area for sets with empty interior. The maximum is positive by an inscribed ball. Call a point of $`\partial M`$ free if it belongs to $`{\rm int}\,K`$.

* **R6.** Write $`\phi(y)=P_M(y,1)`$ where $`P_M`$ is the gauge relative to an interior origin, in orthonormal coordinates. On each compact subset of $`\mathbb R^m`$ the **full** Monge–Ampère measure of $`\phi`$ is bounded above by a finite constant times Lebesgue measure. There is a simultaneous smooth approximation on the patch with the equation and signs in §4.
* **R7.** At $`X\in\partial M`$ suppose the union of **all** exposed faces containing $`X`$ consists of free points. Then near $`X`$, $`\partial M`$ is real analytic with positive definite second form. In particular this holds without assuming a unique normal at $`X`$.
* **R8.** Suppose a supporting plane to $`K`$ at $`X\in\partial M\cap\partial K`$ has inward height at least $`c|Y-X|^p`$ for $`Y\in K`$ close to $`X`$, where $`c>0`$ and $`1<p<2+1/(m-1)`$. Then $`M`$ has a unique normal at $`X`$ and the supporting face is a singleton. For $`p=2`$ it has two-sided quadratic separation there in a normal gauge chart. If every contact has such a plane, $`M`$ is strictly convex, $`C^1`$, and real analytic with positive curvature on its whole free part. In this case its support function $`h_M`$ is real analytic wherever $`h_M<h_K`$. This includes all smooth positively curved walls.

The last case addresses the interior regularity issue in [Sheng, Trudinger and Wang, *Enclosed convex hypersurfaces with maximal affine area*, §4, Remark (2), pp. 14–15](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=14). Their §3 treats contacts of uniformly convex walls. A free point of a general wall can a priori share an exposed face with a contact. No assertion covering all such points is needed here.

## 2. Chart and smooth system

We use the chart geometry in Note [Lat-B1](Lat-B1-Caps.md) §6. With $`h(y)=P_K(y,1)`$ we have $`\phi\ge h>0`$. The surface point is $`(y,1)/\phi(y)`$ and the area density is
$$
             \phi^{-m}(\det D^2_{\rm ae}\phi)^\theta .                     \tag{6}
$$
Indeed the conormal $`N=(\nabla\phi,\phi-y\cdot\nabla\phi)`$ gives surface element $`|N|\phi^{-m-1}`$ and second form $`D^2\phi/(\phi|N|)`$ at second-order points. The Hessian is positive definite a.e. For completeness, increasing the whole gauge by $`t|\cdot|`$ is feasible. On the two hemisphere charts the value factor loses at most a uniform relative $`O(t)`$. On any bounded subchart where the original Hessian is singular the determinant power gains at least $`ct^{m\theta}`$, by the positive definite Hessian of $`|(y,1)|`$ there. As $`m\theta<1`$, a singular set of positive Lebesgue measure is impossible. The equator is null under radial parametrization. Any convex replacement of $`\phi`$ on a bounded patch, unchanged in a collar and at least $`h`$, gives a permissible body by positive homogeneous extension. On the positive half-space the extension is a convex perspective, near the equator it is unchanged, and convexity on lines through zero follows from positivity. We may thus compare by (6).

Choose $`D_0=B_R\subset\mathbb R^m`$ large enough for the patch of interest to lie in $`{\rm int}\,E`$, $`E=\overline B_{R/2}`$. Put $`\rho(y)=|y|^2-R^2`$, take a constant $`l>\max_{\overline D_0}\phi`$, and put
$$
                   v=\max\{\phi,l+A\rho\}.
$$
Fix $`A`$ large enough that $`v=\phi`$ on $`B_{3R/4}`$. It equals the quadratic near the boundary and $`v\le l`$. Choose smooth approximations $`v_j,h_j`$, $`j\to\infty`$, uniformly Lipschitz and within $`o(j^{-2})`$ in sup norm on $`\overline D_0`$, for example by mollifying extensions. Write
$$
 L_j(y,s)=v_j^{-m/\gamma}-(m/\gamma)v_j^{-m/\gamma-1}(s-v_j).
$$
Choose small $`c,\delta>0`$ so that $`L_j\ge2c`$ whenever $`s\le v+2\delta`$, for large $`j`$. Choose a smooth nondecreasing $`\chi\ge c`$ equal to the identity above $`2c`$ and constant below $`c`$. Let $`b`$ be smooth nonnegative with zero set $`E`$, and $`\zeta`$ smooth convex nondecreasing, zero on $`(-\infty,0]`$ and strictly positive on $`(0,\infty)`$, for instance by twice integrating $`1_{t>0}\exp(-1/t)`$ from zero. For $`0\le t\le1`$ set
$$
\begin{split}
 a(y,s)&=[1-t+t\chi(L_j(y,s))]^\gamma,\\
 P(y,s)&=b(y)(s-v_j)^2+\zeta(s-v_j-\delta)+\zeta(h_j-s),\\
 \lambda&=-a_s/(\theta a),\qquad F=tjP_s/\theta .
\end{split}                                                               \tag{7}
$$
Dependence on $`t,j`$ is suppressed. Uniformly for $`s\le l`$,
$$
 a\ge c'>0,\quad\lambda\ge0,\quad
 a+(1+|s|)|a_s|\le C(1+|s|)^\gamma,\qquad j\int_{D_0} P(y,v)=o(1).
$$
For the derivative bound at negative infinity use $`L_j\asymp1+|s|`$ and $`tL_j\le1-t+tL_j`$ there. First derivatives of $`a`$ are uniformly bounded on bounded value intervals.

For each fixed large $`j`$, at $`t=1`$ we will obtain a smooth strictly convex $`u=u_j`$ with $`H=D^2u>0,\ D=\det H,\ W=a(y,u)D^{-r}`$, solving
$$
  (\operatorname{cof}H):D^2W=\lambda D W+F,\qquad
                  u=l,\quad W=1\quad\text{on }\partial D_0.                 \tag{8}
$$
Here and below the equation holds in $`D_0`$, coefficients evaluated at $`(y,u)`$. We prove solvability because the value factor and obstacle change the unweighted second boundary problem.

## 3. Existence and bounds

For any smooth solution of (8), $`u\le l`$. Let $`\nu`$ be the outer normal and $`k_0=R^{1-m}`$ the Gauss curvature of the boundary. The outward derivative $`u_\nu\ge0`$, and $`\nu^T\operatorname{cof}(H)\nu=k_0u_\nu^{m-1}`$ by twice tangentially differentiating the constant boundary data. Divergence of the cofactors vanishes, whence
$$
 \int D=\frac1m\int_{\partial D_0} k_0u_\nu^m .
$$
Unless marked otherwise, integrals are over $`D_0`$. Integrate twice against $`v-u`$ to obtain
$$
\begin{split}
0={}&\int\left[(a_sD^\theta-tjP_s)(v-u)-m\theta aD^\theta\right]
 +\theta\int W\operatorname{cof}(H):dD^2v\\
 &+\theta\int_{\partial D_0}k_0u_\nu^{m-1}(u_\nu-v_\nu).
\end{split}                                                               \tag{9}
$$
Here $`D^2v`$ is the distributional positive semidefinite matrix measure. The identity follows by distributional integration in the interior and ordinary integration in the smooth collar. The trace integral is nonnegative. By Young's inequality the last term is at least $`c_1\int D-C_1`$, since $`v_\nu=2AR`$. Convexity gives $`P_s(y,u)(u-v)\ge P(y,u)-P(y,v)`$. Thus with $`I=\int D`$, the Aleksandrov maximum principle and Hölder's inequality give
$$
 \|u\|_\infty\le C(1+I^{1/m}),\qquad
 c_1 I+tj\int P(y,u)\le C(1+I^{\gamma/m+\theta})=C(1+I^{1/m}).
                                                                            \tag{10}
$$
As $`m\ge2`$ this bounds both left terms uniformly in $`t,j`$. The same maximum principle gives $`0\le l-u(y)\le C\,{\rm dist}(y,\partial D_0)^{1/m}`$. Hence such solutions form a precompact family in uniform norm, by interior convexity.

For the rest of the existence step constants may depend on $`j`$, uniformly in $`t`$. Now $`F`$ and $`\lambda`$ are bounded. The linear Aleksandrov–Bakelman–Pucci estimate for $`W-1`$, using $`\lambda DW\ge0`$, gives
$$
        \sup W\le 1+C(\sup W)^{(m-1)/(mr)}
$$
since $`\det(\operatorname{cof}H)=D^{m-1}`$ and $`a\ge c'`$. The exponent is less than one, so $`D\ge c_j>0`$. The barrier $`1+C\rho`$ is below $`W`$ for $`C`$ sufficiently large. Indeed its cofactor trace is at least $`2CmD^{(m-1)/m}`$, whereas the right side of (8) is at most $`C_j(1+D^\theta)`$ and $`\theta<(m-1)/m`$. Thus $`W\ge1/2`$ and $`D`$ is bounded above on a fixed collar. There $`l+C'\rho\le u`$ for $`C'`$ large, by determinant comparison and the uniform lower bound on $`u`$ at the inner edge. The resulting boundary slope bound gives a global gradient bound by convexity along lines.

Put $`Z=-\log W,\ G=\nabla_y[\log a(y,u(y))]`$ (total derivative), $`\mathcal L=H^{-1}:D^2`$. We have
$$
 \mathcal L Z=|\nabla Z|^2_{H^{-1}}-\lambda-F/(DW),\qquad
 \nabla\log D=(G+\nabla Z)/r .                                               \tag{11}
$$
Here $`|w|^2_B=w^TBw`$. The terms $`G,\lambda,F/(DW)`$ are bounded since $`DW=aD^\theta`$. At an interior maximum of $`Z+\epsilon|\nabla u|^2`$ use $`\nabla Z=-2\epsilon H\nabla u`$ and
$$
 \mathcal L|\nabla u|^2=2\operatorname{tr}H+2\nabla u\cdot\nabla\log D .
$$
This gives $`0\ge 2\epsilon\operatorname{tr}H-4\epsilon^2(\theta/r)|\nabla u|^2_H-C_j`$ for $`0<\epsilon<1`$. With $`\epsilon`$ small we bound the trace at the maximum, hence the maximum itself. A boundary maximum is already bounded. This proves $`D\le C_j`$, $`W\ge c_j>0`$.

For clarity the analytic existence argument uses the following precise regularity inputs.

* [De Philippis and Figalli, Theorem 2.9](https://people.math.ethz.ch/~afigalli/lecture-notes-pdf/The-Monge-Ampere-equation-and-its-link-to-optimal-transportation.pdf) and comparison give the convex Dirichlet solution with constant boundary data and positive continuous determinant. [Trudinger and Wang, *Boundary regularity*, Theorem 1.1](https://arxiv.org/pdf/math/0509342v1) gives a global $`C^{2,\alpha}`$ estimate for positive $`C^\alpha`$ determinant bounded away from zero, $`0<\alpha<1`$, on our ball with constant data.
* At a fixed point [Le, Theorem 1.4 and proof, pp. 8–11](https://arxiv.org/pdf/1202.2191v1) gives a global $`C^\eta`$ bound on $`W`$ for some $`\eta>0`$. Indeed $`u`$ has bounded Lipschitz norm, constant boundary value and two-sided determinant bounds, the cofactor equation has bounded source and constant boundary value, and the domain is a fixed ball. In particular the required boundary separation for $`u`$ is uniform, also by comparison with two quadratics using those determinant bounds.
* Now $`D=(a/W)^{1/r}`$ has a $`C^\eta`$ bound, decreasing $`\eta`$ if necessary. The first input bounds $`u`$ in $`C^{2,\eta}`$, hence gives uniformly elliptic cofactor matrices with $`C^\eta`$ bound. Global linear Schauder estimates in (8) bound $`W`$ in $`C^{2,\eta}`$.

Specifically use Leray–Schauder degree on pairs in $`C^{1/2}(\overline D_0)^2`$. For input $`(w,V)`$, solve successively
$$
 \det D^2\tilde u=(a(y,w)/V)^{1/r}=\tilde D,\qquad
 (\operatorname{cof}D^2\tilde u):D^2\tilde W
   -\lambda(y,w)\tilde D\tilde W=F(y,w)
$$
with the stated boundary values. Use an open norm ball of large radius intersected with $`\min V>c_j'`$ for sufficiently small $`c_j'>0`$. On its closure the first input and linear Schauder theory give uniform $`C^{2,1/2}`$ bounds for both outputs for fixed $`j`$ and fixed radius and cutoff. The coefficients in (7) are smooth on all bounded ranges and $`\lambda\ge0`$. Thus this is a compact continuous homotopy, with continuity also following by subsequences and uniqueness. Fixed points bootstrap to smoothness by ordinary uniformly elliptic Dirichlet regularity (differentiate tangentially at the boundary, solve for remaining normal derivatives from the equation). They satisfy all previous bounds, so one may choose the radius and cutoff to exclude boundary fixed points. At $`t=0`$ the second output is $`1`$, and one can replace the first input denominator $`V`$ continuously by $`1`$ using their convex combinations. All fixed points in this last homotopy have $`V=1`$ and the unique constant-determinant solution, hence the degree is one. This proves existence at $`t=1`$.

## 4. Convergence of the approximations

Take $`t=1`$, $`j\to\infty`$, and any uniformly convergent subsequence $`u_j\to w`$. By (10), $`w=v`$ off $`E`$, $`h\le w\le v+\delta`$. Consequently for large $`j`$, along the entire value segments from $`u_j`$ to $`v`$ the weight is $`L_j^\gamma`$. On this range
$$
               (s,B)\longmapsto G_j(y,s,B)=L_j(y,s)^\gamma(\det B)^\theta
$$
is jointly concave for $`B\ge0`$. This follows by composing the concave increasing weighted geometric mean of exponents $`\gamma,m\theta`$ with $`L_j`$ and $`(\det B)^{1/m}`$. No concavity of the extended weight outside this range is used.

Apply the pointwise tangent inequality at $`(u_j,D^2u_j)`$ to $`(v,D^2_{\rm ae}v)`$ and subtract $`jP`$. The integrated linear bound is at most the corresponding full-measure expression in (9), because the singular Hessian of $`v`$ contributes nonnegatively. Using the boundary term in (9) and the tangent inequality for $`x^m`$ at $`u_{j,\nu}\ge0`$ gives
$$
 \int \big[G_j(y,u_j,D^2u_j)-jP(y,u_j)\big]-\theta\int\det D^2u_j
 \ \ge\
 \int \big[G_j(y,v,D^2_{\rm ae}v)-jP(y,v)\big]-\theta Q ,
 \quad Q=\frac1m\int_{\partial D_0}k_0(2AR)^m.                             \tag{12}
$$
Local weak continuity of Monge–Ampère measures gives $`\liminf_j\int\det D^2u_j\ge{\rm MA}[w](D_0)=Q`$. In fact $`w=l+A\rho`$ in a boundary collar, so its subgradient image contains the open ball of radius $`2AR`$ and is contained in the closed ball of that radius. For the first inclusion minimize $`w-p\cdot y`$, which cannot attain a minimum on the boundary if $`|p|<2AR`$. For the second, compare directional derivatives along a ray in the direction of a given nonzero subgradient up to the boundary.

Writing $`L`$ for the limit of $`L_j`$, upper semicontinuity of the area integral gives
$$
       \int L(y,w)^\gamma(\det D^2_{\rm ae}w)^\theta
                  \ \ge\ \int v^{-m}(\det D^2_{\rm ae}v)^\theta.          \tag{13}
$$
Here is the measure argument. For a nonnegative continuous compactly supported weight $`\psi`$, the integral of $`\psi`$ times the $`\theta`$-power of the Lebesgue density of a measure $`\mu`$ equals
$$
 \inf_{g>0\ {\rm continuous}}\
      \theta\int\psi g\,d\mu+(1-\theta)\int\psi g^{-\theta/(1-\theta)}\,dy .
$$
Minimize pointwise relative to $`dy+\mu`$ first with $`1/N\le g\le N`$, approximate measurably chosen bounded minimizers by continuous functions in $`L^1(dy+\mu)`$ on the support, then send $`N\to\infty`$. Use this formula with local weak convergence, identifying the density by [Trudinger and Wang, *The affine Plateau problem*, Lemma 2.1](https://arxiv.org/pdf/math/0405541v1). The weights on the left of (12) converge uniformly, and a collar of volume $`b_0`$ costs $`O(b_0^{1-\theta})`$ by Hölder and (10). The right area converges by uniform convergence of its weights. Dropping the nonpositive penalty on the left and using $`j\int P(y,v)=o(1)`$ on the right proves (13).

On $`B_{3R/4}`$, $`v=\phi`$, and $`w`$ agrees with it outside $`E`$. Patch $`(w+v)/2`$ there into the original gauge. This is feasible by the obstacle and §2. By joint concavity and (13) its integral with the limit tangent weight on the patch is at least the old area. But for $`s>0`$ in the affine range,
$$
                     L(y,s)^\gamma\le s^{-m}
$$
with equality only at $`s=v(y)`$, by strict convexity of $`s^{-m/\gamma}`$. The midpoint has positive definite a.e. Hessian on the patch by §2. Any open difference between $`w`$ and $`v`$ would therefore strictly improve the true area, impossible. This proves $`w=v`$, and thus the full sequence converges uniformly.

On compact subsets of $`{\rm int}\,E`$ the functions $`u_j\to\phi`$ have uniformly bounded gradients. In (8) the quantities $`G,\lambda`$ of (11) are uniformly bounded there. Since $`u_j\le v_j+\delta/2`$ eventually, $`F\le0`$ on $`{\rm int}\,E`$, and $`F=0`$ eventually on every compact subset with $`\phi>h`$. This is the simultaneous approximation asserted in R6.

## 5. Section estimates

Set $`q=m+1=r/\theta`$. On a negative section $`U=u_j-\ell<0`$, $`\ell`$ affine, with closure in $`{\rm int}\,E`$, suppose $`|U|,|\nabla U|,|G|,\lambda`$ are bounded uniformly. Then
$$
                           D^r(-U)^q\le C .                               \tag{14}
$$
Indeed at the interior maximum of $`Z+q\log(-U)+\epsilon|\nabla U|^2`$, writing $`g=\nabla U`$, one has $`\nabla Z=-qg/U-2\epsilon Hg`$. With $`F\le0`$, (11) yields
$$
\begin{split}
0\ge{}&q(q-1)|g|^2_{H^{-1}}/U^2+qm/U
 +\epsilon q(4-2/r)|g|^2/U\\
 &+2\epsilon\operatorname{tr}H-4\epsilon^2(\theta/r)|g|_H^2
             +(2\epsilon/r)g\cdot G-\lambda .
\end{split}
$$
Choose $`\epsilon>0`$ small using the gradient bound. This gives $`(-U)\operatorname{tr}H\le C`$ at the maximum. Use $`q\ge mr`$, bounded $`-U`$ and $`a\asymp1`$ to bound the maximum and obtain (14).

At any prescribed $`y_0`$ choose a subgradient of $`\phi`$. Its supporting affine function is induced by a support of $`M`$, but its equality set in this chart could be unbounded. For R6 choose the chart first at a physical point $`X`$ with vertical direction along any supporting normal there. Then all points of that physical face have the same strictly positive vertical coordinate. The induced affine support is a positive constant, and the set of chart contacts with it is compact because $`\phi`$ grows at least linearly at infinity. Choose $`R`$ so large and a fixed positive section height so small that the closure of the section stays in $`{\rm int}\,E`$, also for $`u_j`$ for all large $`j`$. Now (14) bounds $`D`$ in a neighborhood of the chart point. Passing to the limit bounds the full Monge–Ampère measure there.

To transfer this conclusion to other charts at the same physical point, use the polar body $`M^\circ`$. In a chart $`\phi`$ is the support of $`M^\circ`$ evaluated at $`(y,1)`$. Its subgradient image of a set of parameters is the horizontal projection of the union of exposed polar faces in the corresponding directions. Indeed the full polar maximizing vectors are $`(p,\phi(y)-p\cdot y)`$ with $`p\in\partial\phi(y)`$, by the supporting inequality and homogeneity. Locally these vectors lie on the upper boundary of $`M^\circ`$ in the chart, with a supporting normal of uniformly positive vertical component. For two such vectors the two support inequalities give a uniform Lipschitz bound on their vertical difference in terms of horizontal difference, since $`y`$ stays bounded. Thus their projection onto any other chart hyperplane costs at most a fixed factor in $`m`$-dimensional outer measure, by Lipschitz continuity. The parameter change itself is a smooth central projection locally, with smooth inverse. This transfers the full measure upper bound. A finite cover proves R6.

For the other estimate let $`u_j^*(p)=\max_{y\in\overline D_0}(p\cdot y-u_j(y))`$. In an open slope region where all optimizing points stay inside a compact free subset of $`{\rm int}\,E`$, the maximizer $`y=\nabla u_j^*(p)`$ is unique, $`B=D^2u_j^*(p)=H^{-1}`$, and $`F=0`$ for large $`j`$. Put $`z(p)=\log W(y)`$, $`\mathcal L_*=B^{-1}:D^2_p`$. We have
$$
 \mathcal L_* z=\lambda+\frac{\theta}{r}|\nabla z|^2_{B^{-1}}
                  -\frac{\nabla z\cdot G}{r},\qquad
 \nabla_p\log\det B=\frac{\nabla z-BG}{r}.                                 \tag{15}
$$
Indeed tracing the composition $`z(\nabla u_j)`$ by $`\mathcal L`$ gives $`\mathcal L_*z+\nabla z\cdot\nabla_y\log D`$, and $`\nabla_y\log D=(G-H\nabla z)/r`$. Use (11) and $`F=0`$.

For a dual negative section $`U=u_j^*-\ell`$ compactly in this slope region with $`U,\nabla U`$ bounded, maximize $`z+q\log(-U)+\epsilon|\nabla U|^2`$. At the maximum, writing $`g=\nabla U`$ we have $`\nabla z=-qg/U-2\epsilon Bg`$. Now (15) gives
$$
\begin{split}
0\ge{}&q(q\theta/r-1)|g|^2_{B^{-1}}/U^2+qm/U
       +\epsilon q(4\theta-2)|g|^2/(rU)\\
 &+2\epsilon\operatorname{tr}B-4\epsilon^2|g|_B^2
              +qg\cdot G/(rU)+\lambda .
\end{split}
$$
In particular the two terms in $`g\cdot BG`$ cancel, and the first coefficient is zero. Again $`(-U)\operatorname{tr}B\le C`$ there, and $`W=a(\det B)^r`$. Thus
$$
                           (\det B)^r(-U)^q\le C .                         \tag{16}
$$
The dual argument uses no second derivatives of the value weight.

## 6. The whole union of faces

Let $`X`$ satisfy R7 and write $`T`$ for the union there. It is compact by closedness of the normal graph. It can be seen in one gauge chart. Choose a point $`X'\ne X`$ of positive definite second-order expansion and unique normal, available by §2. Its only supporting plane contacts $`M`$ there alone, since a second contact gives a straight interval contradicting its expansion. Hence $`X'\notin T`$, and a linear form exposing it separates it strictly from $`T`$. Choose the interior origin sufficiently near $`X'`$, and use the negative of that form, normalized, as vertical coordinate. All of $`T`$ is then at positive height.

Let $`y_0`$ represent $`X`$, and $`C=\partial\phi(y_0)`$, a compact convex set of slopes. The union of contacts with the supporting affine functions at $`y_0`$ is precisely the compact chart image of $`T`$. Indeed these functions come from all supporting forms of $`M`$ normalized to value one, as seen also from the polar description in §5. Choose $`R`$ to put the union in $`{\rm int}\,E`$, and a compact neighborhood $`J\subset{\rm int}\,E`$ of it with $`\phi>h`$ throughout. The neighborhood may be nonconvex.

Use the approximations above and write $`g_0(p)=\max_{\overline D_0}(p\cdot y-v(y))`$. The dual functions $`u_j^*`$ converge uniformly to it. For $`p\in C`$, all maximizing points for $`g_0`$ are in the contact union, since $`v\ge\phi`$ with equality there. By compactness, on a fixed bounded open convex neighborhood $`V`$ of $`C`$ and for all large $`j`$, even points of sufficiently small fixed deficit for the maxima defining $`u_j^*`$ are in $`{\rm int}\,J`$. Use (14) on these primal sections, subtracting the affine function $`p\cdot y-u_j^*(p)`$ plus that fixed height. This bounds $`D`$ at all those optimizing points, giving a uniform positive lower bound on $`\det D^2u_j^*`$ on $`V`$.

The nonnegative convex function $`g_0(p)-p\cdot y_0+v(y_0)`$ has zero set exactly $`C`$. Choose a small height $`a_0>0`$ so its section below $`2a_0`$ is compactly in $`V`$, using positivity on $`\partial V`$ and convexity. The corresponding height-$`a_0`$ sections of $`u_j^*`$, with the same affine subtraction, stay compactly there. Their gradients are bounded by the diameter of $`D_0`$. Apply (16) to obtain the determinant upper bound on the limiting section below $`a_0/2`$. Local weak convergence gives both bounds there for the full Monge–Ampère measure of $`g_0`$.

We recall the precise localization inference. On a bounded open convex section with zero boundary data after affine subtraction, two-sided positive determinant bounds in measure imply strict convexity and interior $`C^{1,\alpha}`$, by [De Philippis and Figalli, Proposition 2.17 and Theorem 2.14](https://people.math.ethz.ch/~afigalli/lecture-notes-pdf/The-Monge-Ampere-equation-and-its-link-to-optimal-transportation.pdf#page=17). For a nonsingleton supporting contact through an interior point, localization would put all extreme points of its closure on the boundary. The supporting affine function would then be zero on their convex hull, contradicting the strictly negative interior value at the contact.

It follows that $`C`$ is a singleton by strict convexity, and the contact union is a singleton by differentiability, since each optimizing $`y`$ is a subgradient of $`g_0`$ there. Moreover $`D^2u_j`$ has determinant bounded above and below in a fixed neighborhood of $`y_0`$. In fact all gradients on a sufficiently small neighborhood eventually lie in a still smaller dual section around $`C`$, by convex convergence and the singleton subgradient at $`y_0`$. Use the two determinant bounds for the approximating dual functions there. Passing to the full primal measure and choosing a small primal section inside that neighborhood (the contact is unique), the same localization gives strict convexity near $`y_0`$.

A segment in the surface patch would give an affine interval in $`\phi`$ by radial projection of a common supporting plane. Thus the physical surface is strictly convex locally. At $`X`$ the unique normal gives an ordinary graph patch, by projection onto the tangent plane, entirely free after shrinking. Its convex lower graph is locally affine maximal. Indeed a compact convex replacement can first be mixed with the graph at small positive weight to keep the surface inside the wall and below the opposite fiber endpoint. The patched lower graph is convex by local convexity, and concavity of $`(\det B)^\theta`$ gives the full comparison. This gives precisely maximality on smaller balls with the graph's own boundary and exterior gradient data in [Trudinger and Wang, (2.17)](https://arxiv.org/pdf/math/0405541v1#page=9). Their competitors extend convexly by the old graph as in the definition preceding (2.17).

Their Theorem 6.2 with zero forcing gives smoothness and the affine maximal graph equation. Positive curvature follows also from the primal determinant lower bound near $`y_0`$ by smoothness and transversality. To see analyticity, in ordinary graph coordinates with $`H=D^2u>0`$ the equation is $`\operatorname{cof}(H):D^2[(\det H)^{-r}]=0`$. Its principal symbol up to sign is $`r(\det H)^\theta(\xi^TH^{-1}\xi)^2`$; the dependence on jets is analytic there. Apply [Morrey, *Multiple Integrals in the Calculus of Variations*, Theorem 6.7.6, p. 271](https://www.math.sci.hokudai.ac.jp/~jimbo/morrey.pdf#page=141) locally to this smooth elliptic solution. This proves R7.

## 7. Contacts

Let $`X`$ satisfy R8. Use the specified outer normal as the vertical direction in a gauge chart and let $`y_0`$ represent $`X`$. The supporting plane gives the constant support $`\phi(y_0)`$, and
$$
  \phi(y)-\phi(y_0)\ge c'|y-y_0|^p
$$
locally. Indeed vertical height deficit is $`1/\phi(y_0)-1/\phi(y)`$, and the inverse radial chart is Lipschitz near $`X`$. The equality point is unique by convexity and the local bound. Thus $`S_a=\{\phi<\phi(y_0)+a\}`$ lies in $`B_{C a^{1/p}}(y_0)`$ for small $`a>0`$. R6 gives $`{\rm MA}[\phi](S_a)\le C'a^{m/p}`$.

If $`b_0\ne0`$ is another subgradient at $`y_0`$, the subgradient image of $`S_a`$ contains
$$
                 [0,b_0/2]+B_{c''a^{1-1/p}} .
$$
Indeed on $`\partial S_a`$ the linear increment from the segment is at most $`a/2`$, and the ball contributes at most $`a/4`$ for small $`c''`$. Thus the minimum after subtraction lies inside. The image has volume at least a constant times $`a^{(m-1)(1-1/p)}`$, impossible since $`(m-1)(1-1/p)<m/p`$. Hence the only normal is the specified one, whose face is a singleton by the height bound.

For $`p=2`$, let $`w_a=\min_{|e|=1}\max_{y\in\overline S_a} e\cdot(y-y_0)`$, attained at $`e_a`$. The same image contains $`[0,a e_a/(2w_a)]+B_{c''\sqrt a}`$ by the boundary test. Thus $`c a^{(m+1)/2}/w_a\le C a^{m/2}`$, giving $`w_a\ge c'\sqrt a`$. So $`S_a`$ contains the centered open ball of that radius and the reverse quadratic bound follows.

If all contacts satisfy the hypothesis, no supporting face through a free point can meet a contact, hence R7 applies everywhere free. All support faces and all normal cones on the unit sphere are singletons. This gives strict convexity and $`C^1`$ regularity by the closed normal graph. At $`h_M(e)<h_K(e)`$ the contact with the plane of normal $`e`$ is free, since at a wall contact the unique normal must support $`K`$ as well. Positive curvature and the analytic inverse function theorem applied to the Gauss map give an analytic inverse and analytic support locally. This proves R8.

## 8. Checks, limits and provenance

For a spherical wall and a concentric sphere the normal chart has $`\phi(y)`$ proportional to $`\sqrt{1+|y|^2}`$, hence $`\det D^2\phi`$ proportional to $`(1+|y|^2)^{-(m+2)/2}`$. The section radius and the radius of its slope image are both of order $`\sqrt a`$ at the pole. At $`p=2+1/(m-1)`$ the volume comparison in §7 becomes an equality of exponents and gives no conclusion. The approximation first takes $`j\to\infty`$ at fixed chart size for the variational comparison, then uses estimates on the convergent approximants on fixed small sections. The two appearances of $`F`$ have different requirements. Its sign suffices in (14), while (15) is used only where $`F=0`$. Attempting to force all incident faces into an ordinary Euclidean graph by a single projection would require an additional transversality argument. The value weight in (6) also prevents applying the unweighted graph approximation theorem directly.

The gauge formula and perturbation use Note [Lat-B1](Lat-B1-Caps.md) §6, which credits Note [Rigidity](Rigidity.md) §1. The section tests extend Note [Lat-R1](Lat-R1-Profiles.md) §§2–4. Both arguments used here are given above. The contact analysis is related to Note [Corners](Corners.md) (C10)–(C13), whose general-wall differentiability conclusion stops at $`m=4`$. The ordinary graph analyticity step also occurs in Note [W1](W1-Separation.md) in its four-dimensional setting. No results about specific maximizing bodies are needed. The fixed point method is related to [Le, *W4,p solution to the second boundary value problem*, §§2–3](https://arxiv.org/pdf/1506.06727v1), with the different weight and penalties handled in §§2–4 above.

PDF SHA-256 digests in citation order are Sheng–Trudinger–Wang, De Philippis–Figalli, Trudinger–Wang boundary, Le 2012, Trudinger–Wang Plateau, Morrey and Le 2015. The last is methodological. Classical comparison, maximum principles, Schauder theory, the Leray–Schauder degree, standard facts on convex functions and the usual interior analyticity theorem are used in their standard forms.

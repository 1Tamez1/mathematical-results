# Note F15. From the local comparison to an invertible equation at a trial gauge

## 1. Scope and criteria

Use only the original $`[-1,1]^4`$, generalized affine area with zero volume term. All global maxima refer to all nonempty compact convex subsets. We address a gap in using Note [F14](F14-PressureError.md) (3). A single positive error bound there allows several maxima. Here we give a way to test a single trial with nonzero error, using quantitative inversion of the free equation and a separate test on second derivatives. We prove invertibility under an explicit local condition. Bounds on the inverse norm and the nonlinear map, and success of the global inequality on a suitable neighborhood, remain to be verified for an actual trial.

Use all notation of Note [F14](F14-PressureError.md) §§1–3. Thus $`a=1/5`$ is the shift, $`p`$ the dual coordinate, $`\mathcal G`$ the corrected comparison, and $`\rho\,du`$ the normalized law of the weights $`w`$. Use $`u,x,s,y`$ as in F14, omitting a largest weight. Denote the scalar pressure error in [F14](F14-PressureError.md) (6) by $`r_F`$. For the physical space write $`q`$ for the degree-one gauge of the reference. At a pole $`n\in E=\{\pm e_i\}`$, write $`q_c(X)=q(n+X)`$ for $`X\in n^\perp`$, $`R=|X|`$, $`t=-\log R,\ \theta=X/R`$, and set
$$
           A_0=9/2,\qquad h_0=9/4,\qquad b_0=5 .
$$
We use the subscript $`c`$ also on variations in a chart. A trial is a reference in F14, smooth with positive gauge Hessian on the sphere off $`E`$, in wall contact only at $`E`$, satisfying
$$
           q_c=1+C R^{A_0}+O_*(R^{A_0+1}),\qquad C>0                    \tag{1}
$$
with all fixed cylinder derivatives. Include first-order stationary bodies in this class by Note [J1](J1-Stationary.md) and J2. The letter $`J`$ denotes the area as a function of the gauge. Smooth tests compactly supported off $`E`$ are called free tests. We use tests invariant under all signed permutations unless otherwise stated.

The **local condition** at $`q`$ is the following inequality for the target Hessian of the function $`\mathcal G`$ at identical data, at each $`p`$ with distinct entries including the zero entry. Hold the reference fixed and vary independently the three target weights and the symmetric matrix $`Y`$ of [F14](F14-PressureError.md) (4). Write dots for first derivatives, with the fourth weight fixed by the sum. Require some $`\gamma>0`$ such that
$$
 \left.\frac{d^2}{d\tau^2}\mathcal G\right|_0\ \ge\
           \frac{2\gamma}{5}\mathcal W,\qquad
      \mathcal W=\sum_i(\dot w_i/w_i)^2+\|\dot Y\|^2 .                    \tag{2}
$$
The dots here are target changes. One can use straight lines since the value and first derivatives vanish at equality. This is an ordinary nine-variable quadratic form test. It follows from [F14](F14-PressureError.md) (2) at the reference with the same $`\gamma`$. Indeed the actual weights are strict for the inequalities at distinct dual entries. The lists of optimizing primal coordinates and reciprocal conormal entries are strictly ordered with the weights, by strict convexity of $`F,H-F`$ along the segments transposing two weights. More explicitly, differences of their logarithms are the corresponding differences of the two gradients in full simplex notation. The dual differences are $`1+a`$ and $`a`$ times those respective differences, added together. The target matrix is interior, and the denominator of [F14](F14-PressureError.md) (4) at equality is five. The local condition already holds on sufficiently small caps by [F14](F14-PressureError.md) F2.

**F1.** Put
$$
 \begin{split}
 \varepsilon&=\sup s|r_F|,\qquad
 K_\rho=\sup_{j,y,s,s'}\frac{s^2\rho(sy)}{(s')^2\rho(s'y)},\\
 K_V&=\sup_{w,\,z\ne0}\ \frac{|V z'|^2}{\sum_{i=1}^4(z_i/w_i)^2},
       \quad \sum_i z_i=0,\quad z'=(z_i)_{i\ne j},\\
 \xi&=2\gamma/5-\varepsilon K_V\big[(1+k)K_\rho+c^{-1}\big] .
 \end{split}                                                            \tag{3}
$$
Use the largest-weight pieces in all suprema, in the first ratio $`0<s,s'<s_*(y)`$, and let $`c`$ be the lower bound $`U\ge cG`$ in F14. These quantities are finite. If (2) holds and $`\xi>0`$, then $`-J''(q)`$ is coercive on the invariant energy space of Note [A1](A1-Analytic.md) §1. In fact for a free test $`\phi`$,
$$
                -J''(q)[\phi,\phi]\ge J(q)\xi\int\rho\mathcal W\,du        \tag{4}
$$
using the data induced by $`q+\tau\phi`$.

For a stationary $`q`$ there is no smallness requirement in (3) since $`r_F=0`$. At such a $`q`$, (2) forces both positive index and nullity zero in the full energy space. Consequently any distinct global maximizing pair forces failure of (2) for every $`\gamma>0`$ at one nonmaximal stationary body, not a local maximum, with area between $`2^{-7/5}`$ times the global area and that area, strictly. The lower body may be chosen common to all these failures.

**F2.** On the invariant subspace let $`\mathcal X`$ be $`H^4`$ on the core and
$$
        \phi_c=\lambda R^{A_0}+R^{b_0}U_1,\qquad
            \lambda\in\mathbb R,\quad U_1\in H^4(dt\,d\theta)              \tag{5}
$$
at all ends, with the same $`\lambda`$. Include $`|\lambda|`$ in the norm. Use fixed overlapping charts as in Note [A1](A1-Analytic.md), with squares summed for the norms. Take $`\mathcal Y`$ to be densities $`L^2`$ in core coordinates and represented on each end by
$$
             \mathscr B^\sharp=R^{b_0-A_0}B_1,\qquad B_1\in L^2(dt\,d\theta)
$$
in the pairing $`\int\mathscr B^\sharp \phi_c\,dt\,d\theta`$. No vertex mass is included. The free Euler density $`\mathscr R(q+\cdot)`$ is analytic from a neighborhood of zero in $`\mathcal X`$ to $`\mathcal Y`$. Under F1's trial conditions its derivative $`L_q`$ at zero is an isomorphism between these spaces.

**F3.** Here is a sufficient test for uniqueness at the original wall. Use a trial as in F1, a closed ball of radius $`d>0`$ in $`\mathcal X`$ centered at zero within the analytic domain, and bounds
$$
 \begin{split}
   K&\ge\|L_q^{-1}\|_{\mathcal Y\to\mathcal X},\quad
   M\ge\sup_{\|\phi\|_{\mathcal X}\le d}
                  \|\mathscr R''(q+\phi)\|_{\mathcal X\times\mathcal X\to\mathcal Y},\\
             KM d&\le1/2,\qquad K\|\mathscr R(q)\|_{\mathcal Y}\le d/2 .    \tag{6}
 \end{split}
$$
Require that throughout this ball the leading coefficient is positive, the gauges are positive with positive spherical gauge Hessian off $`E`$, and the algebraic inequality [F14](F14-PressureError.md) (2) holds for the data in §5 below, with some fixed positive constant. The latter is a test of values and two derivatives, with no derivative of the error required. A pointwise sufficient enclosure is given there. Then the original four-cube has exactly one maximizing body, with zero index and nullity. This is a conditional criterion, with no certified numerical bounds in (6) asserted here.

## 2. Derivatives along a physical gauge line

For a free test $`\phi`$, let $`q_\tau=q+\tau\phi`$. It is feasible for small signed $`\tau`$ by (1), the support condition on the variation, free positive curvature and wall slack. Write $`F_\tau`$ for the corresponding log support, $`h=\dot F`$. The log supports are unchanged near the vertices. Indeed the optimizing points and normalized conormals remain unchanged there for small $`\tau`$. Away from vertices $`F_\tau-H/2`$ is smooth up to the faces with parameters, by the signed square-root inversion in Note [F11](F11-ShiftedDual.md) §5. To see the required hypotheses for a trial directly, in a positive chart $`n+X`$ with $`n=e_j`$, $`X_i>0`$ for $`i\ne j`$, use the variables $`l_i=\log X_i`$. Then
$$
  F_\tau(u)=\sup_l\{u\cdot l-\log q_{\tau,c}(\exp l)\},\qquad
  w_i=X_i q_{c,i}/q_c,\qquad
  U^{-1}=P+\operatorname{diag}(X)D^2 q_c\operatorname{diag}(X)/q_c .        \tag{7}
$$
The two identities on the right use $`\tau=0`$. They follow by the gradient equation and its derivative. Derivatives $`q_{c,i}/X_i`$ extend smoothly and positively through free mirrors by parity and strict curvature. Thus the map to signed $`\sqrt{w_i}`$ is locally invertible also there, using (7) on active variables and these positive transverse coefficients on the other variables. The omitted component is kept positive. The quotient $`X_i/\sqrt{w_i}`$ extends positively, with even dependence on the vanishing signed variables, giving smoothness in the squares as in Note [F10](F10-RayPressure.md) §2. The same holds for $`q_\tau`$.

With $`X`$ evaluated at the optimizing position in (7),
$$
 \begin{split}
   h&=-\phi_c(X)/q_c(X),\qquad
   \ddot F=h^2+dh^t U^{-1}dh,\\
   \dot u&=-L\,dh,\qquad
   \frac{\ddot v}{k v}=(1+k)h^2+dh^t(U^{-1}-L)dh .                       \tag{8}
 \end{split}
$$
Here $`d`$ in $`dh`$ differentiates in $`u`$. The first line holds at fixed weights, the second at fixed $`p`$. For the second derivative in the first line the explicit second derivative of $`-\log q_{\tau,c}`$ gives $`h^2`$. The optimizing position contributes the pairing of the $`l`$-gradient of $`-\phi_c/q_c`$ with its image under $`U`$, the inverse of the positive Hessian in (7). This gradient is $`U^{-1}dh`$. The second line follows by duality as in Note [F11](F11-ShiftedDual.md) (17).

The pressure calculation of Note [F14](F14-PressureError.md) §3 before radial integration gives
$$
  \frac{J(q)-J(q_\tau)}{J(q)}
   =\int \rho\left\{(v_\tau/v)\mathcal G_\tau
                - r_F\,\frac{v_\tau/v-1}{k}\right\}\,du ,                 \tag{9}
$$
where $`\mathcal G_\tau`$ is (5) there evaluated at the trial and the changing target. The two derivatives may be passed under the integral. The changes are supported off the vertex regions in $`p`$. On the remaining closed simplex the smoothness just proved and $`\dot u=-L d\dot F_\tau`$ imply that $`\dot w_i,\ddot w_i=O(w_i)`$ uniformly along the family. Indeed the vector field extends smoothly tangent to every face, by inverting $`B G+`$ smooth with $`B=a+1/2`$, and its derivative along the path preserves normal vanishing. In the normalization (4) of F14, both $`P,L`$ and their first two derivatives along the family are bounded, by the same calculation using ratios of weights. The matrix factors in $`\Phi`$ are uniformly interior in this normalization. All $`1-w_i`$ stay bounded below on this region. The coefficients in [F14](F14-PressureError.md) (5) are bounded and $`r_F`$ is bounded here as well. This gives integrable domination by a multiple of $`\rho`$.

The value and first derivative of $`\mathcal G_\tau`$ vanish at zero. From (2), (8) and (9),
$$
   \frac{-J''(q)[\phi,\phi]}{J(q)}
       \ \ge\ \frac{2\gamma}5\int\rho\mathcal W\,du
               -\int\rho r_F\{(1+k)h^2+dh^t(U^{-1}-L)dh\}\,du .          \tag{10}
$$
By [F14](F14-PressureError.md) §3, $`K_\rho`$ is finite. The decomposition $`V=B\operatorname{diag}(1/u_i)+O(1/s)`$ shows $`K_V<\infty`$, and $`|dh|^2\le K_V\mathcal W`$ by (8). Also $`0\le U^{-1}-L\le c^{-1}P\le c^{-1}sI`$. Finally
$$
             \int \rho h^2/s\,du\le K_\rho\int\rho |dh|^2\,du .
$$
This follows by integrating along $`u=s y`$ from the vertex, using $`h(s y)^2/s\le\int_0^s|dh(t y)|^2 dt`$ and $`s_*(y)\le1`$. These estimates give (4).

## 3. Control of the energy norm

We justify that (4) controls the energy, including the ends. Use the norm of Note [A1](A1-Analytic.md) §1, namely $`H^2`$ on the core and $`R^{-h_0}\phi_c`$ in $`H^2(dt\,d\theta)`$ on the ends. Denote the invariant subspace by $`\mathcal E`$.

First,
$$
  |dh|^2+\|P^{1/2}h''P^{1/2}\|^2\le C_1\mathcal W .                       \tag{11}
$$
The gradient part was just proved. For the other part,
$`\dot L=-L(h''+(\partial V)\dot u)L`$.
The $`P`$-normalized inverse Hessian increment $`P^{-1/2}\dot L P^{-1/2}`$ is bounded by a constant times $`\sqrt{\mathcal W}`$ by differentiating $`B_*l(Y)B_*^t`$ in [F14](F14-PressureError.md) (4). In fact the derivative of $`B_*`$ is bounded using $`\dot w_i/w_i`$ and the omitted weight bounded below. The $`P^{1/2}`$-congruence of $`(\partial V)\dot u`$ has the same bound, using differentiation of the diagonal term and the $`O(1/s^2)`$ bound for the derivative of its remainder. This gives (11) since $`L`$ is comparable to $`P`$.

Now take the chart in (7) in the sector where $`n`$ gives the largest physical coordinate in absolute value, and use signs and permutations to take $`0<X_i<1`$. The omitted weight is a largest one, by ordering of the primal and reciprocal lists. Let $`D_X`$ denote physical derivatives. Uniformly on the sector,
$$
 \begin{split}
       &s\asymp R^{A_0},\quad
        \|P^{-1/2}D_X u\|\le C R^{A_0/2-1},\qquad
        |D_X^2 u|\le C R^{A_0-2},\\
       &\rho\,du\asymp R^{A_0}\,\frac{dX}{R^3}.                           \tag{12}
 \end{split}
$$
Constants here may depend on the trial. Near $`R=0`$ use (1) and $`w_i=X_i q_{c,i}/q_c`$, so $`w_i\asymp X_i^2 R^{A_0-2}`$, with $`|D_X w_i|\le C X_i R^{A_0-2}`$. Division by $`X_i`$ in this estimate is uniform by the oddness of $`q_{c,i}`$, or integration of its $`i`$-derivative from the mirror. Differentiating twice uses the third derivatives in (1). The ordinary matrix $`P`$ is comparable to $`\operatorname{diag}u`$ since the omitted weight is at least $`1/4`$. The density in physical variables is the gauge area density $`q_c^{-3}\det(D^2 q_c)^{1/5}`$ times a positive constant, by the radial chart formula and the weight parametrization of F14. This is comparable to $`R^{3/2}=R^{A_0-3}`$. Off the ends use compactness, free positive Hessian and the same mirror division. These observations prove (12).

It follows that $`|R D_X h|+|R^2 D_X^2 h|\le C R^{A_0}\sqrt{\mathcal W}`$ for the composition with $`u(X)`$. Also
$$
           \int \rho h^2/s^2\,du\le 4K_\rho\int \rho |dh|^2\,du
$$
by the one-dimensional Hardy inequality on the same rays, obtained by integrating the derivative of $`h^2/s`$ and using Cauchy–Schwarz. Since $`\phi_c=-q_c h`$, (12) proves $`\|\phi\|_{\mathcal E}^2\le C_2\int\rho\mathcal W\,du`$ using $`2h_0=A_0`$. The calculation covers the whole sphere up to null walls of sectors and applies to smooth free tests. Their density follows by ordinary cylinder cutoff and smoothing, then group averaging. The Hessian $`J''(q)`$ is continuous on the energy space by Note [A1](A1-Analytic.md) §2, since (1) gives the same weights there. This finishes the coercivity claim.

For a stationary body, Note [J2](J2-Critical.md) puts every nonnegative spectral direction in this invariant space. Thus (2) excludes such directions. If there are multiple maximizing bodies, use the lower-level assertion of Note [J6](J6-IndexSupport.md) J2 (3), as in Note [F11](F11-ShiftedDual.md) F2. This gives the common witness stated in F1.

## 4. Inversion in the stronger space

We detail the changes from Note [A1](A1-Analytic.md) §§5–6. Our trial may be nonstationary. We lose one power, rather than the larger rate there, in the leading coefficients, and need only $`H^4`$ for the varying remainder.

Use $`\mathfrak f(H)=(\det H)^{1/5}`$ for the gauge density factor in this section. In a physical chart, the free Euler density in $`dX`$ is
$$
  \mathscr R_c(q)=\partial_i\partial_l
     \left(q_c^{-3}D\mathfrak f(D^2 q_c)_{il}\right)
              -3q_c^{-4}\mathfrak f(D^2q_c),\qquad
                  \mathscr R^\sharp=R^3\mathscr R_c .                     \tag{13}
$$
Repeated indices are summed. This is obtained by differentiating the chart area $`\int q_c^{-3}\mathfrak f(D^2q_c)dX`$ on compact tests. On the core $`H^2`$ is a multiplication algebra in dimension three, with the same fact on the cylinders by uniform local charts. Indeed $`H^2`$ controls the supremum and the first derivatives in $`L^4`$. Thus the matrix operations on $`D^2(q_c+\phi_c)`$, before applying two derivatives, are analytic locally on the positive definite range.

On the ends,
$`R^{2-A_0}D^2(q_c+\phi_c)`$
is the angular Hessian matrix of the homogeneous leading model with coefficient $`C+\lambda`$, plus an $`R^{1/2}H^2`$ remainder by (1), (5). In detail the leading matrix is
$`(C+\lambda)A_0[I+(A_0-2)\theta\theta^t]`$.
It is positive definite near zero variation. The dimensionless stress $`R(q_c+\phi_c)^{-3}D\mathfrak f(D^2(q_c+\phi_c))`$ accordingly consists of its leading angular matrix and an $`R^{1/2}H^2`$ term. Expand the inverse and determinant power on sufficiently far tails by the multiplication algebra, keeping the weight on one remainder factor. On any compact leftover region use expansions about the smooth trial. The leading stress divided by $`R`$ has zero double divergence off zero by the radial model Note [D1](D1-Difference.md) (4). The remaining stress in (13) therefore gives $`R^{1/2}L^2`$ after multiplication by $`R^3`$, since $`R\partial_i`$ is a smooth bounded combination of cylinder derivatives. The scalar term has overall power $`R^{A_0}`$. This proves the analytic mapping assertion.

By (4), Hilbert space representation applied to the coercive form gives an invariant weak solution for every right side in $`\mathcal Y\subset\mathcal E^*`$. In fact pairing on an end costs only the $`L^2`$ factors times $`R^{b_0-A_0+h_0}`$. Free compact tests suffice for the distributional equation by averaging over the symmetry group. The linear operator is uniformly elliptic on the core, up to sign, since
$$
    -D^2\mathfrak f(H)[Z,Z]
       =\tfrac15\mathfrak f(H)\left\{\operatorname{tr}((H^{-1}Z)^2)
                     -\tfrac15(\operatorname{tr}(H^{-1}Z))^2\right\}
$$
is positive definite for symmetric $`Z`$ and $`H>0`$. The solution is $`H^4`$ on compact free regions by interior elliptic regularity.

On the ends write $`\phi_c=R^{h_0}V_0`$ and use tests with the same prefactor. The equation for $`V_0`$ has the form
$$
       (-c_0 P_0+\mathcal D)V_0=R^{11/4}B_1,\qquad
       P_0=(\partial_t^2-\mathcal A)^2-\mathcal B,\qquad c_0>0,
$$
$$
    \mathcal A=\tfrac72(-\Delta_{\mathbb S^2})+\tfrac{165}{16},\qquad
    \mathcal B=\tfrac{441}{16}(-4\Delta_{\mathbb S^2}+1).
$$
Indeed $`P_0`$ is the same leading Hessian pairing as in Note [D1](D1-Difference.md) (6)–(9) and Note [A1](A1-Analytic.md) (13). Formula (1) gives $`O(R)`$ with cylinder derivatives for the perturbations of the leading coefficients, and the mixed and scalar terms have additional powers $`R^{A_0},R^{2A_0}`$. Thus the coefficients of $`\mathcal D`$ through order four are $`O(R)`$ with bounded cylinder derivatives of every fixed order. The equation is uniformly elliptic far out. Applying interior $`H^4`$ estimates on translated strips of fixed length with a fixed enlargement and summing squares proves $`V_0\in H^4`$ there, using its known $`L^2`$ bound. This uses the same ordinary interior estimates as Note [A1](A1-Analytic.md) §5 with right side in $`L^2`$.

Cut off $`V_0`$ to zero on the left of the cylinder and regard the perturbation as part of the right side for $`P_0`$. The full-cylinder inverse on $`R^\lambda H^4\to R^\lambda L^2`$ exists for weights avoiding
$$
          \pm\sqrt{m_l},\quad\pm\sqrt{m_{l+3}},\qquad
                   m_j=81/16+(7/2)j(j-2)
$$
on the permitted spherical harmonics of degree $`l`$. This follows by the four Fourier factors in Note [A1](A1-Analytic.md) §5, with product comparable in absolute value to $`(1+\tau^2+l(l+1))^2`$, where $`\tau`$ is frequency. Only degree zero and invariant degrees $`l\ge4`$ occur. Compare successively the inverses at weights $`0,1,2,11/4`$. At each step the image lies in both spaces by the factor $`O(R)`$ in $`\mathcal D`$, with compactly supported commutators. The difference of inverses solves the homogeneous equation, hence in each degree has only modes strictly between the two weights by integrability at both ends. The first two shifts cross none. The last crosses only the simple constant-angular root $`9/4`$, the next positive root being $`\sqrt{249}/4`$. This yields (5), since $`h_0+11/4=5`$, with common leading coefficient by symmetry. Thus the solution is in $`\mathcal X`$.

The linearized density pairs as $`J''(q)`$ on compact tests by (13), hence on all invariant energy tests by density. Its restriction from $`\mathcal X`$ is injective by F1. The preceding argument proves surjectivity, and the bounded inverse theorem proves F2.

## 5. A test using trial data and an enclosure

For the data test in F3, consider each chart where the omitted positive physical coordinate is one and $`0<X_i<1`$. Given a gauge $`\tilde q`$ in the ball, substitute its values and derivatives into (7), with
$$
   w_j=1-\sum_{i\ne j} w_i,\qquad
   p_i=\log X_i+a\log(w_i/w_j),\qquad
   z_i/z_j=X_i^{1/B}(w_i/w_j)^{a/B}.
$$
In F14 the constant in $`A_j`$ is
$$
        c_*=f(\pi_r) f(\pi_t)^2 (A_0\widetilde C)^{12/95},\qquad
        \widetilde C=C+\lambda,\quad f(v)=v^{1/5}(1-v)^{4/5}.              \tag{14}
$$
Here $`\widetilde C`$ is the leading gauge coefficient at the pole. Only at a stationary solution will identification with the F14 constant be needed. It follows there from $`c_M=-(2/9)\log(A_0\widetilde C)`$ in Note [F11](F11-ShiftedDual.md) (10). These substitutions use only algebraic operations with rational powers for the test. The omitted weight is a largest one: permuting physical coordinates orders the conormal entries compatibly by convexity and symmetry. At a stationary solution every strictly ordered dual tuple is covered by such a chart, by the strict ordering noted after (2).

In particular, suppose $`S`$ bounds the embedding
$$
        |\lambda|+\max_{\rm sectors}\ \sup_{0<R,\ 0<X_i<1}
        \sum_{l=0}^2 R^{l-A_0}|D_X^l\phi_c|\le S\|\phi\|_{\mathcal X}.
$$
This is finite by Sobolev embedding on the core and on cylinder strips. Sufficient pointwise enclosures to check the ball are
$$
 \begin{split}
  |\widetilde C-C|&\le Sd,\qquad |\tilde q_c-q_c|\le Sd R^{A_0},\\
  |\partial_i(\tilde q_c-q_c)|&\le Sd\,X_i R^{A_0-2},\qquad
  |D^2(\tilde q_c-q_c)|\le Sd R^{A_0-2}.
 \end{split}                                                            \tag{15}
$$
The coordinatewise derivative bound follows by integration from zero in $`X_i`$, using reflection symmetry. Check positivity and the test in F3 for all such data consistent with the chart, including the displayed weight and matrix relations, with any further necessary restrictions known for the ball. Positivity on the free mirrors and sector boundaries can for instance be required using the closed sectors in the bounds on the value and Hessian. The affine change from the other dual charts in [F14](F14-PressureError.md) (5) uses the same data. The test only on triples $`X_i>0`$ excludes no needed strictly ordered dual coordinates.

Under (6) the map
$$
                      \phi\longmapsto\phi-L_q^{-1}\mathscr R(q+\phi)
$$
sends the ball into itself and has Lipschitz constant at most $`1/2`$, by integration along segments. Its fixed point gives an invariant $`\tilde q`$ of class $`C^2`$ on the sphere, positive with positive spherical gauge Hessian off $`E`$, by (5) and the hypotheses. Thus it is a convex gauge. In particular at the axes the homogeneous Hessian vanishes and homogeneity with positive opposite values ensures convexity also on segments through zero. The body with this gauge is contained in the cube with unit axial intercepts by unconditionality and $`\tilde q(n)=1`$ at the eight axes.

We check stationarity among **all** competitors. The functional $`-J'(\tilde q)`$ on $`C^2`$ tests is the distribution of Note [C4](C4-GaugeEquation.md) (2). The area Hessian inverse stress is integrable since $`D^2\tilde q_c\asymp R^{5/2}I`$ on ends by (5), so its norm is $`O(R^{-1})`$. The distribution vanishes on free tests by (13) and group averaging, hence on $`C^2`$ tests compactly supported off the poles by approximation. On a $`C^2`$ test vanishing at all poles it is still zero. Indeed localize near the poles by cutoffs at radius $`\epsilon`$ with derivatives of orders one and two bounded by $`O(\epsilon^{-1}),O(\epsilon^{-2})`$. The resulting test is $`O(\epsilon)`$ with Hessian $`O(\epsilon^{-1})`$ in those charts. The pressure pairing is $`O(\epsilon)`$ by the stress bound and the chart volume. Thus the distribution is a combination of the eight value evaluations with equal coefficients by symmetry. Testing $`\tilde q`$ itself gives mass $`k J(\tilde q)>0`$ by scaling. These evaluations are carried by $`\tilde q=q_K`$. All hypotheses of the converse Note [C4](C4-GaugeEquation.md) C2 (4) hold, so the body is stationary in the original cube.

It is now a reference by Note [J1](J1-Stationary.md) and J2, and (14) is its actual constant. The ball test gives [F14](F14-PressureError.md) (2) for this body. Its pressure error is zero, so [F14](F14-PressureError.md) (3) proves that every global maximizer equals this body. The local condition and F1 then give the spectral conclusion.

## 6. Inputs and limits

* Note [F14](F14-PressureError.md), F1–3 and §§2–6. Shift $`1/5`$, upper comparison, stationary inputs, cap sign and test on the remaining region.
* Note [F11](F11-ShiftedDual.md), (10) and §5. Contact normalization and the dual derivatives method. No curvature test at the earlier shifts is transferred.
* Note [F10](F10-RayPressure.md), §2 (9). Smoothness by mirror division.
* Note [A1](A1-Analytic.md), §§1–2 and §§5–6. Gauge Hessian weights and analytic inversion argument. The new trial hypothesis, coercivity and changes in regularity and weight steps are given here. Only invariant functions occur in the inversion.
* Note [D1](D1-Difference.md), (4) and (6)–(9). Radial model and cylinder polynomial.
* Note [C4](C4-GaugeEquation.md), C2 (2), (4) and §5. Gauge pressure converse, with scalar normalization.
* Note [J1](J1-Stationary.md), J1–2. Original cube stationary class.
* Note [J2](J2-Critical.md), J1 and §§2,5–6. Spectral restriction and stationary coverage.
* Note [J6](J6-IndexSupport.md), J2 (3). Strictly lower witness under any tie.

All calculations concern this one wall. The test at coincident data alone cannot substitute for the global comparison in F3. The inverse assertion gives no numerical inverse bound by itself. No trial is asserted to pass the entire criterion.

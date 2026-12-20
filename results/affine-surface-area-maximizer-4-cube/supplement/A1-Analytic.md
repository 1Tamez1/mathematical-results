# Note A1. Analytic comparison bodies and the nullspace of the second variation

## 1. The local statement

Fix a global maximizer $`M`$ of generalized affine surface area among compact convex subsets of the four-dimensional cube $`[-1,1]^4`$. Let $`p`$ denote its degree-one gauge, also written for its restriction to $`\mathbb S^3`$. Let $`E=\{\pm e_i:1\le i\le4\}`$. For a gauge $`q`$ put $`A_q=\nabla^2_S q+q I`$, $`\beta=1/5`$, $`F(A)=(\det A)^\beta`$ and write
$$
                            J(q)=\int_{\mathbb S^3}q^{-3}F(A_q)\,d\omega .
$$
This is the affine area of the body with gauge $`q`$, with the absolutely continuous Hessian used for a nonsmooth gauge.

At a pole $`n`$, the local representative of any variation is its degree-one extension evaluated at $`n+x`$, $`x\in n^\perp=\mathbb R^3`$. On such ends set $`r=|x|`$, $`t=-\log r`$, $`\theta=x/r`$, $`a=9/2`$, $`h=a/2=9/4`$. Use the real Hilbert space $`\mathcal E`$ of variations with ordinary $`H^2`$ norm on a compact core off the poles and $`r^{-h}v(n+x)`$ in $`H^2(dt\,d\theta)`$ on each end. Use overlapping regions or smooth cutoffs to define an equivalent sum norm, with fixed small neighborhoods throughout. No symmetry is imposed in $`\mathcal E`$.

**A1.** The quadratic form $`Q=J''(p)`$, initially defined on smooth tests compactly supported off the poles, extends continuously to $`\mathcal E`$, is nonpositive, and has finite-dimensional kernel $`K`$. Every element of $`K`$ is invariant under all signed permutations. The negative of $`Q`$ is coercive on a closed complement of $`K`$.

**A2.** Put $`d_0=\dim K`$. There are $`d_0`$ linear functionals $`\ell_i`$, integration against smooth signed-permutation-invariant densities compactly supported off the poles, giving coordinates on $`K`$. There is a real analytic family $`p(k)`$ of feasible gauges for $`k`$ in a neighborhood of $`0\in\mathbb R^{d_0}`$ with
$$
        p(0)=p,\qquad \ell(p(k)-p)=k,\qquad Dp(0)\mathbb R^{d_0}=K.
$$
These gauges are signed-permutation invariant, $`C^2`$ everywhere on the sphere and have $`A_{p(k)}>0`$ off the poles. In each pole chart, with the same leading coefficient at all poles,
$$
     p(k)(n+x)=1+C(k)r^a+r^5 V_{k,n}(t,\theta),\qquad C(k)>0,              \tag{1}
$$
where $`C(k)`$ and $`V_{k,n}\in H^8(dt\,d\theta)`$ depend real analytically on $`k`$. The dependence on a compact core is analytic into $`H^8`$. The zero-dimensional case allows just one gauge and no moment functionals.

**A3.** For all $`C^2`$ variations $`v`$, without a symmetry restriction,
$$
 \begin{split}
 \int_{\mathbb S^3}\big[
   p(k)^{-3}DF(A_{p(k)})[A_v]-3p(k)^{-4}F(A_{p(k)})v\big]\,d\omega
      &=\Lambda(k)\cdot\ell(v)-c(k)\sum_{n\in E}v(n),\\
 c(k)&=4\pi\beta(2(a-1)-1)(a C(k))^{-2/5}(a-1)^{-4/5}>0,                 \tag{2}\\
 \Lambda(k)&=\nabla_k J(p(k)).
 \end{split}
$$
In particular $`\Lambda(0)=0`$, $`c(0)=3\Omega(M)/10`$, and $`k\mapsto J(p(k))`$ is real analytic. The left side is a well-defined linear functional. We make no assertion that a general $`C^2`$ variation is feasible or that both signs stay convex at the poles.

All results are local at an arbitrary global maximizer. We do not assume that $`K`$ is trivial, that nearby comparison bodies maximize, or that the optimal body is unique. The proof first controls a Hilbert space with weak decay at the poles. To get actual feasible bodies by perturbation we need a second, more restrictive space with a separated radial coefficient.

## 2. Gauge formulas and ends

The inputs are Note [C1](C1-Contacts.md), W1, T1 and D1 within their 4D cube scopes. In particular every maximizer contains a common interior ball, has all signed symmetries, meets the wall just at the eight facet centers and is smooth with positive curvature off those points. In each graph chart at $`n`$, write $`u`$ for the inward height from the facet on the facing surface. By D1,
$$
       u(x)=C|x|^a+O_*(|x|^\lambda),\qquad \lambda=(9+\sqrt{249})/4 ,
$$
where $`C>0`$ is given by T1 and $`O_*`$ preserves the bound under any fixed number of $`r\partial_r`$ and angular derivatives. The gauge in that chart satisfies $`p_c=p(n+x)=1+p_c u(x/p_c)`$. Therefore
$$
                     p_c=1+C r^a+O_*(r^\lambda).                          \tag{3}
$$
Indeed $`p_c\to1`$, the derivative of the implicit equation in $`p_c`$ differs from one by $`O(r^a)`$, and successive cylinder derivatives give $`p_c-1=O_*(r^a)`$. Substitution gives (3) since $`2a>\lambda`$. Write $`\eta=\lambda-a>3/2`$.

Recall why the gauge area formula has the stated form. In the chart $`n+x`$, the radial parametrization of the boundary is $`X=(n+x)/q_c`$, $`q_c=q(n+x)`$. Its unnormalized normal $`N=\nabla q(n+x)`$ has $`N\cdot X=1`$. The induced area element is $`|N|q_c^{-4}dx`$, by taking the determinant of $`X`$ and the three tangent derivatives. The second form has matrix $`D^2 q_c/(q_c|N|)`$ from differentiating $`N\cdot X_i=0`$. Hence the affine area element is $`q_c^{-3}F(D^2 q_c)\,dx`$. At Alexandrov second-order points the same calculation applies with the a.e. Hessian, using the locally bi-Lipschitz radial parametrization on buffered charts. The degree-one Hessian restricts on the sphere to $`A_q`$, and in the chart $`D^2 q_c`$ is its pullback by orthogonal projection from $`n^\perp`$ onto the tangent plane at $`(n+x)/|n+x|`$ times $`|n+x|^{-1}`$. The projection determinant is $`|n+x|^{-1}`$, giving the spherical formula. This is the gauge convention of Origins (O1).

Below we write $`q`$ also for $`q_c`$ in a chart, where $`A_q`$ in local integral formulas is $`D^2 q_c`$. Forms restricted to a compact chart can be computed by either formula. In particular, as quadratic forms and densities in these fixed coordinates,
$$
       A_p\asymp r^{5/2}I,\qquad F(A_p)\asymp r^{3/2},\qquad
       |DF(A_p)|\asymp r^{-1},\qquad
             -D^2 F(A_p)[H,H]\asymp r^{-7/2}|H|^2 .                       \tag{4}
$$
Here (3) supplies conormal bounds on the coefficients, meaning uniform bounds after any fixed number of cylinder derivatives once the indicated power is removed. Explicitly
$$
 \begin{split}
 DF(A)[H]&=\beta F(A)\operatorname{tr}(A^{-1}H),\\
 -D^2F(A)[H,H]&=\beta F(A)
         \big\{\operatorname{tr}((A^{-1}H)^2)
                       -\beta(\operatorname{tr}(A^{-1}H))^2\big\}.
 \end{split}                                                            \tag{5}
$$
The trace-square coefficient obeys $`3\beta<1`$. On compact free patches the same estimates hold with powers of $`r`$ replaced by one.

## 3. Second variation and finite-dimensional kernel

A smooth gauge variation supported on a compact free patch is feasible for small amplitudes of both signs by positive radii of the gauge there and strict separation from the wall. Equivalently a feasible gauge satisfies $`q\ge\|\cdot\|_\infty`$, and the inequality is strict off the poles for $`p`$. Hence $`J'(p)`$ vanishes on compact free tests and
$$
    Q(v,v)=\int\big[p^{-3}D^2F(A_p)[A_v,A_v]
              -6p^{-4}v\,DF(A_p)[A_v]+12p^{-5}F(A_p)v^2\big]\le0 .         \tag{6}
$$
By (4) the first integral is bounded on $`\mathcal E`$. In fact $`v_c=r^h V`$ has $`D^2 v_c=r^{h-2}\mathcal H V`$ for the cylinder Hessian of D1 (8). In the leading quadratic integral the total power of $`r`$ against $`dt\,d\theta`$ is $`-7/2+2(h-2)+3=0`$. For the mixed and scalar terms the corresponding powers are $`a`$ and $`2a`$. This gives boundedness of the form, and nonpositivity follows by density of smooth tests compactly supported on the punctured sphere. Density follows by truncating the $`H^2`$ functions far out on the finite number of cylinders, then smoothing.

On a full cylinder, for smooth compactly supported $`V`$, $`\|\mathcal H V\|_{L^2}`$ controls $`\|V\|_{H^2}`$. The radial block is $`(h-\partial_t)(h-1-\partial_t)V`$, controlling $`V,V_t,V_{tt}`$ by the time Fourier transform since $`h>1`$. The angular block is $`\nabla^2_{\mathbb S^2}V+(h-\partial_t)V I`$, so controls the remaining angular derivatives with the radial bound. The mixed derivative follows by integration by parts or the mixed block. Applying this to cutoffs on the ends and the ordinary local Hessian estimate on the core gives
$$
          -Q(v,v)\ \ge\ c_1\|v\|_{\mathcal E}^2
                            -C_1\|v\|_{H^1(\text{larger core})}^2 .          \tag{7}
$$
For clarity, cutting off the Hessian incurs only first derivatives and values on fixed transition strips. The leading integral is uniformly coercive on the Hessian by (4)–(5). On distant tails the mixed and scalar terms in (6) are arbitrarily small multiples of the squared $`\mathcal E`$ norm. Elsewhere Young's inequality absorbs the Hessian in the mixed term, leaving a multiple of the squared core value norm. These facts give (7) for sufficiently large fixed core.

The core restriction to $`H^1`$ is compact by Rellich. Thus the nullspace of $`Q`$ is finite-dimensional, and $`-Q`$ is coercive on its Hilbert orthogonal complement. Indeed a bounded sequence in the kernel has a Cauchy subsequence in the full norm by (7). For a hypothetical sequence of unit vectors on the complement with vanishing quadratic cost, the same Cauchy conclusion follows by the triangle inequality for the nonnegative form. Its limit would be a unit kernel element on the complement. Nonpositivity also shows that the quadratic nullspace equals the bilinear kernel. Denote the latter by $`K`$. Compact-test elliptic regularity implies that its members are smooth on the free part, by (5) and smooth coefficients.

## 4. Every kernel element has the cube symmetries

This step uses graph concavity along a reflection direction. It is related to the identical-projection argument of Projection, here applied to a quadratic form and a space of variations with specified decay.

Let the reflection across $`e^\perp`$ be one of the coordinate sign changes or coordinate swaps, with $`e`$ unit. Since $`Q`$ is invariant under the reflection, the odd part $`v`$ of any kernel member belongs to $`K`$. Cut $`v`$ off in shrinking neighborhoods of the poles preserving oddness, obtaining smooth odd $`v_j`$ supported off the poles and converging to $`v`$ in $`\mathcal E`$. Use cutoffs that equal one on every fixed free compact set eventually. Let $`D`$ be the projection of $`M`$ along $`e`$, and write its fibers over the interior as
$$
                        [y-b(y)e,y+b(y)e].
$$
Here $`b>0`$ in the interior, is concave, and tends to zero at the boundary by strict convexity. At both endpoints of an interior fiber put
$$
           w_j(y)=-v_j(X)/\partial_e p(X),\qquad X=y\pm b(y)e,              \tag{8}
$$
using degree-one extensions. The vertical derivative is nonzero at interior fibers because a horizontal normal would put the projection on its boundary. The two values agree by oddness of numerator and denominator. Near interior projections of poles the function is zero since both endpoints are cut off by reflection.

The functions $`w_j`$ are smooth up to the projection edge away from cutout tips, where they are identically zero near any tip edge point. Here are details for a free edge point $`y_0`$. In coordinates $`X=y+z e`$, the functions $`p`$ and $`v_j`$ are smooth near $`(y_0,0)`$, respectively even and odd in $`z`$. Moreover $`p_{zz}(y_0,0)>0`$ by the free curvature and $`e\perp y_0`$. The quotient extends smoothly and evenly across $`z=0`$ by dividing both numerator and denominator by $`z`$. Both this extension and $`p`$ can be written as smooth functions of $`y,z^2`$ up to $`z^2=0`$, by even Taylor expansion with remainder to arbitrary order. One can work to any prescribed finite differentiability order using a Taylor extension across that boundary in the variable $`z^2`$. The derivative of $`p`$ in that variable is $`p_{zz}/2>0`$ there. Solving $`p=1`$ thus gives $`b(y)^2`$ smoothly up to the edge, so (8) has the claimed regularity. At edges corresponding to poles both endpoints are in the zero neighborhoods for all nearby fibers by compactness.

For fixed $`j`$ shift both endpoints by $`s\,w_j(y)e`$. This is a feasible smooth variation on its changing patch for all small real $`s`$, with no change near poles. To see convexity, $`-D^2 b`$ is positive definite at every interior free fiber. On compact interior sets meeting the support of the shift it has a positive lower bound. Near a free edge the same lower bound follows from the positive lower bound of the ordinary normal curvatures on the corresponding surface patch. In fact for the upper graph its second form is $`-D^2 b/\sqrt{1+|\nabla b|^2}`$, and its first form dominates the identity. Thus bounded $`D^2w_j`$ preserves the required convexity and concavity on the interior, with the original roofs near tip fibers. The inequalities extend by continuity to the closure. Interior graph coordinates, or the smooth map $`y+ze\mapsto y+(z+s w_j(y))e`$ at the edge, show that the moving surface stays smooth and positively curved on its compact free patch. There is slack at the cube wall on that patch. The origin remains interior and the gauge varies smoothly with $`s`$ there by radial transversality. Its first derivative is $`v_j`$ by (8), by differentiating $`p_s(X+s w_j e)=1`$ on the old surface and extending from the two graphs by continuity. Its second derivative is supported away from the poles. Accordingly the second derivative of the area of this path is $`Q(v_j,v_j)`$, since the extra term vanishes by free stationarity.

The two graph area densities are $`F(-D^2 b\pm sD^2 w_j)`$. Their sum is bounded above by twice the unperturbed density by concavity. The projection edge contributes zero area, being in $`e^\perp`$ on the original surface and carried by the smooth shift or left fixed. More explicitly the original edge is $`\partial D`$ in the hyperplane and has dimension two. On any compact subdomain $`D'`$ of the open projection avoiding projected tips, (5) gives a strict local estimate
$$
                        -Q(v_j,v_j)\ \ge\ c_{D'}\int_{D'}|D^2 w_j|^2.        \tag{9}
$$
To obtain it, take the second difference at zero on $`D'`$, discarding the nonnegative loss outside $`D'`$ before passage to the limit. The constant depends only on the unperturbed body and $`D'`$. There is no need to differentiate a potentially singular integral over the edge.

As $`Q(v_j,v_j)\to0`$, the function $`w`$ from (8) with $`v`$ in place of $`v_j`$ is affine on the interior of $`D`$ minus the projected tips, since $`w_j=w`$ eventually on each such compact subdomain and this open set is connected. Take a pole $`n`$ with $`e\cdot n\ne0`$. Its projection is interior because the normal at $`n`$ is unique. The identity $`v(X)=-\partial_e p(X)\,w(\pi X)`$ near the pole uses orthogonal projection $`\pi`$ onto $`e^\perp`$. In pole coordinates $`X=(n+x)/p_c`$, the projection has invertible derivative $`\pi|_{n^\perp}`$ at zero and $`\partial_e p(X)\to e\cdot n\ne0`$. If the affine function $`w`$ is nonzero, $`v(n+x)`$ has either a nonzero constant leading term or a nonzero linear leading term by (3). Neither belongs to $`\mathcal E`$, because $`h=9/4>1`$. This forces $`w=0`$, hence $`v=0`$ by density of the two graph patches. All the indicated reflections therefore fix $`K`$ pointwise, proving A1.

## 5. The linear problem with prescribed moments

Choose a basis $`v_1,\ldots,v_{d_0}`$ of $`K`$. Smooth signed-permutation-invariant densities with compact support off the poles separate $`K`$, by averaging free tests and A1. Choose such $`\ell_i`$ with $`\ell_i(v_j)=\delta_{ij}`$, writing the same symbol for the density and the pairing. Write $`L:\mathcal E\to\mathcal E^*`$ for the operator associated to $`Q`$. Work for now on the invariant subspaces, identifying invariant functionals with their restrictions to invariant tests by group averaging. Then
$$
       (v,\xi)\longmapsto
                 (Lv-\textstyle\sum_i\xi_i\ell_i,\ \ell(v))                \tag{10}
$$
is an isomorphism from $`\mathcal E_{\rm inv}\times\mathbb R^{d_0}`$ to $`(\mathcal E_{\rm inv})^*\times\mathbb R^{d_0}`$. Indeed pairing with the basis of $`K`$ determines the multipliers, coercivity on its complement gives the solution there by the Hilbert space representation theorem, and the prescribed moments then determine the kernel component.

For actual gauges put $`b=5`$. Define the stronger invariant Banach space $`\mathcal X`$ by $`H^8`$ on the core and, in each pole chart, the representation
$$
                        v_c=\gamma r^a+r^b V,\qquad V\in H^8(dt\,d\theta),  \tag{11}
$$
with a single common real coefficient $`\gamma`$. One may subtract $`\gamma`$ times a fixed sum of cutoffs of the eight powers $`r^a`$ before forming the norm, and include $`|\gamma|`$. For the invariant range $`\mathcal Y`$, use densities with $`H^4`$ coefficients in smooth core coordinates. In the end coordinates define the density $`R^\sharp`$ by the pairing $`\int R^\sharp \psi_c\,dt\,d\theta`$ against the degree-one chart representative of a test. Require
$$
                        R^\sharp=r^{b-a}R_1,\qquad R_1\in H^4(dt\,d\theta).
$$
These definitions use fixed overlapping charts with a fixed compact transition region. The embeddings $`\mathcal X\subset\mathcal E_{\rm inv}`$ and $`\mathcal Y\subset(\mathcal E_{\rm inv})^*`$ are continuous. In particular the latter uses $`r^h R^\sharp\in L^2`$. There is no density or evaluation term at an end point in $`\mathcal Y`$.

We claim (10) restricts to an isomorphism
$$
        \mathcal X\times\mathbb R^{d_0}
                     \ \longrightarrow\ \mathcal Y\times\mathbb R^{d_0}.     \tag{12}
$$
We detail the weights. In the chart, with $`v_c=r^h V_0`$ and tests $`r^h\Psi`$, the weak operator from (6) on $`V_0`$ has the form
$$
            -c_0 P_0+\mathcal D,\qquad
            P_0=(\partial_t^2-\mathcal A_0)^2-\mathcal B,\qquad c_0>0,      \tag{13}
$$
where
$$
 \mathcal A_0=\tfrac72(-\Delta_{\mathbb S^2})+\tfrac{165}{16},\qquad
 \mathcal B=\tfrac{441}{16}(-4\Delta_{\mathbb S^2}+1).
$$
The coefficients of $`\mathcal D`$ of orders zero to four are $`O(e^{-\eta t})`$ with all derivatives. Indeed the leading term of (6) with $`p_c^{-3}`$ replaced by one and $`D^2p_c`$ by $`D^2(Cr^a)`$ is precisely the negative of the calculation D1 (6)–(9) times $`\beta`$ and its positive constant factors. For the other coefficients, (3) gives decay $`r^\eta`$ in the dimensionless Hessian, and the mixed and scalar parts carry powers $`r^a,r^{2a}`$ as in §3. Cylinder integration by parts preserves these estimates. The right density in this representation is $`r^h R^\sharp`$, of weight $`b-h=11/4`$. The model kills $`r^{a-h}`$ in degree zero by its indicial polynomial. Since $`h+\eta>b-h`$, (13) maps (11) boundedly to the stated density class on ends. In the weak space there is no further term by density of compact tests. This proves boundedness in (12).

For surjectivity take the weak solution from (10) with data in the stronger range. Ordinary interior elliptic regularity gives $`H^8`$ on the core and unweighted $`V_0\in H^8`$ on each tail. For the latter, use the interior $`H^8`$ estimate on translated unit strips with a fixed larger strip, with right side in $`H^4`$ and solution in $`L^2`$. The smooth coefficients of (13) have uniform bounds there and the operator is uniformly elliptic. Squaring and summing uses only bounded overlap. The moment densities vanish far out.

We record the full-cylinder inversion used to improve the weight. On angular degree $`l`$ the four roots in the decay variable $`\rho`$ of $`P_0`$ are
$$
        \rho=\pm\sqrt{m_l},\quad\pm\sqrt{m_{l+3}},\qquad
                   m_j=81/16+(7/2)j(j-2)
$$
by D1 (9). For any fixed weight $`\sigma`$ avoiding these roots on the allowed degrees, $`P_0`$ is an isomorphism from $`e^{-\sigma t}H^8`$ to $`e^{-\sigma t}H^4`$ on the full cylinder in those degrees. Indeed after conjugation and time Fourier transform the four factors are $`i\tau-\sigma+\rho`$ with $`\tau`$ the time frequency. Their absolute product is comparable to $`(1+\tau^2+l(l+1))^2`$, by linear growth of the root magnitudes for large $`l`$ and the absence of zeros in the finitely many remaining degrees. This proves the assertion by Plancherel and the sphere spectral norm.

Cut $`V_0`$ off to zero below a fixed starting time and extend it to the full cylinder. Its $`P_0`$ image at the right end has weight $`3/2`$ in $`H^4`$ by (13), since $`3/2<\eta`$ and the given density has weight $`11/4`$. All commutator terms are supported on a bounded strip. Compare the inverses of this image at weights zero and $`3/2`$. Their difference is a homogeneous solution. On each harmonic degree, integrability with the smaller weight at $`+\infty`$ and the larger at $`-\infty`$ allows only rates strictly between the two. The invariant degrees are even and exclude degree two, so there is no rate here. We have gained $`3/2`$. The right end of the image now has weight $`11/4`$ since $`3/2+\eta>11/4`$. Comparing inverses at $`3/2`$ and $`11/4`$ leaves only the degree-zero rate $`h=9/4`$. In fact the next allowed positive rate is $`\sqrt{249}/4>11/4`$. Hence on the tail
$$
                    V_0=\gamma e^{-h t}+e^{-(b-h)t}V,\qquad V\in H^8 .
$$
This is (11), with the same coefficient at all ends by invariance. The weak solution is therefore in $`\mathcal X`$. Injectivity follows from (10) and the bounded inverse theorem finishes (12).

## 6. Constructing the analytic family

For $`v\in\mathcal X`$ sufficiently small write $`q=p+v`$. The leading coefficient in the pole chart is $`C+\gamma>0`$. By (3), (11) and Sobolev embedding on the cylinders, $`q`$ belongs to $`C^2`$ including the poles, and $`A_q`$ is positive definite off them. Indeed the dimensionless local Hessian $`r^{2-a}D^2 q_c`$ differs little from $`r^{2-a}D^2p_c`$ uniformly on the ends, and the leading anisotropy of the latter tends to the positive model. Also $`q_c\ge1`$ near each pole and there is uniform slack in the wall constraint on the remaining core for $`p`$. Thus small $`v`$ gives a feasible gauge. For convexity use the nonnegative ambient Hessian off the origin and positive degree-one homogeneity, including positivity on opposite rays. The estimates prove (1) with $`H^8`$ remainder since $`\lambda>5`$.

Let $`\mathscr R(q)`$ be the free Euler density, determined on compact tests away from the poles by the left side in (2). In an end chart it has the explicit form
$$
       \mathscr R(q)^\sharp
           = r^3\left\{\partial_i\partial_j
                 (q_c^{-3} DF(D^2 q_c)^{ij})-3q_c^{-4} F(D^2 q_c)\right\}.  \tag{14}
$$
The superscript $`ij`$ denotes the coefficient of the differential in matrix pairing. The map $`v\mapsto\mathscr R(p+v)`$ is real analytic into $`\mathcal Y`$. To check this at an end, the dimensionless Hessian has the form
$$
  r^{2-a}D^2 q_c=(C+\gamma)\,a(I+(a-2)\theta\otimes\theta)
                               +r^{b-a} W,\qquad W\in H^6 .
$$
This follows by cylinder differentiation of (11) and (3). The dimensionless stress $`r\,q_c^{-3}DF(D^2 q_c)`$ hence equals the stress for the displayed leading matrix plus $`r^{b-a}`$ times an $`H^6`$ matrix, analytically in $`v`$. To justify the operations, $`H^6`$ on a half-cylinder is a multiplication algebra by Sobolev embedding and the product rule. Multiplication by smooth bounded functions with bounded derivatives through order six also preserves it. After removing the leading matrix, the correction carries the indicated decaying weight. Inversion and the real determinant power are analytic by their local power series about positive values. More explicitly one may work far enough out that the weighted correction including $`r^{b-a}`$ has arbitrarily small unweighted $`H^6`$ norm on the tail, factor out the invertible leading matrix, and use the series there. Every positive-degree product gives the required decay by using one corrected factor for its weight and the remaining factors in the ordinary multiplication algebra. On the compact remainder expand about the fixed smooth positive matrix field of $`p`$. The scalar factors $`q_c^{-3},q_c^{-4}`$ are treated in the same way.

The order-zero leading stress in that calculation would give a nondecaying contribution in (14) after the two physical derivatives and the factor $`r^3`$. It cancels exactly off zero by the radial model in D1 (4). All other stress terms have the required $`r^{b-a}H^4`$ form, since $`r\partial_{x_i}`$ is a bounded smooth combination of cylinder derivatives. The scalar term has overall power $`r^{3+3/2}=r^a`$. This proves the analytic mapping assertion. The same argument for the integrand of $`J(q)`$, with integrable factor $`r^a\,dt\,d\theta`$ at the ends, gives real analyticity there as a scalar functional and justifies its derivative on this space. The linearization of the free density at $`p`$ is precisely $`L`$ of (10) on compact tests.

Now apply the real analytic implicit function theorem to
$$
      (v,\xi)\longmapsto
          \big(\mathscr R(p+v)-\textstyle\sum_i \xi_i\ell_i,\ \ell(v)\big)
$$
at zero. The value there is zero by free stationarity and its derivative is (12). Prescribing $`(0,k)`$ gives $`p(k)=p+v(k)`$, $`\Lambda(k)=\xi(k)`$. Differentiating at zero and using the kernel basis in (10) shows $`Dp(0)e_i=v_i`$, with zero derivative of the multiplier there. This proves A2 and (2) on compact free tests. Symmetric coefficients make the free equation valid on arbitrary compact free tests by group averaging.

## 7. The eight pressure terms

The integral in (2) is absolutely convergent against $`C^2`$ variations by (4) and the analogous estimates at $`p(k)`$. In pole coordinates the stress in (14) has the asymptotic
$$
     q_c^{-3}DF(D^2 q_c)=
       \frac{\beta L_k}{r}
       [\theta\otimes\theta+(a-1)(I-\theta\otimes\theta)]
                +O(r^{-1+(b-a)}),\quad
     L_k=(a C(k))^{-2/5}(a-1)^{-4/5}.
$$
Take a smooth radial cutoff $`\chi_\epsilon(x)=\chi(|x|/\epsilon)`$ with value one near zero and zero beyond $`\epsilon`$. On the annulus where derivatives fall on it, the order-two cutoff costs $`O(\epsilon^{-2})`$. Replacing the variation $`v_c`$ by $`v(n)`$ there and ignoring terms with at least one derivative on $`v_c`$ incurs error $`O(\epsilon)`$ or smaller with the leading stress. The stress remainder costs $`O(\epsilon^{b-a})`$ and the scalar integral vanishes in the limit. The only surviving term for $`\chi_\epsilon v_c`$ is
$$
      4\pi\beta L_k v(n)
                  \int_0^\infty (\rho\chi''(\rho)+2(a-1)\chi'(\rho))\,d\rho
             =-c(k)v(n).
$$
Testing the rest of the variation in the free equation, by $`C^2`$ approximation on its compact support, proves (2). In particular there are no derivative evaluations at the poles. The value at zero is obtained by substituting the coefficient of T1, equivalently multiplying D1 (5) by $`-\beta`$ for the positive pressure magnitude. The parameter derivatives of $`p(k)`$ vanish in value at every pole and satisfy $`\ell(\partial_i p(k))=e_i`$. Differentiating the analytic area functional therefore gives $`\partial_i J(p(k))=\Lambda_i(k)`$, completing A3.

## 8. Provenance and checks

* Note [C1](C1-Contacts.md), for contact geometry and symmetry. Note [W1](W1-Separation.md), for free positive curvature, strict convexity and smoothness. The C11 convention used there concerns distinct supporting planes with possibly coincident faces.
* Note [T1](T1-Tangent.md), for the common model and its normalization, with the method attribution to the OpenAI affine Bernstein preprint §§4.1–4.3 there. Note [D1](D1-Difference.md), for the conormal rate (1), model flux (5) and cylinder calculation (6)–(9). No uniform secant or finite sampling assertion is used.
* Origins (O1), and Projection §3, motivate the gauge formula and the reflection test. Both calculations needed here are supplied above. The proof uses standard interior elliptic estimates, Sobolev embedding and the analytic implicit function theorem. It does not use a general theory of elliptic equations at conical points.
* The power checks are $`-7/2+2(h-2)+3=0`$, $`b-h=11/4`$, $`3/2<h<11/4<\sqrt{249}/4`$. The first weight shift would lose control of an affine slope in a space allowing such a term. The second shift uses the absence of degree two on signed-invariant functions, which is why the kernel argument precedes it. A derivative of the family in the kernel need not integrate to a family of global maximizers.

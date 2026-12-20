# Note B1. Analytic comparison families at every cube and simplex maximizer

## 1. Statements

Put $`m=d-1\ge3,\ \beta=1/(m+2),\ a=m^2/2,\ h=a/2,\ b=a+1/2`$. Take a centered cube or regular simplex $`K`$ of inradius one, with unit facet normals $`E`$ and full orthogonal symmetry group $`G`$. Let $`M`$ be any maximizer of the generalized affine surface area among compact convex subsets of $`K`$. Denote its degree-one gauge by $`p`$. For any body containing zero in its interior, with gauge $`q`$, use
$$
  A_q=\nabla^2_S q+q I,\qquad F(A)=(\det A)^\beta,\qquad
                  J(q)=\int_{\mathbb S^m}q^{-m}F(A_q)\,d\omega .
$$
This is its affine area, using the absolutely continuous Hessian for rough gauges. The wall condition is $`q(X)\ge\max_{n\in E} X\cdot n`$. Variations on the sphere will be extended by degree-one homogeneity. At a pole $`n\in E`$ the chart representative is $`v_c=v(n+x)`$, $`x\in n^\perp,\ r=|x|,\ \theta=x/r,\ t=-\log r`$.

Let $`\mathcal E`$ be the real Hilbert space of variations with $`H^2`$ norm on a fixed compact core off the poles and $`r^{-h}v_c`$ in $`H^2(dt\,d\theta)`$ on each end, with overlapping charts or smooth cutoffs as usual. Put $`s`$ any fixed integer $`>m/2+4`$.

**B1.** The quadratic form $`Q=J''(p)`$ on smooth tests compactly supported off the poles extends continuously to $`\mathcal E`$ and is nonpositive there. Its kernel $`L`$ is finite-dimensional, consists only of $`G`$-invariant functions and has a closed complement on which $`-Q`$ is coercive.

**B2.** Let $`l=\dim L`$. Choose $`l`$ linear functionals $`\ell_i`$ given by smooth $`G`$-invariant densities compactly supported off the poles and giving coordinates on $`L`$. Such choices exist. There is a real analytic family $`p(k)`$ of feasible $`G`$-invariant gauges near $`k=0\in\mathbb R^l`$ with
$$
          p(0)=p,\qquad \ell(p(k)-p)=k,\qquad Dp(0)\mathbb R^l=L .
$$
It is analytic into $`H^s`$ on the core, and in each pole chart
$$
                p(k)_c=1+C(k)r^a+r^b V_{k,n},\qquad C(k)>0,             \tag{1}
$$
with a common real analytic $`C(k)`$ and analytic $`V_{k,n}`$ into $`H^s(dt\,d\theta)`$. Each gauge is $`C^2`$ including the poles, with $`A_{p(k)}>0`$ off the poles.

**B3.** For every $`C^2`$ variation $`v`$, including nonsymmetric ones, the following linear functional identity holds with $`q=p(k)`$:
$$
 \int\{q^{-m}DF(A_q)[A_v]-m q^{-m-1}F(A_q)v\}
         =\Lambda(k)\cdot\ell(v)-c(k)\sum_{n\in E}v(n),                    \tag{2}
$$
$$
 \Lambda(k)=\nabla_k J(p(k)),\qquad
 c(k)=\beta|\mathbb S^{m-1}|((m-1)(a-1)-1)
                       (a C(k))^{-2/(m+2)}(a-1)^{\beta-1}>0.
$$
The scalar function $`J(p(k))`$ is real analytic, $`\Lambda(0)=0`$, and $`c(0)=m(m+1)J(p)/((m+2)|E|)`$. Moreover $`DC(0)=0`$, so no kernel direction changes the leading contact coefficient to first order. The left hand side in (2) is defined without assuming both signs of $`v`$ are feasible. Nearby reference gauges are not asserted to maximize. If $`l=0`$, the parameter space is a singleton with empty moment list.

We give a dimension-dependent extension of the construction of Note [A1](A1-Analytic.md), with Note [K1](K1-Coefficients.md) supplying the general indicial polynomial and uniform local behavior. Terms involving $`H^s`$ use the ordinary Sobolev spaces on the round cylinder.

## 2. Gauge coefficients and basic estimates

Note [C1](C1-Contacts.md), G1a, H1 and K1 give a common interior ball, the stated symmetries, unique contact at each $`n`$, positive curvature and analyticity off them, and inward graph $`u=C r^a+O_*(r^{a+1})`$ at each contact. The star denotes estimates with arbitrary fixed cylinder derivatives. In the chart,
$$
                     p_c=1+p_c u(x/p_c)=1+C r^a+O_*(r^{a+1}).
$$
Indeed $`p_c\to1`$, the implicit equation in $`p_c`$ has derivative $`1+O(r^a)`$ upon moving all terms to one side, and differentiated substitution gives first $`p_c-1=O_*(r^a)`$, then the stated error. On the core the gauge is smooth with positive $`A_p`$, by radial transversality and positive curvature.

For the area formula, parametrize $`X=(n+x)/q_c`$ with unnormalized normal $`N=\nabla q(n+x)`$, $`N\cdot X=1`$. The Euclidean surface element is $`|N|q_c^{-m-1}\,dx`$, by the determinant of $`X`$ and its tangent derivatives, and the second form is $`D^2q_c/(q_c|N|)`$. Hence the affine area element is $`q_c^{-m} F(D^2q_c)\,dx`$. The computation at Alexandrov second-order points is the same under the locally bi-Lipschitz radial parametrization. The restriction of the degree-one Hessian to the sphere is $`A_q`$, and in the chart $`D^2q_c`$ is its pullback by orthogonal projection to the tangent at $`(n+x)/|n+x|`$ times $`|n+x|^{-1}`$. The projection has absolute determinant $`|n+x|^{-1}`$, giving the spherical formula. This uses the gauge convention of Origins and Note [A1](A1-Analytic.md) §2.

In the chart replace $`A_v`$ by $`D^2v_c`$ and $`d\omega`$ by $`dx`$ in variation formulas. For a symmetric matrix $`B`$,
$$
\begin{split}
 A_p&\asymp r^{a-2} I,\qquad F(A_p)\asymp r^{a-m},\\
 DF(A_p)[B]&=\beta F(A_p)\operatorname{tr}(A_p^{-1}B),
                              \qquad |DF(A_p)|\asymp r^{2-m},\\
 -D^2 F(A_p)[B,B]&=\beta F(A_p)
      \{\operatorname{tr}((A_p^{-1}B)^2)-\beta(\operatorname{tr}(A_p^{-1}B))^2\}
                       \asymp r^{4-m-a}|B|^2 .                           \tag{3}
\end{split}
$$
Here $`m\beta<1`$. All coefficient bounds persist under cylinder derivatives once the powers are removed.

Smooth compact free variations are feasible in both signs for small amplitudes by uniform wall slack and curvature on the patch. Thus free stationarity holds and
$$
 Q(v,v)=\int\{p^{-m}D^2F(A_p)[A_v,A_v]
   -2m p^{-m-1}v DF(A_p)[A_v]+m(m+1)p^{-m-2}F(A_p)v^2\}\le0 .           \tag{4}
$$
With $`v_c=r^h V`$ in a chart, $`D^2v_c=r^{h-2}\mathcal H V`$, where the radial, mixed and angular blocks of $`\mathcal H`$ are
$$
 (h-\partial_t)(h-1-\partial_t)V,\quad
 (h-1-\partial_t)\nabla_\theta V,\quad
 \nabla_\theta^2 V+(h-\partial_t)V I .
$$
The three powers in (4) against $`dt\,d\theta`$ are $`0,a,2a`$. Hence $`Q`$ is bounded on $`\mathcal E`$ and is nonpositive by density of smooth compact free tests, using truncation of $`H^2`$ functions and smoothing. The radial block controls $`V,V_t,V_{tt}`$ on the full cylinder by Fourier transform since $`h>1`$, and the other blocks then control the angular and mixed derivatives. Applying this bound to cutoffs on the ends and the ordinary local Hessian estimate on the core gives
$$
  -Q(v,v)\ge c_1\|v\|_{\mathcal E}^2-C_1\|v\|_{H^1(\text{larger core})}^2 .
$$
Indeed cutoff errors involve only first derivatives and values on fixed transition strips, the lower terms are arbitrarily small on distant tails, and on the remaining core the mixed term can be absorbed up to a multiple of the value norm by Young's inequality. The core restriction to $`H^1`$ is compact. A bounded sequence in the kernel has a Cauchy subsequence in the full norm. Likewise unit vectors in its orthogonal complement with cost tending to zero would have such a subsequence by the triangle inequality for the nonnegative form. This gives finite kernel and coercivity on its complement. Its elements are smooth off the poles by ordinary elliptic regularity.

## 3. Reflections remove all nonsymmetric null directions

Take any generating reflection of $`G`$, with unit normal $`e`$. These are coordinate sign changes and swaps for the cube and transpositions for the simplex in its sum-zero representation. The odd part $`v`$ of any kernel member belongs to the kernel by invariance. Cut it off smoothly and symmetrically about all poles to give $`v_j\to v`$ in $`\mathcal E`$, equal to $`v`$ eventually on each compact free patch.

Project $`M`$ along $`e`$ onto $`P\subset e^\perp`$. The fibers over the interior are $`[y-f(y)e,y+f(y)e]`$ with $`f>0`$ concave and tending to zero at the edge by strict convexity. At their endpoints $`X=y\pm f(y)e`$ define
$$
                            w_j(y)=-v_j(X)/\partial_e p(X).
$$
The two values coincide by oddness, and the denominator is nonzero since a horizontal normal would put the projection on its edge. Near fibers containing poles both endpoints are cut off by reflection, so $`w_j=0`$ there. On a free edge patch write $`X=y+z e`$. The smooth numerator and denominator are odd in $`z`$, with $`p_{zz}(y,0)>0`$ by free curvature since the radial direction is horizontal. Dividing by $`z`$ gives a smooth even quotient. It and $`p`$ are smooth in $`y,z^2`$ up to $`z^2=0`$ by even Taylor expansion with differentiated remainder to arbitrary finite order. The derivative of $`p`$ in $`z^2`$ at zero is $`p_{zz}/2>0`$, so the equation $`p=1`$ gives $`f^2`$ smoothly up to this edge by the implicit function theorem, extending in $`z^2`$ to any required finite order. Thus $`w_j`$ is smooth up to the edge. For a pole on the edge it vanishes on an edge neighborhood by compactness.

For fixed $`j`$, shift both endpoints by $`\epsilon w_j(y)e`$. The result is a feasible variation for small real $`\epsilon`$. Indeed $`-D^2 f`$ is bounded below by a positive multiple of $`I`$ on fibers affected by the shift, including when approaching a free edge. A common positive lower bound for ordinary curvature there follows from compactness off the poles. The second form of the graph is $`-D^2 f/\sqrt{1+|\nabla f|^2}`$, and its first form dominates $`I`$. The bounded Hessian of the shift therefore preserves the endpoint convexity and concavity required on the whole projection, with no change near poles. The smooth ambient shift on the free part, using the edge extension, gives smooth variation on a compact free patch with wall slack and unchanged surface near the poles. Radial transversality gives smooth variation in gauges with derivative $`v_j`$ by the displayed quotient, and second derivative supported off the poles. Free stationarity shows the area second derivative equals $`Q(v_j,v_j)`$.

The two graph area densities are $`F(-D^2f\pm\epsilon D^2w_j)`$. Their sum is bounded above by twice the original by concavity. The projection edge has surface measure zero since it was $`\partial P`$ in a hyperplane and is shifted smoothly or left fixed. On any compact subdomain $`P'`$ of the open projection avoiding projected poles, discard the nonpositive area change on the complement, take the second difference at zero on $`P'`$, and apply (3). This yields
$$
                       -Q(v_j,v_j)\ge c_{P'}\int_{P'} |D^2w_j|^2 .
$$
Thus the quotient for $`v`$ is affine on the interior minus those projections, which is connected. Pick $`n\in E`$ with $`e\cdot n\ne0`$, possible since $`E`$ spans. Its projection is interior by uniqueness of the normal at $`n`$. On the surface near it, $`X=(n+x)/p_c`$, the map $`x\mapsto\pi X`$ with $`\pi`$ the projection along $`e`$ has invertible derivative $`\pi|_{n^\perp}`$ at zero. Also $`\partial_e p(X)\to e\cdot n\ne0`$. A nonzero affine quotient would give either nonzero constant or nonzero linear leading term for $`v_c`$ there. Neither lies in $`\mathcal E`$ because $`h>1`$. Hence the quotient is zero, so $`v=0`$ by density of the two graph patches. All the generating reflections fix the kernel pointwise. This proves B1.

## 4. Inversion with prescribed moments

Smooth invariant densities of compact free support separate $`L`$ by averaging arbitrary compact free tests over $`G`$. Choose $`\ell`$ as in B2, and use $`T`$ for the operator associated with $`Q`$. On invariant subspaces
$$
       (v,\xi)\mapsto (Tv-\textstyle\sum_i \xi_i\ell_i,\ \ell(v))          \tag{5}
$$
is an isomorphism of $`\mathcal E_G\times\mathbb R^l`$ onto $`(\mathcal E_G)^*\times\mathbb R^l`$. Pair against each element of the basis of $`L`$ dual to $`\ell`$ to recover the multipliers. Coercivity on the complement gives the solution there by the Hilbert space representation theorem, and the prescribed moments fix the remaining kernel component.

Let $`\mathcal X`$ consist of invariant functions which are in $`H^s`$ on the core and on each end have the form
$$
                  v_c=\gamma r^a+r^b V,\qquad V\in H^s(dt\,d\theta),      \tag{6}
$$
with a single common real $`\gamma`$. Use fixed cutoffs and include $`|\gamma|`$ in the norm. For the invariant range $`\mathcal Y`$, take densities in $`H^{s-4}`$ on the core and in each end chart
$$
                     R^\sharp=r^{b-a}R_1,\qquad R_1\in H^{s-4},
$$
where the density is paired by $`\int R^\sharp \psi_c\,dt\,d\theta`$ against the degree-one chart representative of a test. No pole values occur in this range. These are Banach spaces with continuous inclusions into $`\mathcal E_G`$ and its dual respectively, since $`r^h R^\sharp\in L^2`$ on ends. We claim (5) restricts to an isomorphism of $`\mathcal X\times\mathbb R^l`$ onto $`\mathcal Y\times\mathbb R^l`$.

Represent the weak form on an end with $`v_c=r^h V_0`$ and tests $`r^h\Psi`$. The cylinder operator on $`V_0`$ is
$$
 -c_0 P_0+\mathcal P_1,\quad
 P_0=(\partial_t^2-A_{-\Delta})^2-B_{-\Delta},\qquad c_0>0,               \tag{7}
$$
$$
  A_L=(a-1)L+h^2+(a-1)m(m-2)/2,\qquad
  B_L=((a-1)m/2)^2(4L+(m-2)^2).
$$
Here $`\Delta`$ is the sphere Laplacian on $`\mathbb S^{m-1}`$, and the coefficients of $`\mathcal P_1`$ through order four are $`O_*(e^{-t})`$. Indeed (3)–(4) with the model Hessian $`D^2(Cr^a)`$ and scalar factor $`p_c^{-m}`$ replaced by one in the top pairing give exactly Note [K1](K1-Coefficients.md) (6)–(7) up to the negative factor. The dimensionless Hessian error is $`O_*(r)`$, the lower terms carry $`r^a,r^{2a}`$, and cylinder integration by parts preserves these estimates. The range density is $`r^h R^\sharp`$, of weight $`b-h=h+1/2`$. The model kills $`e^{-ht}`$ in degree zero, and applying $`\mathcal P_1`$ to this function gives order $`e^{-(h+1)t}`$. This proves boundedness in the stronger spaces. Weak tests require no extra distribution by density.

For a weak solution with data in the stronger range, ordinary interior elliptic estimates give $`H^s`$ on the core and unweighted $`V_0\in H^s`$ on the tails. For the latter use the estimate on translated strips with a fixed larger strip, with right side in $`H^{s-4}`$ and solution in $`L^2`$. Uniform ellipticity and smooth coefficient bounds follow from (7). Squaring and summing uses bounded overlap.

The model rates on angular degree $`j`$ are
$$
       \pm\sqrt{R_j},\quad\pm\sqrt{R_{j+m}},\qquad
                      R_i=h^2+(a-1)i(i-2)
$$
by Note [K1](K1-Coefficients.md) (7). For any fixed weight $`\nu`$ avoiding these rates on the allowed degrees, $`P_0:e^{-\nu t}H^s\to e^{-\nu t}H^{s-4}`$ is an isomorphism on the full cylinder on those degrees. Indeed time Fourier transform after conjugation gives four factors $`i\zeta-\nu+\rho`$ over the listed rates $`\rho`$. Their absolute product is comparable to $`(1+\zeta^2+j(j+m-2))^2`$ by linear growth at large $`j`$ and absence of zeros in the finitely many remaining degrees. This gives the claim by Plancherel. The stabilizer invariants have no degree one or two by Note [K1](K1-Coefficients.md) §2. Thus the only positive rate at most $`h+1/2`$ is $`h`$ in degree zero, since $`R_3-(h+1)^2=m^2-4>0`$.

Cut $`V_0`$ off to zero below a fixed starting time and extend to the full cylinder. If at the right end it is in $`e^{-\nu t}H^s`$ for $`0\le\nu<h`$, its cutoff $`P_0`$-image has weight $`\min(\nu+1,h+1/2)`$ in $`H^{s-4}`$ by (7), with commutator supported on a bounded strip. Increase $`\nu`$ in steps of at most one, avoiding $`h`$, until reaching $`h-1/4`$, then take a last step to $`h+1/2`$. Comparing inverses at the old and new weights, their difference is a homogeneous solution. In each harmonic, integrability with the smaller weight at $`+\infty`$ and the larger at $`-\infty`$ allows only rates strictly between the two. Hence all steps before the last gain weight with no term extracted. At the final step only $`\gamma e^{-ht}`$ occurs. Thus
$$
              V_0=\gamma e^{-ht}+e^{-(h+1/2)t} V,\qquad V\in H^s,
$$
as required. Invariance makes $`\gamma`$ common to all ends. This proves surjectivity of the restriction of (5). Injectivity follows from the weak space, and the bounded inverse theorem gives the stronger isomorphism.

## 5. The comparison family and its pressure

For small $`v\in\mathcal X`$, write $`q=p+v`$. In (6) the leading correction gives $`C+\gamma>0`$. Sobolev embedding on the cylinders and the core yields $`q\in C^2`$ everywhere on the sphere and $`A_q>0`$ off the poles. Indeed the dimensionless pole Hessian remains uniformly positive and $`q_c\ge1`$ near each pole. There $`n\cdot(n+x)=1`$ strictly dominates all other wall terms, and away from these neighborhoods the wall constraint for $`p`$ has uniform slack. The nonnegative ambient Hessian off zero and positivity on opposite rays guarantee convexity of the homogeneous extension. Thus $`q`$ is a feasible gauge of the form (1) with leading coefficient $`C+\gamma`$, since the base error $`O_*(r^{a+1})`$ divided by $`r^b`$ belongs to $`H^s`$.

Let $`\mathscr R(q)`$ be the free Euler density determined by the left hand side of (2) on compact free tests. On an end it is
$$
  \mathscr R(q)^\sharp=r^m\{\partial_i\partial_j
         (q_c^{-m}DF(D^2q_c)^{ij})-m q_c^{-m-1}F(D^2q_c)\}.              \tag{8}
$$
It depends real analytically on $`v`$ into $`\mathcal Y`$. In detail,
$$
 r^{2-a}D^2 q_c=(C+\gamma)a(I+(a-2)\theta\otimes\theta)
                                  +r^{b-a}W,\quad W\in H^{s-2}.
$$
Thus $`r^{m-2}q_c^{-m}DF(D^2 q_c)`$ equals the stress for the displayed leading matrix plus $`r^{b-a}`$ times an $`H^{s-2}`$ matrix, analytically in $`v`$. For these operations $`H^{s-2}`$ is a multiplication algebra. Smooth bounded factors with bounded derivatives through order $`s-2`$ act on it. On a sufficiently distant tail, after factoring out the fixed invertible leading matrix at $`C+\gamma`$, the decaying correction is small in this algebra, so the power series for inversion and the determinant power converge, retaining one decaying factor in each correction. On the compact remainder use expansions about the smooth uniformly positive base fields. Apply the same reasoning to scalar powers of $`q_c`$. The leading stress contribution to (8) vanishes off zero by the radial model equation of Note [K1](K1-Coefficients.md) §2. Two physical derivatives consume two powers of $`r`$ and two Sobolev orders since $`r\partial_{x_i}`$ is a smooth bounded combination of cylinder derivatives. All remaining stress terms therefore give $`r^{b-a}H^{s-4}`$. The scalar term carries the factor $`r^{m+a-m}=r^a`$. This proves the analytic mapping property. The same operations in the area integral with integrable radial factor $`r^a\,dt`$ show real analyticity of $`J(p+v)`$ and justify differentiation in this space.

Apply the analytic implicit function theorem at zero to
$$
          (v,\xi)\mapsto
          (\mathscr R(p+v)-\textstyle\sum_i \xi_i\ell_i,\ \ell(v)).
$$
Its value is zero by free stationarity and its derivative is (5) on the strong spaces. Prescribing $`(0,k)`$ gives $`p(k)=p+v(k)`$ and $`\Lambda(k)=\xi(k)`$. Differentiating at zero and using the basis of $`L`$ dual to $`\ell`$ in (5) shows $`Dp(0)\mathbb R^l=L`$. This proves B2 and (2) on compact free tests, including noninvariant ones by averaging.

In a pole chart the stress is
$$
 q_c^{-m}DF(D^2 q_c)=\beta L_k r^{2-m}
 [\theta\otimes\theta+(a-1)(I-\theta\otimes\theta)]
                +O(r^{2-m+1/2}),\qquad
 L_k=(a C(k))^{-2/(m+2)}(a-1)^{\beta-1}.
$$
The integral in (2) is absolutely convergent against $`C^2`$ variations. Multiply the chart representative of $`v`$ by a smooth cutoff $`\chi_\epsilon(x)=\chi(|x|/\epsilon)`$ with value one near zero and vanishing beyond radius $`\epsilon`$. In the derivative annulus, replacing $`v_c`$ by $`v(n)`$ and ignoring terms with at least one derivative on $`v_c`$ costs $`O(\epsilon)`$ with the leading stress. The stress error costs $`O(\epsilon^{1/2})`$, and the scalar integral vanishes in the limit. The only surviving contribution is
$$
 \beta L_k |\mathbb S^{m-1}| v(n)
      \int_0^\infty \{r\chi_\epsilon''+(m-1)(a-1)\chi_\epsilon'\}\,dr
                  =-c(k)v(n).
$$
Here primes denote radial derivatives. The complement is a compact free test, and the moment densities vanish near the poles. This proves (2), first for smooth tests and then all $`C^2`$ tests by approximation. Differentiating $`J(p(k))`$ and using $`\ell(Dp(k))=I`$ and the constant pole values gives $`\Lambda(k)=\nabla_k J(p(k))`$. Finally at $`k=0`$ the free equation gives $`\Lambda(0)=0`$, and testing (2) with $`p`$ gives $`-|E|c(0)=(m\beta-m)J(p)`$ by homogeneity.

Testing (2) with $`p(k)`$ also gives $`|E|c(k)=(m-m\beta)J(p(k))+\Lambda(k)\cdot\ell(p(k))`$. The derivative $`D\Lambda(0)`$ vanishes by (5) applied to the derivative in the implicit construction, since $`Dp(0)`$ lands in the kernel. Thus $`Dc(0)=0`$ by this formula and $`\Lambda(0)=0`$. The nonzero power of $`C(k)`$ in the explicit expression for $`c(k)`$ gives $`DC(0)=0`$.

## 6. Inputs and limits

* Note [C1](C1-Contacts.md), for symmetry and contact geometry in every dimension in the statement.
* Note [G1](G1-FreeRegularity.md), G2 via §2A using Note [Lat-R2](Lat-R2-Gauges.md) R7.
* Note [H1](H1-ContactAll.md), H1, the common leading graph coefficient. Its level-method attribution to the OpenAI affine Bernstein preprint via Note [T1](T1-Tangent.md) applies here.
* Note [K1](K1-Coefficients.md), K1 graph expansion and §2 (6)–(7) for the frozen pairing, polynomial and invariant-sector rates.
* Note [A1](A1-Analytic.md), §§2–7 for the four-dimensional cube antecedent to this argument. The dimension-dependent powers, symmetry group, orders of regularity, repeated weight improvement and pressure have been given above.

The degree-one affine slope in physical coordinates has cylinder rate $`1-h<0`$, already excluded by the energy space. The other degree-one rate $`h-1>0`$ would complicate weight improvement without invariance, and degree two would give additional modes at $`h`$. This is why the full-kernel symmetry argument precedes the change of weights.

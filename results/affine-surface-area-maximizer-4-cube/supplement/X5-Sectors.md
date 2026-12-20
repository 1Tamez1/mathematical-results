# Note X5. Affine area in sectors of one contact cap

## 1. Statements

Use the original centered cube or regular simplex $`K`$ of inradius one, $`d=m+1\ge4`$, and the compact family $`\mathcal S`$ of all bodies of first-order stationarity in Note [J1](J1-Stationary.md) (1). In particular all global maximizers of generalized affine area in $`K`$ are included. Fix one facet normal $`n`$, and put
$$
  a=m^2/2,\quad p_*=a/2,\quad b=a-1,\quad \beta=1/(m+2),\quad
  \lambda_j=p_*+\sqrt{p_*^2+b j(j-2)},\quad \delta_j=\lambda_j-a .
$$
Here $`b`$ is the contact exponent minus one. For $`M\in\mathcal S`$ use the inward graph $`(1-u_M(x))n+x`$ at $`n`$, with $`x\perp n`$. Its leading coefficient $`C=C_M>0`$ and area coefficient $`L=L_M`$ are those of Note [J1](J1-Stationary.md),
$$
    u_M(x)=C|x|^a+O_*(|x|^{a+1}),\qquad
    L=(aC)^{m\beta-1}b^\beta
      =\frac{(m^2-2)\Omega(M)}{(m-2)|E|\,|\mathbb S^{m-1}|},
$$
where $`E`$ is the set of facet normals and stars allow all fixed angular and $`r\partial_r`$ derivatives, $`r=|x|`$.

On the unit tangent sphere $`\mathbb S^{m-1}`$, define
$$
 A_M(t,\theta)=\int_0^{R_M(t,\theta)}
       (\det D^2u_M(r\theta))^\beta r^{m-1}\,dr,\qquad
                 u_M(R_M(t,\theta)\theta)=t .                             \tag{1}
$$
For $`t>0`$ sufficiently small this is the angular density of affine area on the cap $`X\cdot n\ge1-t`$, by the graph formula. Write $`A_M^\gamma(t,\theta)`$ for its integral over the spherical ball of center $`\theta`$ and angular radius $`0<\gamma<\pi`$, an actual sector area. The angular density has leading term $`Lt`$.

We consider two kinds of increments $`\Delta`$, with size $`D`$.

* A difference for distinct $`M,N\in\mathcal S`$, taking $`N`$ minus $`M`$, with $`D=d_H(M,N)`$.
* A first derivative at $`M`$ with nonzero gauge velocity $`v`$ in the full energy kernel of $`Q_M`$ in Note [J2](J2-Critical.md), with $`D=\|v\|_{\mathcal E}`$ for its fixed energy norm. Use the fixed-wall Note [J2](J2-Critical.md) family to realize the derivative. This does not require the perturbed bodies to be stationary. We show below that the derivative depends only on $`v`$.

**X1.** If the two areas in a difference are unequal then the leading term of $`\Delta A(t,\theta)`$ is $`(L_N-L_M)t`$. For all other increments, including every kernel derivative, some $`j\ge3`$ and nonzero $`Y=Y_j+Y_{j-m}`$ occur with
$$
 \begin{split}
 \Delta u(r\theta)&=r^{\lambda_j}Y(\theta)+O_*(r^{\lambda_j+\epsilon}),\\
 \Delta A(t,\theta)&=
   \beta L(t/C)^{\lambda_j/a}
       \left[\left(-2-\frac{mj}{\lambda_j}\right)Y_j(\theta)
                  +\left(-2+\frac{m(j-2)}{\lambda_j}\right)Y_{j-m}(\theta)\right]
                      +O(t^{\lambda_j/a+\epsilon'}).                     \tag{2}
 \end{split}
$$
The exponents $`\epsilon,\epsilon'`$ are positive. Each $`Y_l`$ is an invariant spherical harmonic of degree $`l`$ under the facet stabilizer, set to zero for negative $`l`$. Both multipliers in brackets are strictly negative. The index is bounded uniformly for the wall. It starts at $`4`$ for the cube if $`m\ge4`$.

**X2.** Fix a mirror $`V\subset n^\perp`$ of a coordinate reflection for the cube or a transposition for the simplex. Take any nonempty relatively open patch of its unit sphere. For every aperture $`\gamma`$ outside a countable exceptional set in $`(0,\pi)`$ there is one finite nonempty list of centers $`\theta_i`$ in this patch and height factors $`s_i\in(1,2)`$ for which
$$
       c t^B D\ \le\ \max_i|\Delta A^\gamma(s_i t,\theta_i)|
                        \ \le\ c' t D                                    \tag{3}
$$
for both kinds of increments and all sufficiently small $`t>0`$. One may take the pairs from any prescribed dense subset of the product. The constants $`B,c,c'>0`$ and the threshold may depend on the fixed choices. The centers alone lie in the mirror. The sectors extend in the full tangent sphere.

**X3.** Suppose some $`M\in\mathcal S`$ has $`\Omega(M)<A(K)`$, the global maximum in $`K`$, and no full-dimensional polytope $`H\subseteq K`$ invariant under the full symmetry group $`G`$ of $`K`$ has two global maximizers. Then at $`M`$ some full energy kernel derivative has $`j=m`$ in (2), and
$$
              Y=Y_m+Y_0\ge0,\qquad Y_0>0 .                               \tag{4}
$$
For this derivative the **total** area in every sufficiently small contact cap strictly decreases to first order at fixed height. In the cube with $`m`$ odd, including dimension four, $`Y_m=0`$ and the angular density decreases strictly in every direction in these caps. The same derivative works at all facet contacts after symmetry. Thus, for example, if the full kernel has no member with (4) and the indicated leading order at a nonglobal stationary $`M`$, a full-dimensional $`G`$-invariant polytope contained in $`K`$ has a global tie. This is a sufficient test, with no nonglobal stationary example supplied.

## 2. Leading terms for graphs and the energy kernel

We give details of passing beyond the global-maximizer scope of Note [K1](K1-Coefficients.md). Put $`\mathcal D`$ equal to the locally finite set of nonempty sums of $`\delta_j`$, allowing repetitions and using $`j\ge4`$ in the cube when $`m\ge4`$, otherwise $`j\ge3`$. All its elements exceed one. Note [J1](J1-Stationary.md) §4 gives the power-saving start Note [K1](K1-Coefficients.md) (8) on the normalized graphs $`u_M/C_M`$, uniformly with differences divided by Hausdorff distance. Note [J1](J1-Stationary.md) also gives the free affine maximal equation with smooth annular control. Thus the remainder extraction Note [K1](K1-Coefficients.md) §3 after (8) gives, to every order $`T>0`$ outside $`\mathcal D`$,
$$
 r^{-a}u_M(r\theta)=C_M+\sum_{\delta\in\mathcal D,\ \delta<T}
     r^\delta U_{\delta,M}(\theta,\log r)+O_*(r^T).                      \tag{5}
$$
Coefficients are spherical polynomials with polynomial dependence in the log, bounded degree at each order. They are uniformly Lipschitz in the body and the remainders satisfy the same Lipschitz estimate with the factor $`r^T`$. Indeed the normalized graphs have common coefficient one and the same analytic equation (9) there, and multiplication back by $`C_M`$ preserves the bounds by Note [J1](J1-Stationary.md) (3). We recall the extraction step for the linearized case below.

Use the common moment charts of Note [J3](J3-Saddles.md) §2 at fixed original planes, with $`P=P(k,0)`$, $`k=\ell(P)`$, $`V_0(k)=\Omega(\{P\le1\})`$. Their moments are smooth densities supported off the poles. By the splitting there and Note [J2](J2-Critical.md) §§2–3, at a stationary body with moment $`k`$ the map $`DP(k)`$ identifies $`\ker D^2V_0(k)`$ with the full kernel of $`Q_M`$. In fact the kernel is orthogonal for $`Q_M`$ to $`\ker\ell`$, where $`Q_M`$ is strictly negative. Use $`v=DP(k)e`$ for $`e\in\ker D^2V_0(k)`$.

The family has a leading common scalar gauge coefficient $`C(k)`$ at each contact, with $`C(k)=C_M`$ at the base, and the differentiated remainder after division by $`r^a`$ is $`O(r^{1/2})`$ through two cylinder derivatives by the strong spaces of Note [J2](J2-Critical.md) §3. As in Note [X4](X4-SupportTest.md) §3, the pressure coefficient in Note [J2](J2-Critical.md) (6) at each contact is a positive constant times $`C(k)^{-2/(m+2)}`$. Its product by $`|E|`$ equals $`dm V_0(k)/(m+2)+\nabla V_0(k)\cdot k`$, by testing (6) with $`P`$. Differentiating along $`e`$ gives $`DC(k)e=0`$, since $`\nabla V_0(k)=0`$ and $`D^2V_0(k)e=0`$. Only the kernel equation in the chosen direction is needed, even with positive index elsewhere.

Writing $`p=p_M,\ X=(1-u_M(x))n+x`$, we have
$$
                 \phi(x)=\Delta u(x)=v(X)/\partial_n p(X).
$$
This follows from $`P(X)=1`$ along the moving graph. Near zero the denominator is bounded away from zero and tends to one. Hence $`\phi=O(r^{a+1/2})`$, with the corresponding scaled derivative bounds through order two by homogeneity. The Note [J2](J2-Critical.md) local chart based at $`M`$ gives the same formula, since the argument uses only the gauge velocity. In particular $`\phi`$ is invariant under the stabilizer.

The graph velocity solves the exact linearized equation with Hessian pairing Note [K1](K1-Coefficients.md) (6) on punctured patches. Indeed one can test $`Q_M(v,\cdot)=0`$ by arbitrary smooth compact free graph tests, using their induced gauge velocities. The term from the mixed change of coordinates is supported on the free patch and pairs to zero with the first variation. Equivalently differentiate the chart first-variation identity Note [J2](J2-Critical.md) (6) on these tests, using $`D^2V_0(k)e=0`$ and free support. Normalized strip interior estimates give the bounds on $`\phi`$ through any fixed cylinder derivative order, since the base has uniform scaled ellipticity and smooth bounds. Analyticity and nonvanishing on every open free patch follow from Note [J3](J3-Saddles.md) §3 for $`v`$, and from the formula for $`\phi`$.

For clarity the expansion of $`r^{-a}\phi`$ is (5) with zero constant and with linear coefficients in $`v`$, uniformly bounded with remainders for $`\|v\|_{\mathcal E}\le1`$. On normalized graphs of leading coefficient one, differentiate the equation $`\mathcal P q=\mathcal N(q)`$ of Note [K1](K1-Coefficients.md) (9), with $`q=r^{-a}u_M/C_M-1`$. The unknown $`z=r^{-a}\phi/C_M`$ then has right side $`D\mathcal N(q)z`$, with coefficients $`O_*(r)`$ having the expansions from (5). Start at order $`1/2`$. At any attained remainder order $`\sigma\notin\mathcal D`$, replacing $`z`$ in this right side by the previous finite expansion costs $`O_*(r^{\sigma+1})`$. Expand the resulting products to an order strictly beyond the next desired $`\tau\notin\mathcal D,\ \sigma<\tau<\sigma+1`$. Subtract earlier terms and solve each explicit forcing between $`\sigma,\tau`$ by a log polynomial at the same rate. On each harmonic this is just inversion of constant-shift first derivatives on polynomials, with integration in case of zero shift.

After subtracting these solutions and cutting off to zero to the left on the cylinder $`-\log r`$, invert the remaining equation on the full cylinder at weight $`r^{-\tau}`$. The inverse factors integrate in the decaying direction with bounds $`1/|\rho-\tau|`$ at
$`\rho=\pm\sqrt{p_*^2+b j(j-2)}-p_*,\ j=l,l+m`$ in degree $`l`$, by Note [K1](K1-Coefficients.md) (7). Only invariant degrees occur, so the denominators are bounded away from zero. Rapid harmonic decay via angular derivatives gives the same estimates in each fixed derivative order. The homogeneous difference carries just the finitely many rates between the weights by the bounds at both ends. Their coefficients are bounded by extraction on a compact strip. This gives the induction, with uniformity following from the compact base family, uniform strong chart estimates and $`e=\ell(v)`$. No assertion about differentiating an unspecified asymptotic remainder is needed.

These estimates for increments divided by $`D`$ have a useful compactness property. From any sequence take convergent stationary bases. For kernel increments normalize $`v`$ in energy and pass to convergent unit-kernel data along a subsequence. Indeed $`e=\ell(v)`$ is bounded and bounded away from zero by the uniform strong chart bounds, the charts are continuously differentiable into the energy space for gauge differences at fixed planes, and $`D^2V_0`$ is continuous. The limit has unit energy norm. For differences with coalescing bodies the same argument gives a nonzero limiting kernel vector for the normalized difference. More explicitly the difference of the moments divided by $`D`$ has a nonzero subsequential limit by the Note [J3](J3-Saddles.md) bi-Lipschitz estimates. Since the gradients vanish at both parameters, their difference shows that this limit is in the Hessian kernel. The fixed-coordinate chart gives the gauge limit by differentiation. For separated limits simply retain the limiting difference. These limit identifications pass to graphs on fixed annuli by the graph formula or the implicit equation. In particular all normalized increments have a subsequence converging there in values to a nonzero increment, up to constant normalization. Boundedness in all scaled derivatives suffices then for local smooth convergence. In (5) take limits also in the countable coefficient list by diagonal extraction. Their uniform remainder bounds carry over, identifying the limiting coefficients by uniqueness of power and log expansions.

For a distinct pair of equal area the graph difference cannot vanish on an open patch. This follows by free analyticity, passing to support on an open set by strict positive curvature, and connectedness of the punctured normal sphere. The corresponding kernel assertion was shown above. No such graph increment vanishes to infinite order at zero, by the energy argument Note [K1](K1-Coefficients.md) §4 after its compactness extraction. To spell out the inputs, the equation is either its averaged Hessian pairing (6) between two graphs with the same leading coefficient, or the exact linearized pairing at one graph. The normalized base matrices converge to the common model with errors $`O_*(r)`$ by Note [J1](J1-Stationary.md) (4). Scalar normalization by $`C_M`$ does not affect the homogeneous equation. The distinct-pair midpoint error estimate in K1 §4 therefore applies, and the linearized case has no midpoint error. The coupled system K1 (11) and its frequency estimate use only this pairing, these coefficient bounds, $`m\ge3`$, and hypothetical decay of all orders. They exclude that decay unless the increment vanishes on a tail. This would give the forbidden open agreement or open vanishing. Thus at a first term of (5) the limiting operator annihilates the corresponding exponential times log polynomial. Its distinct roots in each degree exclude logs there, and its two branches give precisely $`j,j-m`$ in (2). For unequal areas the first difference is already in $`C_M`$. The leading index is bounded uniformly in the equal-area and derivative cases, since otherwise the compactness just proved would give a nonzero limit with all coefficients zero. The equal-area condition is closed in a separated limit by Note [J1](J1-Stationary.md).

## 3. Response of the angular area

Writing $`F=(\det D^2u_M)^\beta`$, the leading term of $`F`$ is $`F_0 r^{a-m}`$ with $`F_0=(aC)^{m\beta} b^\beta`$. The normalized $`F/r^{a-m}`$ has the expansions and bounds in (5) by positivity of the scaled Hessian, taking its determinant and then an analytic power near the leading scalar. Integrating with the radial Jacobian to a variable radius $`R`$ gives $`R^a`$ times an expansion of the same kind at $`R`$, since all integrals have strictly positive cumulative exponent. At height $`t`$, $`R/t^{1/a}`$ is determined near $`C^{-1/a}`$ by (5) with $`r=R`$, and the derivative of the leading scaled height with respect to that variable is strictly positive uniformly. Thus substitution by powers and log polynomials gives, for $`T`$ as in (5),
$$
 A_M(t,\theta)=L_M t+\sum_{\delta<T,\ \delta\in\mathcal D}
       t^{1+\delta/a}A_{\delta,M}(\theta,\log t)+O(t^{1+T/a}).            \tag{6}
$$
All coefficients again have the bounded degree, uniform and Lipschitz properties, and the remainder is Lipschitz with the displayed order. Explicitly one takes $`R=t^{1/a}y`$ on a fixed buffered annulus. Solve for each next coefficient of $`y`$ by division by $`aC(C^{-1/a})^{a-1}`$, using the Taylor expansion near $`C^{-1/a}`$. The residual at the approximate root is $`O(t^{T/a})`$ in the scaled equation, also for differences divided by distance, by the product rule and (5). The actual $`y`$ is uniformly Lipschitz by the scaled derivative bound from below. The error is the residual divided up to sign by the averaged scaled derivative, which is Lipschitz and uniformly positive by (5), proving the same error bounds for $`y`$. This justifies the substitutions. The leading area is $`F_0 t/(aC)=L_M t`$.

For derivatives, differentiate (1) under the integral with $`\Delta F=\beta F\operatorname{tr}((D^2u_M)^{-1}D^2\phi)`$ and $`\Delta R=-\phi(R\theta)/\partial_r u_M(R\theta)`$. The graph estimates through order two along the chart give uniform integrable domination by $`O(r^{a-1})`$ including the radial Jacobian. They follow from the strong expansion of Note [J2](J2-Critical.md) and the graph implicit equation. The expansions in §2 thus give (6) for the derivatives with zero leading $`t`$ coefficient and uniform bounds after normalization. These expressions depend only on $`v`$, and the same compactness argument as for (5) applies to normalized coefficients in (6). In particular the limits of area increments at fixed $`t`$ are the indicated increments for the limiting data. For coalescing pairs one can integrate the derivative on the short moment segment, using the same uniform domination.

To calculate the first contribution, take one term $`r^\lambda Y_l`$ of the leading graph increment. The Hessian calculation of Note [K1](K1-Coefficients.md) §2 gives relative determinant-power velocity
$$
           \frac{\beta}{aC} r^{\lambda-a}
            T_\lambda Y_l,\qquad
           T_\lambda=\lambda(\lambda-1)/b+(m-1)\lambda-l(l+m-2)
$$
to leading order. The endpoint change is $`-R^{1+\lambda-a}Y_l/(aC)`$ to leading order. For an equal-area difference the very same calculation follows by integrating the derivative along the segment of the two graph functions on the common patch. Each intermediate graph has the same leading term and a strictly positive scaled Hessian. All error terms have a positive power saving by §2. Integrating radially and adding the endpoint term gives
$$
          L (t/C)^{\lambda/a}\big(\beta T_\lambda/\lambda-1\big)Y_l .
$$
Using $`\lambda(\lambda-a)=b j(j-2)`$, the parenthesis equals
$$
    \beta\left(-2+\frac{j(j-2)-l(l+m-2)}{\lambda}\right).
$$
This gives exactly (2), and $`2\lambda>m(j-2)`$ since $`4b>m^2`$ and $`j>2`$. Both factors are strictly negative, so the first discrepancy cannot disappear. This proves X1.

## 4. Finite sectors

Averaging a harmonic $`Y_l`$ over an angular ball and dividing by its volume multiplies it by a scalar depending on $`l,m,\gamma`$, real analytic on $`0<\gamma<\pi`$ and tending to one as $`\gamma\to0`$. Indeed the polar spherical mean at radius $`s`$ centered at $`\theta`$ solves
$$
 (\sin^{m-2}(s)U')'=-l(l+m-2)\sin^{m-2}(s)U,\qquad U(0)=Y_l(\theta),\
 U'(0)=0
$$
by integrating the spherical Laplacian in polar coordinates. Uniqueness among smooth means at zero follows by integrating twice, since the sup norm of a difference with zero initial data on a short interval of length $`h`$ is bounded by $`O_l(h^2)`$ times itself. Continue by the ordinary linear equation and integrate once more with the polar weight for the ball mean. Excluding the zeros of these nontrivial analytic scalar functions in the countably many degrees ensures that every degree survives.

Integrate (6) over the angular ball and restrict its center to the unit sphere of $`V`$. Each first discrepancy remains nonzero there. For the leading constant this is immediate. The other first terms are still nonzero invariant combinations of the two degrees $`j,j-m`$, so use Note [K1](K1-Coefficients.md) §5. Its argument needs only invariance and these two degrees. Vanishing on the mirror would imply vanishing on a second orthogonal mirror in the orbit, with evenness across both. The first transverse polynomial at their intersection would have to be biharmonic and vanish with its first derivatives on both axes, impossible for an even nonzero homogeneous polynomial as computed there. Analyticity on the connected mirror sphere gives nonvanishing as a function also on the prescribed patch.

Consequently there is a fixed finite cutoff $`T\notin\mathcal D`$ such that the norm of the restricted sector coefficients in (6) up to this cutoff, including $`L_M`$ times the angular ball volume, has increment at least $`cD`$ for both kinds of increments. Otherwise a sequence of normalized increments defeating expanding lists would converge as in §§2–3 and have every coefficient zero on the mirror. This contradicts the preceding paragraph. Upper bounds follow directly from (6).

To pass to finite evaluations, include rate $`\delta=0`$ for the leading term. For each of the finitely many rates below $`T`$, take a basis of a finite-dimensional spherical polynomial space containing the respective angular coefficients on the mirror. Use all log powers through the degree bound at that rate. On the patch times $`1<s<2`$ the functions
$$
             s^{1+\delta/a}(\log s)^l e(\theta)
$$
for the corresponding basis functions $`e`$ are independent. Independence in $`s`$ follows by the distinct exponential rates in $`\log s`$ and independence of log powers, then use angular analyticity. Thus evaluations at a finite list bound the norm of this coefficient vector below. Such a list exists even from any prescribed dense subset by continuity and finite dimension. At height $`st`$, the coefficient transformation for each rate multiplies by $`t^{1+\delta/a}`$ and translates the log variable by $`\log t`$. The inverse translation costs at most a fixed power of $`1+|\log t|`$. Taking $`1+\delta_{\max}/a<B<1+T/a`$ for the highest retained rate leaves the uniform error $`O(D t^{1+T/a})`$ absorbable. The upper bound follows from (6). This proves X2, with a vacuous choice of any single site if there are no increments.

## 5. The conditional test

Assume the hypotheses of X3. By Note [X4](X4-SupportTest.md) X1 apply its support condition with any global maximizer as higher body, which is invariant by Note [J1](J1-Stationary.md). At $`M`$ the positive index is zero, and there is a nonzero kernel derivative for which the support velocity is nonpositive on a punctured neighborhood of each contact normal. In fact the closure of its positive set misses the finite pole set. At a graph point of outward normal $`z`$ close to $`n`$, $`z\cdot n>0`$. Its support velocity is $`-(z\cdot n)\phi(x)`$ by differentiating the supporting maximum. Thus $`\phi\ge0`$ on a punctured neighborhood of zero. It follows that $`Y\ge0`$ in (2) and its integral is positive. Only $`j=m`$ permits this since positive harmonic degrees integrate to zero. This proves (4). Integration of (2) gives the strict cap area sign by the strictly negative second factor. For a cube with odd $`m`$, central inversion on the tangent space is in the stabilizer and kills the odd harmonic $`Y_m`$, so the strict sign is uniform in direction. Invariance gives the assertions at all contacts.

## 6. Inputs and limits

* Note [J1](J1-Stationary.md), J1–2 and §4 for the original stationary graphs and (9) there.
* Note [K1](K1-Coefficients.md), §§2–5 for the graph equation, extraction, frequency estimate and mirror argument under the inputs checked here. The numerical labels of its powers agree with §1.
* Note [J2](J2-Critical.md), §§2–3 and J1–2 at the original wall.
* Note [J3](J3-Saddles.md), §§2–3 on common moments, the kernel and free analyticity, always at fixed original planes.
* Note [X4](X4-SupportTest.md), X1 for the conditional implication only and §3 for the pressure coefficient in Note [J2](J2-Critical.md) (6).

In the four-dimensional cube, (4) requires the radial first discrepancy at $`\lambda_3=(9+\sqrt{249})/4`$. With $`m=4`$ the cube action permits a quartic harmonic as well as a scalar at $`\lambda_4=4+\sqrt{72}`$. This explains why the sign after integration and the directional sign are distinguished. A full tangent sphere average would kill purely positive degrees, so that one measurement cannot be substituted in (3) by this proof. The list and the cutoff are existential. Neither uniqueness nor existence of a second stationary body is inferred.

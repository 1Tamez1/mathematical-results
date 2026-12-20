# Note Q4. Relative entropy and the affine area of an unconditional competitor

## 1. Statements

Let $`K=[-1,1]^d,\ d=m+1\ge4,\ \beta=1/(d+1),\ \alpha=1-\beta,\ b=\alpha-\beta=m\beta`$. Fix any body $`M`$ of first-order stationarity for generalized affine area in $`K`$, in the sense of Note [J1](J1-Stationary.md) (1). In particular all global maximizers are allowed. Compare it with any unconditional convex body $`N`$ with all axial intercepts one. Thus $`N`$ is invariant under the coordinate sign changes, contains the crosspolytope and lies in $`K`$. We impose no permutation symmetry or regularity on $`N`$.

On any such body $`L`$ of positive area let $`\rho_L`$ be the law of $`w_i=X_i Y_i`$ for $`X`$ sampled by affine area divided by $`\Omega(L)`$, where the outer normal $`Y`$ is normalized by $`X\cdot Y=1`$. These are the squares of the signed coordinates of Note [Q3](Q3-PlaneProjections.md). Reflection symmetry supplies independent uniform signs. We write $`{\rm Ent}(P\mid Q)=\int\log(dP/dQ)\,dP`$, infinite if $`P`$ is not absolutely continuous with respect to $`Q`$.

Use the open probability simplex $`\Sigma`$ with coordinates $`w_1,\ldots,w_m`$, $`w_d=1-\sum_{i\le m} w_i`$. Put
$$
  H(w)=\sum_i w_i\log w_i,\qquad
  F_L(w)=\max_{x\in L,\ x_i>0}\sum_i w_i\log x_i,\qquad
  G=H'',\qquad T_L=G^{-1/2}F_L'' G^{-1/2} .
$$
Primes denote coordinate derivatives. For $`0<T<I,\ 0\le S\le I`$ in the sense of symmetric matrices put
$$
 \begin{split}
 J(S,T)&=\operatorname{tr}(T^{-1} S-I)-\log\det(T^{-1}S),\\
 B(S,T)&=\alpha J(S,T)+\beta J(I-S,I-T).
 \end{split}
$$
Use $`+\infty`$ for the term with a zero determinant. Define $`\Phi_m(r)`$ for $`r>0`$ by $`r^2`$ if $`m=3`$, $`r^2/(1+\log^+(1/r))`$ if $`m=4`$, and $`r^{m/2}`$ if $`m>4`$, with value zero at zero.

**Q1.** If $`\Omega(N)>0`$, then
$$
 \boxed{\quad {\rm Ent}(\rho_M\mid\rho_N)+\log\frac{\Omega(M)}{\Omega(N)}
        =\int B(T_N,T_M)\,d\rho_M\ \ge\ c\,\Phi_m(d_H(M,N)).\quad}        \tag{1}
$$
Here $`c>0`$ is dimension-dependent. Both sides of the equality may be infinite. The order of the lower estimate is sharp for every fixed $`M`$, even restricting $`N`$ to be invariant under all signed permutations. The sharpness concerns the **sum** in (1). In particular, if $`\rho_N=\rho_M`$, any different $`N`$ has strictly smaller area. At an arbitrary area at least $`\Omega(M)`$, the relative entropy alone controls the displayed order.

**Q2.** There is a uniform $`c>0`$ with
$$
              c I\le T_M\le(1-c)I .
$$
For $`A=(F_M'')^{-1},\ B_*=(G-F_M'')^{-1},\ R=\alpha A-\beta B_*`$, one has
$$
 \int \left\{ R:f''+b\left[d f+\sum_{i=1}^m(1-d w_i)\partial_i f\right]\right\}d\rho_M
                       = b\sum_{i=1}^d f(e_i)                              \tag{2}
$$
for each smooth test on the closed simplex, and for $`f=F_N-F_M`$ also when $`N`$ has zero area. For any nonconstant list $`\theta=(\theta_1,\ldots,\theta_d)`$, put $`W=\theta\cdot w,\ z_i=\theta_i-\theta_d`$ for $`i\le m`$. The pushforward under $`W`$ of the signed measure $`(z^\top R z)\rho_M`$ has density
$$
       b\left[\sum_i(\theta_i-t)_+\,\Pr_M(W<t)
                  +\sum_i(t-\theta_i)_+\,\Pr_M(W>t)\right] .                 \tag{3}
$$
It is positive throughout $`\min\theta_i<t<\max\theta_i`$. This positivity is after projection. Also
$$
 \mathbb E_M\sum_i\log |X_i|
              =-d+\frac{1}{m}\mathbb E_M\operatorname{tr}
                            \big((I-T_M)^{-1}T_M\big).                    \tag{4}
$$

**Q3.** For any $`N`$ as in the opening, including zero area,
$$
      \int_\Sigma |T_N-T_M|^2\,d\lambda_0
                       \ge c\,\Phi_m(d_H(M,N)),                          \tag{5}
$$
where $`\lambda_0`$ is the law of coordinate squares on the uniform unit sphere. This estimate holds in fact with $`M`$ replaced by any other unconditional body with the same intercepts, with no change in the dimension-only constant. Use the Hilbert–Schmidt norm. The intercept constraint fixes the affine ambiguity of the two logarithmic supports.

## 2. Logarithmic coordinates

Use Note [Lat-L1](Lat-L1-LogBlocks.md) §1 with one coordinate per block. The continuous extensions to the closed simplex use the convention of omitting terms with zero weight. For the unique positive maximizing coordinates $`x_i=x_{L,i}(w)`$,
$$
 \ell_i(F_L)=\log x_i= F_L+(e_i-w)\cdot DF_L,\quad
      \mathcal L f=\sum_i\ell_i(f)=d f+\sum_{i\le m}(1-d w_i)\partial_i f .
$$
In coordinate expressions truncate $`e_i-w`$ to its first $`m`$ entries. Both $`F_L`$ and $`H-F_L`$ are convex, so $`F_L`$ is locally $`C^{1,1}`$ and $`0\le T_L\le I`$ a.e. Conversely a continuous $`F`$ with these convexities specifies an unconditional body and $`F(e_i)`$ are its log intercepts. For the bodies with intercepts one,
$$
 H\le F_L\le0,\qquad w_i\le x_i\le1,\qquad
 \|F_N-F_M\|_\infty\asymp d_H(M,N).                                      \tag{6}
$$
Indeed the extremal bodies by inclusion are the crosspolytope and the cube, the reciprocal conormal $`Y_i=w_i/x_i`$ has entries at most one by the intercepts, and order of log supports is inclusion. A constant shift of the support dilates the body by the exponential of that shift. For the last estimate use the common inner and outer balls and boundedness of the shifts.

Writing
$$
 \begin{split}
 d\lambda&=2^d\prod_{i=1}^d w_i^{\beta-1}\,dw_1\cdots dw_m,\\
 k_L&= \exp(b\,\mathcal L F_L)(\det T_L)^\alpha
                                              \det(I-T_L)^\beta ,
 \end{split}
$$
the affine area on the weight simplex is $`k_L\,d\lambda`$. This follows from the paired cone Jacobians of Note [Lat-L1](Lat-L1-LogBlocks.md) (67), with $`\det G=(\prod_i w_i)^{-1}`$. The formula includes arbitrary unconditional input bodies and the density integrates to $`\Omega(L)`$. The contributing points have all positive products $`w_i`$ almost surely for affine area. In particular $`\rho_L=k_L\lambda/\Omega(L)`$ when defined, $`0\le k_L\le1`$, and $`1+\sum_i|\log w_i|`$ is $`\lambda`$-integrable.

## 3. Uniform interior matrix bounds for the stationary base

We verify the nondegeneracy needed to vary both ways, including near simplex faces. In a positive orthant write $`X=x_M,\ Y_i=w_i/X_i`$. On tangent vectors at $`X`$ set
$$
         g=dX\cdot dY,\quad g_0=\sum_i (Y_i/X_i)\,dX_i^2,\quad
                        g_1=\sum_i (X_i/Y_i)\,dY_i^2 .
$$
Then
$$
     G[dw,dw]=g_0+2g+g_1,\quad F_M''[dw,dw]=g_0+g,\quad
                        (G-F_M'')[dw,dw]=g_1+g.                          \tag{7}
$$
Indeed $`dw_i=Y_i\,dX_i+X_i\,dY_i`$ and the Hessian forms are respectively the sums of $`dw_i`$ times $`d\log w_i,d\log X_i,d\log Y_i`$. The weight coordinates are regular there by Note [Q3](Q3-PlaneProjections.md) §2 or directly from $`g>0`$ and this formula.

On a compact free core we have $`g_0+g_1\le Cg`$, uniformly. Use Note [J1](J1-Stationary.md) and the compact free chart estimates of Note [J2](J2-Critical.md). The ratio $`Y_i/X_i`$ extends positively across each free mirror by gauge evenness and positive transverse curvature. At the pole $`e_d`$ use the inward graph $`X=(x,1-u)`$, $`Y=(Du,1)/(1-u+x\cdot Du)`$. For $`r=|x|`$ the estimates in Note [J1](J1-Stationary.md) (4) give $`D^2u\asymp r^{a-2} I`$, $`a=m^2/2`$, and $`g=D^2u[dx,dx]/(1-u+x\cdot Du)`$. For $`i\le m`$, $`Y_i/X_i\asymp r^{a-2}`$ uniformly, also very near mirrors by dividing the odd scaled gradient component using its differentiated estimate. Also $`|dY_i|\le C r^{a-2}|dx|`$ for $`i\le m`$, $`Y_d/X_d\asymp1`$ and $`|dX_d|+|dY_d|\le Cr^{a-1}|dx|`$. This proves the same comparison on the remaining caps. Now (7) gives the matrix bounds of Q2. In addition
$$
             d\rho_M\ge c\,d\lambda_0 .                                  \tag{8}
$$
In fact $`\lambda_0`$ has density proportional to $`\prod w_i^{-1/2}`$, and the ratio is proportional to
$`\Omega(M)^{-1}\prod (X_i/\sqrt{w_i})^b (\det T_M)^\alpha\det(I-T_M)^\beta`$.
Each $`Y_i/X_i`$ is bounded above and the areas are uniformly bounded.

## 4. A pressure identity and relative entropy

For smooth $`f`$ vanishing at all vertices or $`f=F_N-F_M`$, the log supports $`F_M+s f`$ define feasible bodies for **both** signs of sufficiently small $`s`$. For the rough case both normalized Hessians are bounded between zero and $`I`$ at the input bodies. The uniform interior margin of §3 therefore suffices even for negative $`s`$. In the smooth case $`G^{-1}=\operatorname{diag}(w_1,\ldots,w_m)-w'w'^{\,t}`$ is bounded, where $`w'`$ is the column of the first $`m`$ coordinates. Thus the same assertion holds with a test-dependent interval. The local Hessian inequalities give both convexities on the whole open simplex. The vertex values remain zero.

The Hausdorff displacement is $`O(|s|)`$ by (6). The area formula differentiates at zero by domination, since both matrices in its determinant factors stay uniformly positive, $`\mathcal L f`$ is bounded by $`C(1+\sum|\log w_i|)`$ and the exponential factor stays at most one. Stationarity in Note [J1](J1-Stationary.md) (1) forces the derivative to vanish. Dividing by $`\Omega(M)>0`$ gives (2) with zero right side. Subtract the affine interpolant of the vertex values for any smooth $`f`$, observing that $`\mathcal L`$ applied to an affine function yields the sum of the vertex values. This proves (2). For (3) apply it to $`f(w)=\psi(\theta\cdot w)`$. Taylor's formula from $`W`$ to each $`\theta_i`$ with integral remainder gives exactly (3) tested by $`\psi''`$. All smooth tests in that variable occur, and (8) gives the strict positivity. For (4) take $`N=K`$, so $`F_N=0`$, and use $`m\alpha=db`$.

At almost every $`w`$, put $`f=F_N-F_M`$. The log ratio of densities is
$$
        \log(k_M/k_N)
               = B(T_N,T_M)-[R:f''+b\mathcal L f] .
$$
This follows by subtracting the first-order log determinant terms, with $`+\infty`$ allowed at a vanishing $`k_N`$. The bracket is integrable against $`\rho_M`$ and its mean is zero by (2). This proves the equality in (1). On $`0<T<I`$ the Hessian of $`-\log\det T`$ tested on a symmetric $`D`$ is $`|T^{-1/2}DT^{-1/2}|^2\ge |D|^2`$. Hence $`B(S,T)\ge |S-T|^2/2`$, also for singular endpoints by the convention of §1. The lower bound in (1) follows from (8) and (5).

## 5. A spherical identity for logarithmic Hessians

For two arbitrary unconditional bodies with intercepts one write $`f=F_N-F_M`$, $`h(\xi)=f(\xi_i^2)`$. Use probability area $`d\sigma`$ on $`\mathbb S^m`$ in this section. We claim $`h\in H^2`$ and
$$
    \int_\Sigma |G^{-1/2} f'' G^{-1/2}|^2\,d\lambda_0
       =\frac{1}{16}\int_{\mathbb S^m}
              \left[(\Delta_S h)^2-2d\,|\nabla_S h|^2\right]\,d\sigma.     \tag{9}
$$
This is the logarithmic Bochner identity for the ball in these coordinates. We give the proof to include the boundary regularity.

First take $`f`$ smooth on the closed simplex. Use $`P=G^{-1}`$ and
$$
        Lf=P:f''+\tfrac12\sum_{i\le m}(1-dw_i)f_i ,
$$
where $`f_i=\partial_i f`$. Lifting to the sphere gives $`\Delta_S h=4Lf`$ and $`|\nabla_S h|^2=4\,P[Df,Df]`$, by differentiating the coordinate squares. Hence $`L`$ is symmetric for $`\lambda_0`$ with Dirichlet form $`P`$. With summation over $`1,\ldots,m`$, differentiate $`Lf`$ and integrate by parts to get
$$
 \begin{split}
 \int (Lf)^2\,d\lambda_0
  &=\int\left[-P_{lk}f_l\,L f_k
             -P_{lk} f_l(\partial_k P_{ij}) f_{ij}
             +\tfrac d2 P[Df,Df]\right]d\lambda_0\\
  &=\int\left[\operatorname{tr}(P f''P f'')
                        +\tfrac d2 P[Df,Df]\right]d\lambda_0 .
 \end{split}
$$
Indeed the differentiated coefficient terms cancel by full symmetry of $`P_{lk}\partial_k P_{ij}`$, from $`P=(H'')^{-1}`$. This proves (9).

To approximate the rough case, first evaluate $`f`$ at $`(w+\delta{\bf1})/(1+d\delta)`$ in full simplex notation. Then average small translations of this argument by vectors of sum zero and length at most $`\delta/(2(1+d\delta))`$, with a smooth probability kernel. The functions converge uniformly to $`f`$. The pulled back Hessian bound $`-G\le f''\le G`$ is preserved. Indeed for any tangent vector $`v`$ with coordinate sum zero the translated entropy form after pullback is
$$
  (1+d\delta)^{-2}\sum_i v_i^2/\widetilde w_i
                      \le\sum_i v_i^2/w_i ,
$$
where $`\widetilde w`$ is the translated argument. Taking standard rescalings of a fixed kernel, the Hessians converge at every interior Lebesgue point, since the averaging radii and shifts are $`O(\delta)`$ and the kernels are $`O(\delta^{-m})`$. Thus the normalized Hessians converge in $`L^2(\lambda_0)`$.

The lifts are even in every coordinate. Removing spherical harmonics of degrees zero and two leaves only degrees $`l\ge4`$, for which $`l(l+m-1)>2d`$. On these degrees the right side of (9) controls the squared $`H^2`$ norm by spherical harmonic expansion. The removed terms are affine functions of $`w`$ and their coefficients converge by uniform convergence. Applying (9) to the differences of approximations now gives $`H^2`$ convergence and proves (9).

## 6. Uniform norm at the sharp order

Write $`s=\|f\|_\infty`$, $`s>0`$. Denote by $`h_0`$ the lift with the degree zero and two terms removed. Since $`f(e_i)=0`$, the removed affine function on the simplex has supremum at most $`\|h_0\|_\infty`$. Thus
$$
           s/2\le\|h_0\|_\infty\le C s,\qquad
                          \|\nabla_S h_0\|_\infty\le C\sqrt{s}.             \tag{10}
$$
For the last estimate the removed terms cost $`O(s)`$, which suffices since $`s`$ is bounded by (6). To treat $`h`$, fix the relative proportions of the coordinates other than $`w_i=u`$. The restriction $`g(u)`$ satisfies $`|g|\le s`$, $`|g''(u)|\le 1/(u(1-u))`$ on $`0<u<1`$. These inequalities follow from the two convexities and hold as distributional bounds on each such line, including on faces. We have
$$
                 \sqrt{u(1-u)}\,|g'(u)|\le C\sqrt{s}.
$$
It suffices by reflection to consider $`u\le1/2`$. For $`s\le u`$, take a difference quotient over a length $`\sqrt{su}/2`$ towards smaller arguments and use the second derivative bound. For $`u<s`$ first bound the derivative at $`\min(s,1/2)`$ by a constant using the preceding estimate or a fixed interval, then integrate $`1/(u(1-u))`$. The bound follows from boundedness of $`\sqrt{x}(1+|\log x|)`$ on $`0<x\le1`$. In the interior, the $`i`$-th ambient component of $`\nabla_S h`$ equals $`2\xi_i(1-w_i)g'(w_i)`$. These bounds imply the Lipschitz estimate everywhere by continuity, joining points by arcs crossing only finitely many coordinate mirrors and taking limits. This proves (10).

On a spherical ball of radius $`r=c_0\sqrt{s}`$ about an absolute extremum, $`h_0`$ therefore has one sign with magnitude at least $`s/4`$. Take $`c_0`$ sufficiently small uniformly. In a bounded normal chart multiply $`h_0`$ by a cutoff equal to one there and pair with a smooth probability bump of scale $`r`$ on the ball. Its Euclidean $`H^{-2}`$ norm squared is at most
$$
 C\int_0^\infty \frac{t^{m-1}(1+rt)^{-2m}}{(1+t^2)^2}\,dt
   \le C'\begin{cases}
           1 & m=3,\\
           1+\log^+(1/r) & m=4,\\
           r^{4-m} & m>4 .
         \end{cases}
$$
Use the Fourier transform of the scaled bump and split at $`1,1/r`$, choosing $`r`$ below one. By duality $`s/4`$ is at most this norm times $`C\|h_0\|_{H^2}`$. Inserting (9) and the spectral gap from §5 proves (5).

For sharpness of (1) use smooth bumps of height $`t`$ inside a fixed ball compactly contained in the open simplex with disjoint permutation copies. Sum the copies. Add this perturbation $`f_t`$ to $`F_M`$. For $`m=3`$ use $`t`$ times a fixed bump. For $`m>4`$ take a smooth bump of radius $`A\sqrt{t}`$ with a large fixed $`A`$. For $`m=4`$ take a smooth cutoff equal to one near the center, supported in a ball of radius less than $`1/2`$, times
$$
                  t\,\frac{\log(1/(t+|x|^2))}{\log(1/t)}
$$
in coordinates about the center. For small $`t`$, $`\|f_t''\|_\infty`$ is sufficiently small by these choices, and $`\int |f_t''|^2dw\le C\Phi_m(t)`$. In the logarithmic case bound the uncut second derivative by $`Ct/((t+|x|^2)\log(1/t))`$ and integrate radially. The uniform matrix bounds ensure both convexities, with the same vertex values. This gives bodies of positive area at Hausdorff distance comparable to $`t`$ by (6). On the fixed patches the normalized area densities are bounded and $`B`$ has a quadratic upper bound on the matrix range used, proving the matching estimate.

## 7. Inputs and limits

* Note [Lat-L1](Lat-L1-LogBlocks.md), §1 including (66)–(67) for arbitrary unconditional bodies and the converse. No rank condition is used.
* Note [J1](J1-Stationary.md), (1), J1–2 and (4) for the original cube.
* Note [J2](J2-Critical.md), §§2–3 for uniform free charts.
* Note [Q3](Q3-PlaneProjections.md), §§1–3 for the signed coordinates, the free change of variables and the interpretation of the law.

For background on (7) and the smooth logarithmic Bochner identity see [Hu and Ivaki, §8, Proposition 8.2 and Theorem 8.10](https://arxiv.org/pdf/2606.04774v3#page=43). We derived the identities used here directly. The powers in §6 are also the familiar orders in Note [U1](U1-StabilityAll.md), §§4–6, where the comparison quantity is different. No entropy estimate for two arbitrary bodies is deduced from (5) without the stationary premise of (1). There is no uniqueness claim for the cube maximization problem.

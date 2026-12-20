# Note BM1. Prescribing the support pressure of affine area

## 1. Statements

Put $`m=d-1\ge2,\ \beta=1/(d+1),\ \alpha=1-\beta,\ b=m\beta,\ k=m\alpha=db>1`$. Use ordinary spherical area $`d\omega`$. For nonempty compact convex sets let
$$
             \Omega(L)=\int_{\partial L}\kappa_L^\beta\,dS,\qquad
             F(L)=\Omega(L)^{1/k},
$$
using a.e. generalized curvature and zero value on sets with empty interior. The support function is $`h_L`$. Write $`\mu(g)=\int g\,d\mu`$. Let $`\mathcal P`$ consist of all finite nonnegative Borel measures on $`\mathbb S^m`$ satisfying
$$
        \int n\,d\mu(n)=0,\qquad
        \operatorname{span}(\operatorname{supp}\mu)=\mathbb R^d .
$$
Use the weak topology against continuous tests. Use the Hausdorff topology on bodies. Walls throughout are compact convex bodies with interior.

Let $`\mathcal S`$ consist of the bodies with interior that are stationary in themselves in the sense of [AF3, F7](AF3-FlowStationarity.md), equivalently those with concave arrival time under inward affine normal flow. Stationarity in oneself means
$$
       \limsup_{V\to M,\ V\subset M,\ V\ne M}
              \frac{\Omega(V)-\Omega(M)}{d_H(V,M)}\le0 .
$$
This includes every global enclosed optimizer. At any $`M\in\mathcal S`$, AF3 gives the support pressure $`\lambda_M`$, the derivative of $`\Omega(W(h_M+t\psi))`$ at zero in smooth tests $`\psi`$, where $`W(g)=\{x:n\cdot x\le g(n)\ \forall n\in\mathbb S^m\}`$. For a smooth body with positive curvature, using $`H(g)=\nabla^2_S g+gI,\ B=H(h_M),\ D=\det B`$, the equation for given pressure is
$$
         \alpha\operatorname{cof} B:H(D^{-\beta})\,d\omega=\mu .
$$
Define $`\rho_M=\lambda_M/[k F(M)^{k-1}]`$. These derivatives are for the support function, with $`\rho_M`$ corresponding to $`F`$.

**B1.** The map $`M\mapsto\lambda_M`$ on $`\mathcal S`$ modulo translations is a continuous proper surjection onto $`\mathcal P`$. Use representatives with volume centroid zero. For $`\mu\in\mathcal P`$ the support constraint has value
$$
        J(\mu)=\min_{F(L)=1}\mu(h_L)
           =\left(\max_{\mu(h_L)=1} F(L)\right)^{-1}>0.                    \tag{1}
$$
Call any body of positive area attaining $`J(\mu)F(L)=\mu(h_L)`$ a budget optimizer. Every such body maximizes $`\Omega`$ in itself and satisfies $`\rho_L=\mu/J(\mu)`$. The solutions in $`\mathcal S`$ of $`\lambda_M=\mu`$ satisfy
$$
             \Omega(M)\ \ge\ [J(\mu)/k]^{k/(k-1)} .                          \tag{2}
$$
Equality is attained, exactly by the budget optimizers scaled to solve that equation. If the entire measure $`\mu`$ is in $`L^p(d\omega)`$, $`m\le p<\infty`$, these least-area solutions have support functions in $`W^{4,p}\cap C^{2,\eta}`$ for some $`\eta>0`$, with positive definite radii. For smooth density their supports are smooth. No positive lower bound on the density is required.

**B2.** On $`\mathcal P`$, $`J`$ is continuous, homogeneous of degree one and concave, with strict concavity between distinct rays. For a dense $`G_\delta`$ set of $`\mu`$ the minimizer in (1) is unique up to translation, equivalently there is just one least-area solution of the pressure equation up to translation.

**B3.** In each dimension there is a finite integer $`N_d`$ such that, on each fiber $`\lambda_M=\mu`$, the physical volume moments
$$
                z(M)=\left(\int_M x^\gamma\,dx\right)_{|\gamma|\le N_d}
$$
distinguish the volume-centroid-zero representatives. There are constants depending on $`\mu,d`$ such that any two such representatives $`M,V`$ satisfy, with $`\Delta=|M\triangle V|`$,
$$
 \Delta+\sqrt{\Theta_m(d_H(M,V))}\le C|z(M)-z(V)|,\qquad
 |\Omega(M)-\Omega(V)|\le C\Delta^2,                                        \tag{3}
$$
where $`\Theta_m(t)=t^m`$ for $`m>2`$, $`\Theta_2(t)=t^2/(1+\log^+(1/t))^2`$ for $`t>0`$, and $`\Theta_m(0)=0`$. In particular area is constant on continuous paths in such a fiber with bounded variation in volume moments.

The generic result concerns budget optimizers. The conclusions leave open whether the same pressure can have further stationary solutions, and whether every wall has a unique optimizer.

## 2. Variational construction

For $`\mu\in\mathcal P`$ set $`E_\mu(y)=\int |n\cdot y|\,d\mu(n)`$. This is a norm. Centering gives, for $`x,y\in L`$,
$$
             \mu(h_L)\ge\mu(h_{[x,y]})=\tfrac12 E_\mu(x-y).                 \tag{4}
$$
The cost is unchanged by translation. The lower norm bound is locally uniform in $`\mu`$, since weak convergence gives bounded masses and uniform convergence of the norms on the unit sphere by equicontinuity.

Normalize by $`\mu(h_L)=1`$ and translate to contain zero. This family is compact by (4) and Blaschke selection. We use classical upper semicontinuity of generalized affine area, including at thin limits, and $`\Omega(AL)=|\det A|^b\Omega(L)`$ for invertible linear maps. For the thin case one can enclose in bounded boxes of volumes tending to zero, apply the affine factor and use the uniform bound in the unit cube by Hölder. The latter follows from bounded ordinary area and total generalized curvature at most sphere area. See also Note [Compactness](Compactness.md) §1 with constant weight, included in the references below. Testing on a scaled ball gives a positive maximum. Degree-one homogeneity of $`F`$ implies (1).

In this argument a convergent sequence $`\mu_j\to\mu`$ admits the same compactness for its maximizers. Any subsequential limit has cost one and by upper semicontinuity has $`F`$ at least the subsequential upper limit of the values. The converse lower bound follows by rescaling a fixed maximizer for $`\mu`$ to cost one for $`\mu_j`$. Hence $`J`$ is continuous, and limits of maximizers are maximizers. Equivalently, the normalized minimizers in (1) are compact up to translations and have closed graph, locally in a common compact set after translation. Volume centroids vary continuously on bodies with interior.

For all $`L`$ we have $`J(\mu)F(L)\le\mu(h_L)`$. Equality at a positive-area $`M`$ implies $`M`$ maximizes in itself, by cost monotonicity on subsets. Apply the inequality to $`W(h_M+t\psi)`$, whose support is at most $`h_M+t\psi`$ for both signs of small $`t`$. This set has interior, by translation to an interior origin and comparison with balls. At $`t=0`$ there is equality. Hence AF3 (1) gives
$$
                  J(\mu)\rho_M(\psi)=\mu(\psi).
$$
Smooth tests determine the finite measures. AF3 gives $`\lambda_M(h_M)=k\Omega(M)`$ and vanishing linear moments throughout $`\mathcal S`$. Thus any solution of $`\lambda_M=\mu`$ satisfies $`J(\mu)\le kF(M)^{k-1}`$, with equality exactly for budget optimizers. The law $`\lambda_{sM}=s^{k-1}\lambda_M`$ for $`s>0`$ follows by rescaling Wulff perturbations. Since $`k>1`$, every budget optimizer has exactly one positive scale solving the equation.

For these solutions the regularity assertion follows from [NS1, N1](NS1-Nested.md) applied in their own walls. To make explicit the smooth case, first obtain $`C^{4,\eta'}`$ for some $`0<\eta'<1`$ from the Hölder-density conclusion. For $`w=D^{-\beta}`$ the displayed pressure equation is second order uniformly elliptic in $`w`$, with coefficients given by $`\operatorname{cof}B`$. If $`h_M\in C^{j,\eta'}`$, $`j\ge4`$, Schauder estimates give $`w\in C^{j,\eta'}`$. Differentiating $`\det B=w^{-1/\beta}`$ in coordinate charts and using the same positive principal coefficients gives $`h_M\in C^{j+1,\eta'}`$. Iteration proves smoothness.

## 3. Compactness of all solutions

For $`M\in\mathcal S`$ the lift $`\gamma`$ of $`\lambda_M`$ supplied by [AF3, F8](AF3-FlowStationarity.md) and [AF4, F10](AF4-RegularContacts.md) is supported on incident pairs $`(n,x)`$ of unit normals and points, with
$$
                        \int x\otimes n\,d\gamma=b\Omega(M) I .             \tag{5}
$$
Here $`\Omega(M)>0`$ by AF3. Thus $`\lambda_M`$ is spanning and belongs to $`\mathcal P`$. AF3 F7–8 imply its weak continuity. Indeed the dual $`C^2`$ convergence there implies weak convergence by uniform mass bounds on fixed ball ranges, using the test 1.

Fix $`\mu=\lambda_M`$, and put $`U_\mu=\{y:E_\mu(y)\le1\}`$. Then
$$
                2b\Omega(M) U_\mu\ \subseteq\ M-M\
                           \subseteq\ 2k\Omega(M) U_\mu .                     \tag{6}
$$
The right inclusion follows from (4). For the left, test (5) on $`v,y`$ after subtracting the midpoint of the range of $`x\cdot v`$, allowed by centering. This gives
$$
                b\Omega(M)|v\cdot y|\le\tfrac12 h_{M-M}(v) E_\mu(y).
$$
Take the supremum over $`U_\mu`$. With volume centroid zero the body $`M`$ contains $`2^{-d-1}(M-M)`$. In fact a homothetic half copy about any top point in direction $`v`$ has volume fraction $`2^{-d}`$ in the upper half of the width, so the centroid is separated from the lower support plane by at least $`2^{-d-1}`$ times the width. Apply this also to $`-v`$.

The class $`\mathcal S`$ is closed at limits with interior by [AF1, F2](AF1-AffineFlow.md), and is invariant under invertible affine maps. The latter follows directly from the definition of stationarity in oneself and the affine factor, since Hausdorff distances change by bounded factors. On any fixed range of inner and outer balls the area is bounded above and bounded away from zero in $`\mathcal S`$, by compactness, positivity and continuity from AF3.

For $`\mu`$ in a compact subset of $`\mathcal P`$, the sets $`U_\mu`$ have common positive inner and finite outer ball bounds by §2. Hence (6) and centering give such bounds on $`M/\Omega(M)`$. Its area is $`\Omega(M)^{1-k}`$. It follows that $`\Omega(M)`$ is bounded away from zero and infinity, so $`M`$ itself has common ball bounds. Compactness and weak continuity prove properness.

## 4. Generic uniqueness at the least area

Concavity and homogeneity follow by infimizing linear functions in (1). Equality in concavity for a strict combination of $`\mu_0,\mu_1`$ requires a simultaneous unit-$`F`$ minimizer $`L`$ by attainment. Then
$`\mu_0/J(\mu_0)=\rho_L=\mu_1/J(\mu_1)`$ by §2. This proves strictness between distinct rays.

Write $`\mathcal L(\mu)`$ for the minimizers in (1) with volume centroid zero. For $`\eta\in\mathcal P`$ the right derivative of $`J(\mu+t\eta)`$ at $`t=0`$ is
$$
                   \min_{L\in\mathcal L(\mu)}\eta(h_L).
$$
Testing with these $`L`$'s gives the upper bound. Testing the cost at $`\mu`$ with minimizers at $`\mu+t\eta`$ and using compactness from §2 gives the lower bound. At each $`t>0`$ the left derivative is correspondingly the maximum for $`\mathcal L(\mu+t\eta)`$. Thus, except at countably many $`t>0`$, the oscillation of $`\eta(h_L)`$ over this minimizing family is zero. At $`\mu`$ this oscillation is an upper semicontinuous function of $`\mu`$ by §2. Its zero set is therefore a dense $`G_\delta`$.

Take a countable dense family of continuous functions on the sphere orthogonal in $`L^2(d\omega)`$ to all linear functions, dense in uniform norm in this subspace. Such a family is obtained by projecting away the linear functions from a countable dense family. Add a sufficiently large constant separately to each member to make it strictly positive, and use these functions and 1 as densities of $`\eta`$. All resulting measures belong to $`\mathcal P`$. If two supports have equal integrals for every such test, their difference is linear, by subtracting constants and then using density. Intersection of the dense $`G_\delta`$'s for these tests gives exactly the desired uniqueness set. Baire applies since the cone of centered finite positive measures is completely metrizable in the weak topology on a compact metric space, and the spanning condition is relatively open by §2.

## 5. Finite coordinates and checks

We normalize (6) uniformly over all data. Choose an invertible linear $`T`$ sending $`U_\mu`$ between the unit ball and the ball of radius $`d`$ about zero. For example send $`d`$ vectors in $`U_\mu`$ maximizing the absolute determinant to $`\sqrt d`$ times the coordinate vectors. The resulting body contains their symmetric convex hull and lies in the coordinate cube of radius $`\sqrt d`$ by maximality. Thus $`TM/\Omega(M)`$ after centering has ball bounds depending only on $`d`$. As in §3,
$$
   \Omega(TM/\Omega(M))=|\det T|^b\Omega(M)^{1-k}
$$
is bounded above and away from zero dimensionally. It follows that the common map
$$
                         A=|\det T|^{-b/(k-1)}T
$$
takes all centered members of the fiber to fixed dimensional ball bounds. Their transformed pressures still agree. Indeed for any invertible $`A`$ and test $`\psi`$,
$$
 \lambda_{AM}(\psi)=|\det A|^b\int |A^{-t}n|\,
                     \psi(A^{-t}n/|A^{-t}n|)\,d\lambda_M(n),
$$
by pulling back Wulff perturbations, where $`-t`$ denotes inverse transpose.

Apply [WD2, W6](WD2-PressureMoments.md) on the normalized range, writing $`M,V,\mu`$ temporarily for the transformed bodies and their common pressure. Its left side equals
$$
             \Omega(V)-\Omega(M)-\mu(h_V-h_M)
                           =(1-k)(\Omega(V)-\Omega(M)).
$$
Adding the estimate to its reverse yields the first inequality in (3) for the degree from W6, which depends only on dimension here. Keeping the two bounds separately and using $`|z(M)-z(V)|\le C\Delta`$ gives the second. Undoing $`A`$ changes constants only. All moments through the given degree transform linearly and invertibly, and $`\Theta_m`$ changes by bounded factors under fixed positive dilation. This proves (3). For a continuous path of bounded moment variation, summing the area bound over partitions costs at most a constant times total moment variation times the largest moment increment, which tends to zero as the mesh tends to zero.

On the unit ball the pressure is $`m\alpha\,d\omega`$ and its dilation by $`s`$ multiplies the pressure by $`s^{k-1}`$, checking (2) and the scale. The spanning condition cannot be dropped. A measure carried by a proper subspace keeps its cost on ellipsoids dilated orthogonally to that subspace, while $`F`$ grows unboundedly. The variational proof supplies a solution even for singular data under the two hypotheses of $`\mathcal P`$, without using a smooth density approximation to obtain first variations.

The input Note [Compactness](Compactness.md) §1. AF1, AF3, AF4, NS1 and WD2 are used only as specified, with the supporting walls in the definition of self-stationarity compact convex with interior. An affine-area maximum in a general wall gives a member of $`\mathcal S`$, but this argument does not assert that every member optimizes (1) for its pressure.

# Note AF3. First-order stationarity and affine normal flow in a convex container

## 1. Statements

Use compact convex bodies with interior in $`\mathbb R^d,\ d=m+1\ge3`$, and generalized affine area
$$
  \Omega(M)=\int_{\partial M}\kappa_M^\beta\,dS,\qquad
  \beta=1/(m+2),\quad b=m\beta,\quad\alpha=1-\beta,\quad k=m\alpha=db.
$$
Use the a.e. generalized curvature and ordinary, unnormalized areas. Let $`{\cal S}`$ be the class of bodies with concave arrival time under the inward affine normal flow, as defined in [AF1, §1](AF1-AffineFlow.md). Equivalently, by F2 there, it consists of all full-dimensional limits of smooth positively curved bodies with $`T>0`$, where
$$
 H(h)=\nabla^2_S h+h I,\quad B=H(h_M),\quad D=\det B,\quad s=D^{-\beta},
             \qquad T=\operatorname{tr}(B^{-1}H(s)).
$$
On a smooth positively curved initial body the test is $`T\ge0`$. For general bodies use $`B=H(h_M)_{\rm ac}`$ and $`D=\det B`$ a.e. The support function is $`h_M`$. Write $`W(g)=\{x:n\cdot x\le g(n)\ \forall n\in\mathbb S^m\}`$.

**F7.** Every $`M\in{\cal S}`$ has a nonnegative finite support pressure $`\lambda_M`$. For smooth tests $`\psi`$ it satisfies
$$
 \left.\frac{d}{dt}\Omega(W(h_M+t\psi))\right|_{t=0}
     =\alpha\int D^\alpha\operatorname{tr}(B^{-1}H(\psi))\,d\omega
     =\int \psi\,d\lambda_M .                                                   \tag{1}
$$
Here $`D`$ is bounded below by a positive constant a.e. We have
$`\int n\,d\lambda_M=0,\ \int h_M\,d\lambda_M=k\Omega(M)`$.
For a smooth positively curved body in $`{\cal S}`$ this pressure is $`\alpha DT\,d\omega`$.

Fix $`M\subseteq K`$. Call $`M`$ stationary in $`K`$ if
$$
  \limsup_{\substack{V\to M,\ V\subseteq K\\ V\ne M}}
       \frac{\Omega(V)-\Omega(M)}{d_H(V,M)}\le0 .                              \tag{2}
$$
Convergence is Hausdorff. The following are equivalent.

1. $`M`$ is stationary in $`K`$.
2. Equation (2) holds with denominator $`\Delta(M,V)=|M\triangle V|`$, using ordinary volume.
3. $`M\in{\cal S}`$ and $`\lambda_M`$ is carried by $`h_M=h_K`$.
4. With one fixed origin inside $`M`$, the test
$$
    {\cal I}_M(Q):=\int_{\mathbb S^m}
       [p^{-m}(f_q-f_p)-m p^{-m-1}(q-p) f_p]\,d\omega\le0                      \tag{3}
$$
holds for the gauges $`Q`$ of all bodies $`V\subseteq K`$ containing this origin in their interiors. Here $`P`$ is the gauge of $`M`$, $`p,q`$ are the spherical restrictions, and $`f_q=(\det H(q)_{\rm ac})^\beta`$, with the density taken before the determinant.

The test then holds at every interior origin. In particular $`{\cal S}`$ is **exactly** the class stationary in themselves. An equivalent test in 4 is to require only a nonpositive lower right derivative at zero of the area along every segment of gauges $`(1-t)P+tQ`$ specified there.

**F8.** For $`M\in{\cal S}`$, the gauges at any given interior origin admit a nonnegative measure $`\gamma`$ on pairs $`(n,x)`$ with first marginal $`\lambda_M`$, carried by $`x\in M,\ n\cdot x=h_M(n)`$, such that
$$
          {\cal I}_M(Q)\le-\int h_M(n)(Q(x)-1)\,d\gamma(n,x)                   \tag{4}
$$
for all gauges of bodies containing that origin in their interiors. This is the inequality of [RD1, (1)](RD1-RadialDeterminant.md) without a global optimality assumption. Use coordinates with the chosen origin zero.

Under fixed ball bounds $`r\mathbb B\subseteq M,V\subseteq R\mathbb B`$, $`0<r<R`$, positive constants below may depend only on $`m,r,R`$. For $`a=d_H(M,V)`$ sufficiently small and every lift satisfying (4),
$$
\begin{split}
 \Omega(V)-\Omega(M)
 &\le -\int h_M(n)(Q(x)-1)\,d\gamma(n,x)
                +C a\Delta(M,V)-c\int(\sqrt{f_q}-\sqrt{f_p})^2\,d\omega\\
 &\le \lambda_M(h_V-h_M)+C a\Delta(M,V)-c\int(\sqrt{f_q}-\sqrt{f_p})^2\,d\omega.
                                                                             \tag{5}
\end{split}
$$
We use $`\lambda(g)=\int g\,d\lambda`$. If $`M`$ is stationary in $`K`$, the pressure term on the last line is nonpositive for every $`V\subseteq K`$. The functions $`\Omega`$ and $`\lambda`$ on $`{\cal S}`$ are respectively Lipschitz and $`1/2`$-Hölder for $`d_H`$ on these ball ranges, with pressure measured in $`(C^2)^*`$.

**F9.** On $`{\cal S}`$ the rolling estimate (R1) of [RL1](RL1-RollingRadius.md) holds with uniform ball-dependent bounds. The gauge away from zero and physical graph functions over interior projection domains are locally $`W^{2,1}`$. The pressure and area limit statements F5–6 of [AF2](AF2-FlowPressure.md) hold for every initial body in $`{\cal S}`$, retaining the specified pointwise initial representative and, for (4) there, a lift satisfying (4) here.

Along any continuous nested increasing path in $`{\cal S}`$, affine area is nondecreasing. Along any Hausdorff-continuous path of stationary bodies for a **fixed** $`K`$, of bounded variation for $`\Delta`$, it is constant.

No general existence of such paths between two given bodies is asserted. These results do not imply that all stationary bodies are global maximizers.

## 2. A test at one origin controls volume slopes

At a fixed interior origin take concentric bounds as in F8. For bodies near a fixed $`M`$ these always hold after possibly relaxing the radii. By radial comparison and integration in polar coordinates, with $`\delta=q/p-1`$,
$$
 \|\delta\|_\infty\le C a,\qquad
 \Delta(M,V)=\frac1d\int |p^{-d}-q^{-d}|\,d\omega\asymp\int|\delta|\,d\omega.
$$
Indeed each body lies in the dilation of the other by $`1+a/r`$. Also
$$
                c a^d\le\Delta(M,V)\le C a .
$$
For the lower bound choose a maximal support gap in either order. The convex hull of a corresponding top point and the fixed inball includes a ball of radius $`c a`$ in the top half of that gap, by contraction toward the point.

The area in these coordinates is $`\Omega(V)=\int q^{-m} f_q\,d\omega`$ as in RD1 §2. Suppose $`M`$ satisfies (2). The segment of gauges in F7 defines bodies in $`K`$ since both gauges dominate the gauge of $`K`$. The Hausdorff change is $`O(t)`$ for fixed gauges. With $`F(U)=(\det U)^\beta`$, concavity on positive semidefinite matrices gives $`f_{(1-t)p+tq}\ge(1-t)f_p+t f_q`$. Taylor expansion of the weight shows that the lower right derivative is at least $`{\cal I}_M(Q)`$. Thus (2) implies the derivative test, which in turn implies (3).

For the reverse estimates set $`J=\int(\sqrt{f_q}-\sqrt{f_p})^2\,d\omega`$. The midpoint excess of $`F`$ dominates a positive dimensional multiple of this squared difference pointwise. Indeed determinant-root concavity gives the power mean of order $`1/b>1`$ on $`f_p,f_q`$ as a lower bound. After normalizing their sum to one use strict inequality off the midpoint and the positive second derivative of the excess there. Consequently applying (3) at the midpoint gives $`{\cal I}_M(Q)\le-c_0J`$. If instead we have (4), its right side is linear in $`Q-P`$ and we obtain the same improvement $`-c_0J`$ to (4).

For small $`a`$ one has
$$
 \Omega(V)-\Omega(M)-{\cal I}_M(Q)
    \le C\int\delta^2 f_p\,d\omega+C\int |\delta||f_q-f_p|\,d\omega
    \le C'\int\delta^2 f_p\,d\omega+\tfrac12 c_0J.                            \tag{6}
$$
Expand $`q^{-m}`$ against $`f_p`$ to first order and against $`f_q-f_p`$ to order zero. Use $`|f_q-f_p|\le|\sqrt{f_q}-\sqrt{f_p}|^2+2\sqrt{f_p}|\sqrt{f_q}-\sqrt{f_p}|`$, absorbing the first part for small $`a`$ and using Young's inequality for the other.

For an arbitrary body, $`\int f_p^{m+2}\le C`$ since $`p`$ is the support of the polar and the integral counts the absolutely continuous part of its ordinary area. Hölder gives
$$
     \int\delta^2 f_p\le C a^{(m+3)/(m+2)}\Delta(M,V)^\alpha
                  \le C' a^{2/(m+2)}\Delta(M,V).
$$
Here the final exponent uses $`d=m+1`$ and the lower bound for $`\Delta`$. This proves condition 2 from (3). Condition 2 implies (2) by the upper bound for $`\Delta`$, applying it to the positive part of the numerator.

## 3. Concave arrival and the initial pressure

Assume condition 2. In particular it holds for $`V\subseteq M`$. Given $`\epsilon>0`$, on a sufficiently small closed Hausdorff ball about $`M`$,
$$
             \Omega(V)-\Omega(M)\le \epsilon(|M|-|V|)\qquad(V\subseteq M).
$$
Thus $`M`$ uniquely maximizes $`\Omega(V)+2\epsilon|V|`$ over these subsets. Take the closed ball radius positive and small enough that every body in the ball has a common inball. Over the **whole** closed Hausdorff ball maximize
$$
           \Omega(L)+2\epsilon|L|-j\int_L a_*(x)\,dx
$$
where $`a_*`$ is smooth nonnegative, vanishing precisely on $`M`$, as in AF1 §3. Maximizers exist by compactness, upper semicontinuity of affine area and continuity of the volume terms. Comparing with $`M`$, the penalty integral tends to zero as $`j\to\infty`$, since all bodies have uniform area and volume bounds. Any limit is then a subset of $`M`$ and maximizes the unpenalized expression there in the specified neighborhood. Hence the maximizers converge to $`M`$. For all large $`j`$ the ball constraint is inactive and these bodies are unconstrained local maximizers with smooth volume density $`2\epsilon-j a_*`$. By AF1 F1 they are smooth positively curved and $`T\ge-2\epsilon/\alpha`$. Diagonalizing as $`\epsilon\downarrow0`$ gives $`M\in{\cal S}`$ by AF1 F2.

Conversely, fix $`M\in{\cal S}`$. By AF1 F2 the inward flow $`M_t`$ has smooth positive curvature and $`T_t>0`$ for positive times before extinction. It converges to $`M`$ with convergence of areas as $`t\downarrow0`$. Its speeds $`s_t`$ are nondecreasing in time and bounded above uniformly at small positive times under the ball bounds of F8. Indeed a smaller fixed inball survives for a uniform interval by comparison, so the support displacement from a small time to an interior later time is bounded and controls the earlier speed. Thus $`D_t=s_t^{-1/\beta}`$ has a uniform positive lower bound. AF1 F2 gives this bound also for the full initial ordinary area density $`D_0`$, equal to $`D`$ a.e.

Use gauges $`P_t`$ with spherical restrictions $`p_t`$ at any one interior origin. For the smooth flow the radial density $`f_{p_t}`$ is bounded above uniformly at those times. In fact at the normal corresponding to a radial point with direction $`z`$,
$$
              f_{p_t}(z)=s_t(n)|\nabla P_t(z)|/p_t(z)
$$
by the radial area factor $`|\nabla P_t|\,p_t^{-m-1}`$, where the gradient is ambient. The gauges are uniformly Lipschitz. By RD1 §2, uniform gauge convergence and convergence of areas imply weak convergence of the radial affine measures. In particular $`f_{p_t}\,d\omega\rightharpoonup f_p\,d\omega`$, so $`f_p\le C`$ a.e.

At each positive time the smooth comparison in AF2 §2 gives (4) with $`\lambda_t=\alpha D_t T_t\,d\omega`$ and the lift at the unique support points. This follows by the matrix tangent inequality at the smooth gauge, integrating the full Hessian measure of the test with its positive coefficient, and applying the smooth gauge first variation. The masses are uniformly bounded by $`\int h_{M_t}\,d\lambda_t=k\Omega(M_t)`$ and the inball. Take a weak limit of the lifts along any subsequence for which they converge. The support relation passes by compactness, and (4) passes for all fixed $`Q`$ by the radial convergence. Write $`\lambda`$ for this lift's normal marginal. It satisfies both moment identities in F7 by passage from the smooth flows.

Apply (6) and the midpoint improvement to (4) for $`M`$. This time
$`\int\delta^2 f_p\le C a\Delta(M,V)`$ by the bound just proved. At each incident pair $`h_V(n)\ge h_M(n)/Q(x)`$, so
$`h_M(n)(1-Q(x))\le h_V(n)-h_M(n)`$.
This proves (5) with $`\lambda`$. In particular all nearby $`V\subseteq M`$ satisfy
$$
                  \Omega(V)\le\Omega(M)+C d_H(M,V)^2.                      \tag{7}
$$
The following step identifies the marginal independently of the subsequence and of the chosen origin.

## 4. Inward replacements and Wulff tests

We detail the use of (7) in the rolling proof. The two places requiring optimality in §§2–3 of [RL1](RL1-RollingRadius.md) are the addition of $`t|\cdot|`$ to the gauge and the centered shear average at scale $`h_1`$. Both yield inward bodies. The uniform changes of the spherical gauges are at most $`t`$ and $`C h_1`$, respectively, by the Lipschitz bound, and the same orders apply to Hausdorff changes.

* In the first replacement a positive-measure set of singular a.e. gauge Hessians would give an area gain at least $`c_M t^b-O(t)`$ on using the determinant of the added Euclidean gauge and the weight bound, contradicting (7). Thus the chart Hessians are positive definite a.e.
* In the second replacement the proof of (R5) bounds the integrated determinant excess by $`C h_1^2`$ plus a constant times the area gain of the averaged body, after absorbing half the excess. This follows from the displayed Taylor bound directly preceding §2.1 of RL1. The extra term is at most $`C' h_1^2`$ by (7), so both bounds of (R5) still hold, uniformly for small $`h_1`$.

The weighted Hessian square in §2.1, the zero trace on singular line curvature in §2.2, and the maximal-function argument of §3 there use only those bounds and ball control. Consequently
$$
       \int_{\partial M}r_{\rm in}(x)^{-2}\kappa_M^\beta\,dS\le C
$$
where $`r_{\rm in}`$ is the largest radius of an inside ball tangent at the regular boundary point. This is (R1). For local $`W^{2,1}`$ use [AP1, §4](AP1-Projection.md). Its only further optimality input is (A9), obtained from the inward gauge
$`\max(P,(1-u t)\bar P_h+u t\eta|\cdot|)`$
with $`1\le u\le2`$, $`\eta|\cdot|\le P/2`$, and $`\bar P_h`$ the uniform shear average. The maximum lies between $`P`$ and $`\bar P_h`$, so its Hausdorff change is at most $`C h`$, uniformly in the level parameter $`t`$ used there. Thus averaging (7) adds at most $`C h^2`$ to the right of (A9), preserving that estimate. The rest of the line argument and graph change of coordinates apply unchanged, using rotated chart pairs for a local cover.

For smooth $`\psi`$ the proof in RL1 §4 now gives the derivative in (1). Indeed $`D>0`$ a.e., so no rank argument using optimality on the zero set is needed. The retained-normal formula, $`B\ge r_{\rm in} I`$ in inverse normal variables, and (R1) justify that expansion for signed variations. By (5) with $`V=W(h_M+t\psi)`$, $`h_V\le h_M+t\psi`$ and $`d_H(M,V)=O(|t|)`$, the derivative equals $`\lambda(\psi)`$ using both signs of $`t`$. Hence the marginal is uniquely determined, denoted $`\lambda_M`$. In particular it is independent of origin. Equation (4) has at least one such lift at every origin. The smooth formula for (1) follows by cofactor integration, or directly from the smooth support variation.

If (2) holds for a wall $`K`$, test (1) with functions compactly supported where $`h_M<h_K`$. Both signs of small variations are feasible, hence the pressure vanishes there. Conversely, condition 3 implies (2) by (5) and the contact sign. This proves F7 and the pressure assertions of F8.

## 5. Uniformity, initial-time limits and paths

For $`M,N\in{\cal S}`$ apply (5) in both orders. Bounded pressure masses give the area Lipschitz bound, using the common area bound for larger distances. Moreover the proof of [WD1, (3)](WD1-WallDerivative.md) uses just (R1), (1), and the retained-normal calculation, all established above. Thus for $`\|\psi\|_{C^2}\le1`$ and small signed $`t`$,
$$
         \Omega(W(h_M+t\psi))\ge \Omega(M)+t\lambda_M(\psi)-Ct^2 .
$$
Apply (5) at $`N`$ to this same body, using positivity of $`\lambda_N`$, with slightly relaxed ball bounds. With $`a=d_H(M,N)`$, $`E=\Omega(N)-\Omega(M)+\lambda_N(h_M-h_N)`$, this gives
$$
          t(\lambda_M-\lambda_N)(\psi)\le E+C'a^2+Ct^2 .
$$
We have $`E\ge-C'a^2`$ by (5), and $`E\le C a`$. Choosing either sign of $`t`$ with $`|t|=\sqrt{E+C'a^2}`$ (or taking a limit at zero) proves
$`\|\lambda_M-\lambda_N\|_{(C^2)^*}^2\le C''(E+C'a^2)`$
for nearby bodies. This gives the asserted Hölder bound, again using the uniform mass bound for larger distances.

For the initial-time assertions of F9, the last estimate is AF2 (2) on the enlarged class. The proof of AF2 §3 needs only this estimate, the evolution and monotonicity of AF1 F2, and the two secants, retaining the nonnegative incidence cost in (6) there. These follow from (5) since $`a\Delta\le C a^2`$ and the difference between the two upper bounds in (5) is precisely that cost. In AF2 §§4–5 the initial pressure inequality for a cut body is (4), and all other inputs are the same flow comparison, density lower bound, initial-time limits and pressure estimate. This proves the claimed extension to every $`M\in{\cal S}`$, including the two-dimensional normal chart in the atom test. In particular speed at zero is interpreted pointwise as $`\lim_{t\downarrow0}s_t(n)`$, also on null sets.

On an increasing nested path use (5) at the larger of each two successive bodies of a partition, with the smaller one as competitor. The pressure term is nonpositive. The total possible decrease of area is at most $`C`$ times the maximal Hausdorff step times the total volume increase. Along a continuous path in a fixed wall with every body stationary use (5) in both orders, with the sum of absolute area changes bounded by $`C`$ times the maximal Hausdorff step times the $`\Delta`$-variation. On each compact parameter interval all estimates are uniform for small steps by a finite cover with inballs, allowing different origins. Let the mesh go to zero on any subinterval. This proves both path statements.

## 6. Boundary checks

For $`M=K`$ a unit ball we have $`s=1,\ D=1,\ \lambda_M=\alpha m\,d\omega`$. Its shrinking homotheties satisfy the volume-slope sign, whereas if $`K`$ is a larger concentric ball the same initial body fails it by expanding homotheties. The contact restriction in condition 3 is therefore essential. For a polytope $`M`$ the ordinary area measure has nonzero singular part, ruling out membership in $`{\cal S}`$ by AF1 F2. Directly, adding the Euclidean gauge yields the $`t^b`$ obstruction of §4. None of the equivalences asserts that stationarity gives a local or global maximum for rough bodies.

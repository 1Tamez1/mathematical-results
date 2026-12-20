# Note X3. When a stationary shape forces a polytopal tie

## 1. Sufficient conditions

Let $`K`$ be a cube or regular simplex centered at the origin with inradius one, $`d=m+1\ge4`$, $`E`$ its unit facet normals and $`G`$ its full orthogonal symmetry group. Let $`M`$ be stationary in $`K`$ in the sense of Note [J1](J1-Stationary.md) (1). Write $`A(H)`$ for the maximum generalized affine area over all compact convex subsets of a wall $`H`$, and $`\mathcal M(H)`$ for all these maximizers. Use $`\Omega`$ for the area and put $`A_0=\Omega(M)`$. A tie means at least two **distinct global maximizers** in the same wall.

Use the fixed-wall Note [J2](J2-Critical.md) chart at $`M`$ as in Note [X2](X2-Facets.md). Thus $`p=p_M,\ P(0)=p,\ M(k)=\{P(k)\le1\},\ V(k)=\Omega(M(k))`$ and $`\ell(P(k)-p)=k\in\mathbb R^{i+j}`$, with $`i`$ positive index and $`j`$ nullity of the Hessian on the full energy space. Write $`J(q)=\Omega(\{q\le1\})`$ for degree-one gauges at zero. Put
$$
  \Phi(t)=t^2\ (m=3),\quad t^2/(1+\log^+(1/t))\ (m=4),\quad
  t^{m/2}\ (m>4),\qquad \Phi(0)=0,\qquad n(t)=t^2/\Phi(t)\quad(t>0).
$$

**X1.** There is a $`G`$-invariant polytope $`H\subseteq K`$ with a tie if *any one* of these hypotheses holds.

1. $`M`$ does not maximize uniquely among its own convex subsets.
2. $`M`$ is a local maximum in $`K`$ but $`A_0<A(K)`$.
3. $`i>0`$.

In case 2, if $`M`$ maximizes uniquely in itself, it can be one of the optimizers of $`H`$. In case 1 with a proper tied optimizer in $`M`$ and in case 3 with $`M`$ maximizing uniquely in itself, tied polytopes can be found arbitrarily close to $`M`$.

**X2.** Suppose $`M`$ maximizes uniquely in itself and $`i>0`$. For all sufficiently small $`t>0`$ there is such a tied polytope $`H_t\subseteq K`$ containing an $`M(l_t)`$ with $`|l_t|\le2t`$, and satisfying
$$
 \begin{split}
 \#\{\text{facets of }H_t\}&\asymp n(t),\qquad
                   A(H_t)-A_0\asymp t^2,\\
 \sup_{L\in\mathcal M(H_t)}\|p_L-p\|_{L^2(\mathbb S^m)}&\le Ct,\qquad
 \operatorname{diam}\{\ell(p_L-p):L\in\mathcal M(H_t)\}\ge ct,\\
             \sup_{L,N\in\mathcal M(H_t)}|L\triangle N|&\asymp t .
 \end{split}                                                             \tag{1}
$$
The last metric is symmetric-difference volume. The facet order is necessary among polytopes inside $`K`$ containing some $`M(l)`$, $`|l|\le C_0 t`$, whose maximum area is at most $`A_0+C_1t^2`$, for any fixed $`C_0,C_1>0`$. For $`m\ge4`$, $`H_t\to M`$. For $`m=3`$ one may use a fixed finite set of allowed normals. Then $`H_t`$ can be taken to converge to a polytope selecting $`M`$ uniquely, chosen as close to $`M`$ as desired.

**X3.** Suppose $`M`$ maximizes uniquely in itself, $`i=0`$ and $`V(k)>A_0`$ arbitrarily close to zero. Set
$$
                    U_r=\{k:|k|<r,\ V(k)>A_0\}.
$$
Unless there are $`G`$-invariant tied polytopes inside $`K`$ arbitrarily close to $`M`$, for every sufficiently small $`R>0`$ and all sufficiently small $`0<r<R`$ the inclusion $`U_r\hookrightarrow U_R`$ is homotopic to a constant map into $`U_R`$. In particular two distinct components of $`U_R`$ both accumulating at zero suffice for ties arbitrarily close to $`M`$.

These implications do not exhibit an unstable stationary body, verify any of the tie hypotheses, or claim uniqueness in the original wall. The finite-dimensional obstruction in X2 adapts the method of Note [MP8](MP8-PositiveDirection.md) §§3–5. The singular original stationary bodies are outside that result's smooth positive-curvature class. The polytopal construction uses Note [X1](X1-Transverse.md) and the quantitative sample estimate of Note [X2](X2-Facets.md). It uses no sign hypothesis on the Hessian along directions excluded from the energy space.

## 2. Continuous polytopal comparisons and the first two cases

All the families below have common positive centered inner and finite outer radii on the parameter ranges used. We recall two elementary facts. Intersection of $`K`$ with halfspaces in unit directions $`z`$ and positive offsets $`h(z)`$ varies continuously in Hausdorff distance under uniform changes in the offsets. Indeed a relative change by at most $`\epsilon<1`$ places the new wall between the dilates by $`1\pm\epsilon`$ of the old one. This includes continuous positive data on the whole sphere. Restriction to increasing finite $`G`$-invariant nets of vanishing mesh gives uniform outer approximation for equicontinuous bounded data bounded below. For a point satisfying the net constraints the missed inequalities cost at most the modulus of continuity at the mesh plus that mesh times the outer radius. A small contraction about zero suffices. Using the supports of a continuous family inside $`K`$ as data, this approximation therefore uses polytopes in $`K`$ containing the respective bodies. Also the maximizing sets are compact with upper semicontinuous dependence on these walls. This follows by compactness, upper semicontinuity of $`\Omega`$ and continuity of $`A`$, the latter by dilation sandwiches and homogeneity.

First suppose $`A(M)>A_0`$. By Note [AF3](AF3-FlowStationarity.md) F7, $`M`$ has concave affine normal flow arrival time. As in Note [AF1](AF1-AffineFlow.md) F2 and §5, on a compact positive time interval before extinction the inward flow $`M_s`$ has smooth positive curvature and strictly positive support pressure density. We can choose the endpoints $`s_0<s_1`$ with $`A(M_{s_0})>\Omega(M_{s_0})`$ and $`M_{s_1}`$ uniquely maximizing in itself. Indeed at small positive times the areas converge to $`A_0`$, while near extinction the normalized flow converges smoothly to an ellipsoid, and Note [SC1](SC1-Stationary.md) setting 1 applies with wall equal to candidate after normalization. For this flow use Andrews, Theorem 16, with exponent $`1/(m+2)`$ and isotropic factor 1. Uniqueness and equivariance give invariance under $`G`$ and centered extinction, since zero is the only fixed point of $`G`$.

There is $`b>0`$ such that at every time of this compact interval each optimizer in $`M_s`$ is $`M_s`$ itself or has Hausdorff distance at least $`b`$ from $`M_s`$. Otherwise along a convergent subsequence of times use Note [OS1](OS1-OneSided.md) O3 at the smooth limiting reference, with candidates the smooth bodies $`M_s`$ and walls the same bodies. Their pressures have the required sign and the gauges of subsets have ordered difference. This excludes a different optimizer at distance tending to zero.

Approximate this path from outside by the continuous polytopal construction above. All optimizers at sufficiently fine mesh have distance to $`M_s`$ either below $`b/3`$ or above $`2b/3`$, uniformly in $`s`$, by upper semicontinuity and the separation just proved. They are all in the far group at $`s_0`$ and all in the near group at $`s_1`$. The two closed sets of parameters admitting respectively an optimizer at distance $`\le b/3`$ or $`\ge2b/3`$ must intersect by connectedness. This proves case 1 for strict self-loss.

Next suppose $`A(M)=A_0`$ and another optimizer $`L\subsetneq M`$ exists. By Note [X1](X1-Transverse.md) X2 at $`p`$, $`M`$ is isolated among the optimizers in itself. Use the same two-group argument on walls with data
$$
              h_M+s g,\qquad g(z)=\operatorname{dist}(z,E).
$$
For small $`|s|`$ the data are positive, all walls lie inside $`K`$ by the constraints on $`E`$, and the walls tend to $`M`$. The support pressure $`\lambda_M`$ is carried on $`E`$, while $`\lambda_L(g)>0`$ for **every** proper optimizer in $`M`$. In fact if $`\lambda_L`$ were carried on $`E`$, it would there be carried by $`h_L=h_M=h_K`$, by optimality in $`M`$. By Note [AF3](AF3-FlowStationarity.md) F7 this makes $`L`$ stationary in $`K`$, contrary to Note [J1](J1-Stationary.md) J3. By Note [WD1](WD1-WallDerivative.md) W3 with signs $`-g,g`$, all limiting exact optimizers from negative $`s`$ equal $`M`$, and every such limit from positive $`s`$ is proper. Take $`b>0`$ separating $`M`$ from all proper optimizers at $`s=0`$. For a sufficiently short interval about zero there are no optimizers in the closed intervening band of distances from $`M`$, and the two ends lie strictly in opposite groups. Fix that interval before the finite approximation, including $`E`$ among the sampled directions. By compactness the separation and endpoint conditions persist. As above, this gives a polytopal tie. The interval and then the mesh may be arbitrarily small.

In case 2 it remains to consider $`M`$ maximizing uniquely in itself. Take a sufficiently close $`G`$-invariant outer polytope $`P_*`$ with $`M\subseteq P_*\subseteq K`$. Every optimizer there is near $`M`$ by self-uniqueness. Hence $`A(P_*)=A_0`$ by the local maximum assumption in $`K`$. Along the polytopes $`(1-s)P_*+sK`$, $`0\le s\le1`$, $`M`$ stays feasible. At the infimum of parameters with $`A>A_0`$ the value is $`A_0`$. Taking a limit of optimizers from the higher side gives a second optimizer separated from $`M`$, since a whole neighborhood of $`M`$ in the original competition has value at most $`A_0`$.

## 3. Walls testing a positive direction

Now $`i>0`$ and $`M`$ maximizes uniquely in itself. Put $`B=D^2V(0)`$, positive semidefinite on $`\mathbb R^{i+j}`$ by Note [J2](J2-Critical.md), and choose a unit vector $`e`$ with $`B[e,e]>0`$. For $`v`$ in the closed Euclidean unit ball put $`r=1-|v|`$ and take the convex hull of $`M(t(v+r e))`$ and $`M(t(v-r e))`$, denoted $`L_t(v)`$. Both trial bodies lie in $`K`$ and $`|t(v\pm r e)|\le t`$. Take the radial sites $`Z_\delta`$ from Note [X2](X2-Facets.md) X4 with
$$
                  \delta^m=\kappa\,\Phi(t)/t^2,\qquad 0<\kappa<1.
$$
Use the fixed normals for this net $`Y_z=\nabla p(z)`$ and define
$$
        H_t(v)=K\cap\{X:Y_z\cdot X\le h_{L_t(v)}(Y_z),\ z\in Z_\delta\}.      \tag{2}
$$
Dependence on $`\kappa`$ is understood. These are continuous in $`v`$, invariant under $`G`$, with at most $`C(1+\kappa^{-1}n(t))`$ facets, containing both trials. The normals are nonzero and positive offsets are bounded away from zero.

We prove the uniform estimates below for sufficiently small $`\kappa,t`$ by considering arbitrary sequences $`\kappa\to0,\ t\to0`$, allowing any nets of this construction. This use of both limits implies an estimate throughout some rectangle $`0<\kappa<\kappa_0,\ 0<t<t_0`$ whenever failure on arbitrarily small such rectangles would give a contradicting sequence. Then fix $`\kappa`$.

At these joint limits every $`H_t(v)\to M`$ by compactness, density of the sites as $`\delta\to0`$ and $`h_{L_t(v)}(Y_z)=1+O(t)`$. In particular every optimizing gauge $`q`$ tends uniformly to $`p`$, by self-uniqueness. Put
$$
          k=\ell(q-p),\quad s_0=t+|k|,\quad
          w=q-P(k),\quad D=V(k)-J(q).
$$
Averaging the two trial values gives
$$
 J(q)\ge A_0+\tfrac12 t^2\{B[v,v]+r^2 B[e,e]\}+O(t^3).
                                                                         \tag{3}
$$
Consequently $`0\le D\le C s_0^2`$ by Note [J2](J2-Critical.md) and Taylor expansion. We use **(6)–(7)** of Note [X2](X2-Facets.md), which allow shifted inequalities. We do not apply its (3).

In fact for all these sequences
$$
                         s_0=O(t),\qquad \|q-p\|_{H^1}=O(t).              \tag{4}
$$
The constraints give $`q(z)\ge p(z)/h_{L_t(v)}(Y_z)\ge p(z)-Ct`$ at each site. Apply Note [X2](X2-Facets.md) (7) to $`f=q-p=w+g,\ g=P(k)-p`$ of $`C^2`$ correction norm $`O(s_0)`$, with $`b=Ct`$. Convexity and uniform bounds give the lower Hessian bound. Use averaging radius $`u=\min(\delta,\gamma\sqrt{s_0})`$, with $`\gamma>0`$ fixed small. The result is
$$
                        \int(q-p)_-\,d\omega\le C't+o(s_0).
$$
To see this, if $`u=\delta`$ omit the last two terms of that estimate. Otherwise $`\delta^m L_m(u,\delta)^2`$ and $`\delta^m u^{2-m}s_0`$ there tend to zero. For $`m\ge4`$ both are at most $`C_\gamma\delta^m s_0^2/\Phi(s_0)\le C_\gamma\kappa`$, since $`s_0\ge t`$. For $`m=3`$ the corresponding bounds are $`\delta^4,\ C_\gamma\delta^3\sqrt{s_0}`$. Finally send $`\gamma`$ to zero. If $`s_0/t`$ diverged, $`(q-p)/s_0`$ would have a nonnegative strong $`L^2`$ limit on a subsequence by the $`H^1`$ bound in Note [X2](X2-Facets.md) (6) and smooth parameter dependence. Its norm would be bounded below by the moments. Note [X1](X1-Transverse.md) (2) at $`p`$ then gives $`J(q)\le A_0-c s_0^2`$, contradicting (3). This proves (4).

## 4. Boundary of the parameter ball and global separation

When $`|v|=1`$, $`L_t(v)=M(tv)`$ and
$$
                   q(z)\ge P(tv)(z)-o(t)\qquad(z\in Z_\delta)
$$
uniformly. Indeed $`h_{M(tv)}(Y_z)=\max_{x\in\mathbb S^m}Y_z\cdot x/P(tv)(x)`$ has at $`t=0`$ the unique maximizing direction $`x=z`$ for every $`z`$. Compactness gives uniform approach of any maximizing directions to these. The first-order expansion of the maximum is
$`1-t (DP(0)v)(z)/p(z)+o(t)`$, by squeezing between evaluations of the increment at old and new maximizing directions. This proves the claim upon using the reciprocal in (2). Apply the same estimate as in §3 to $`f=q-P(tv)`$, now $`g=P(k)-P(tv)`$, $`b=o(t)`$. The negative part is $`o(t)`$ in $`L^1`$ and hence also in $`L^2`$ by (4) and compactness after division by $`t`$.

Let $`v\to v_*`$ on the unit sphere and $`k/t\to b_*`$. If $`b_*\ne v_*`$, then $`\|q-P(tv)\|_2\ge c|k-tv|`$ and the sign condition in Note [X1](X1-Transverse.md) (2) holds at $`P(tv)`$. Applying it and using the single feasible trial gives
$$
  0\le J(q)-V(tv)\le \nabla V(tv)\cdot(k-tv)-c|k-tv|^2,\qquad
            B[v_*,b_*-v_*]\ge c|b_*-v_*|^2 .                             \tag{5}
$$
In particular $`b_*`$ cannot lie on the nonpositive ray through $`v_*`$, and if $`B[v_*,v_*]=0`$ then $`b_*=v_*`$. These same limiting implications apply if $`|v|\to1`$ from the interior. Indeed the change from $`P(tv)`$ to the two trials in $`C^2`$ norm is $`O(tr)=o(t)`$, and $`J(q)\ge V(tv)-o(t^2)`$ by (3). Thus (5) with this last error gives the same limiting inequality. For an interior limit $`|v_*|<1`$, (3) and $`J(q)\le V(k)`$ exclude $`b_*=0`$.

Denote by $`F_t(v)`$ the compact set of all $`k/t`$ at global optimizers in (2). By (4) and the exclusions, there are constants $`C,\eta>0`$ valid for sufficiently small $`\kappa,t`$ such that the sets are bounded by $`C`$ and
$$
 \operatorname{dist}(0,F_t(v))\ge\eta,\qquad
 \operatorname{dist}(-\mathbb R_{\ge0}v,F_t(v))\ge\eta\quad (|v|=1
                     \text{ for the second bound}).                      \tag{6}
$$
Use the partition argument of Note [MP8](MP8-PositiveDirection.md) §5. For each fixed $`t,\kappa`$, the correspondence is upper semicontinuous by continuity of the walls and compactness of the maximizing graphs. If all diameters are less than $`\eta/4`$, select one point from each set and take a finite subcover by neighborhoods on which that chosen value is within $`\eta/2`$ of all values there. A subordinate partition of unity gives a continuous convex average $`Z(v)`$ within $`\eta/2`$ of each value. It avoids zero, and $`-Z(v)/|Z(v)|`$ is a continuous self-map of the closed ball without a fixed point by the boundary exclusion. This contradicts Brouwer's theorem. Hence some $`F_t(v)`$ has diameter at least $`\eta/4`$.

For such parameters the area gain is bounded below by $`c t^2`$, possibly after shrinking the rectangle. Otherwise at joint limits with scaled gain tending to zero or less, (3) gives $`|v_*|=1,\ B[v_*,v_*]=0`$. All limiting scaled moments then equal $`v_*`$ by (5), even along interior parameters, contradicting the diameter. The upper area bound follows from (4) and Taylor expansion of $`V`$. The volume assertion follows from polar integration of $`|p_L^{-d}-p_N^{-d}|/d`$, comparable to $`|p_L-p_N|`$ pointwise on these ball bounds, and from the bounded densities in $`\ell`$.

Fix sufficiently small $`\kappa>0`$. This proves (1), with the necessary facet lower bound by Note [X2](X2-Facets.md) X3 using either trial. For $`m\ge4`$ density of the nets still gives convergence of these polytopes to $`M`$. For $`m=3`$ the net may be fixed, and the limit in (2) is the corresponding unshifted polytope of Note [X2](X2-Facets.md). It selects $`M`$ uniquely by Note [X2](X2-Facets.md) X1 and its proof, and may be as close to $`M`$ as desired by reducing $`\kappa`$. This completes X2 and case 3 of X1.

## 5. Zero positive index

Assume the hypotheses of X3 and uniqueness at every $`G`$-invariant polytope inside $`K`$ in some neighborhood of $`M`$. Here $`D^2V(0)=0`$. Fix $`R>0`$ sufficiently small and take $`r>0`$ small compared to $`R`$. Fix $`k_*\in U_r`$. For $`k\in U_r`$, make a continuous family of bodies from $`M(k)`$ to $`M(k_*)`$ by taking
$$
 \operatorname{conv}(M(k)\cup s M(k_*))\quad (0\le s\le1),\qquad
 \operatorname{conv}((2-s)M(k)\cup M(k_*))\quad(1\le s\le2).
$$
They are inside $`K`$, invariant, and contain a trial with area strictly above $`A_0`$ throughout. They approach $`M`$ uniformly as $`r\downarrow0`$.

Approximate from outside inside $`K`$ by continuous polytopal families, allowing the error at $`s=0`$ to be at most $`\epsilon (V(k)-A_0)`$, with fixed small $`\epsilon>0`$. Require a uniformly small error throughout and a final polytope independent of $`k`$. Here is an explicit procedure even for noncompact $`U_r`$. Take a positive continuous error target interpolating linearly from this initial bound to a small fixed bound at $`s=2`$. Choose nested invariant nets with the uniform errors at most $`2^{-a-1}`$ at level $`a`$, positive integer. When the target lies in $`[2^{-a-1},2^{-a}]`$, keep level $`a`$ active and activate level $`a+1`$ continuously as the target decreases. For each new normal interpolate the offset from $`h_K`$ to the current body's support. This gives a continuous family by the dilation comparison in §2, with finitely many active planes locally and the required error. At $`s=2`$ the data and target are fixed.

By the assumption and self-uniqueness all these polytopes have unique global optimizers close to $`M`$ when the small bounds are chosen appropriately. Their gauges $`q`$ vary continuously. By Note [J2](J2-Critical.md), $`k'=\ell(q-p)`$ lies in $`U_R`$, since $`V(k')\ge J(q)>A_0`$ and the closeness can ensure $`|k'|<R`$. At $`s=2`$ this map is constant. At $`s=0`$ join $`k`$ to $`k'`$ by a straight segment. We check that it stays in $`U_R`$.

At this endpoint $`q\ge P(k)-C\epsilon(V(k)-A_0)`$ by the approximation, with uniform constants on the ball bounds. If the sign condition of Note [X1](X1-Transverse.md) (2) fails for $`q-P(k)`$, its $`L^2`$ norm is $`O(\epsilon(V(k)-A_0))`$, hence so is $`|k'-k|`$. A uniform Lipschitz bound on $`V`$ and a small $`\epsilon`$ suffice. Otherwise Note [X1](X1-Transverse.md) (2) and $`J(q)\ge V(k)`$ give
$$
                   \nabla V(k)\cdot(k'-k)\ge c|k'-k|^2 .
$$
On the radius-$`R`$ ball the Hessian norm of $`V`$ is as small as needed, so every point of the segment has value at least $`V(k)>A_0`$. The segment homotopy followed by the optimizer homotopy proves X3.

## 6. Inputs and qualifications

* Note [X1](X1-Transverse.md), local comparison with the moment correction.
* Note [X2](X2-Facets.md), X1, X3 and (6)–(7). Its (3) is used only via its unshifted selection result.
* Note [J1](J1-Stationary.md), original contact and separation.
* Note [J2](J2-Critical.md), reduced Hessian, symmetry, local comparison and analytic chart.
* Note [MP8](MP8-PositiveDirection.md), smooth antecedent and partition argument in §5.
* Note [AF1](AF1-AffineFlow.md), F2 and the flow argument of §5.
* Note [AF3](AF3-FlowStationarity.md), stationarity and contact pressure.
* Note [WD1](WD1-WallDerivative.md), W1–3 for exact maximizing bodies.
* Note [OS1](OS1-OneSided.md), O3 applied to a smooth positive-time flow.
* Note [SC1](SC1-Stationary.md), setting 1 at the limiting ellipsoid.
* [B. Andrews, Motion of hypersurfaces by Gauss curvature, Pacific J. Math. 195 (2000), Theorem 16](https://msp.org/pjm/2000/195-1/pjm-v195-n1-p01-s.pdf#page=24), from the interior of the bounded convex body $`M`$, exponent $`1/(m+2)`$, isotropic factor 1.

The inference in §4 is about exact global maximizing sets by compactness and Brouwer's theorem. Merely exhibiting the two trials or finding local extrema would not certify a tie. A one-dimensional reduced germ $`V(k)-A_0=k^3`$ illustrates the limitation of X3, since its strict upper intervals contract. No such geometric example is asserted.

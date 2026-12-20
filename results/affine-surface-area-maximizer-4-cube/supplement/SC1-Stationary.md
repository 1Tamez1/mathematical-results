# Note SC1. A stationary contact test against all convex competitors

## 1. Statement

Let $`d=m+1\ge3,\ \beta=1/(m+2),\ b=m\beta,\ \alpha=1-\beta`$. Write $`H(v)=\nabla^2_Sv+vI`$ on the unit sphere with ordinary spherical area $`d\omega`$. For convex bodies use generalized affine surface area $`\Omega=\int_{\partial L}\kappa^\beta\,dS`$, zero on thin compact convex sets. Choose an interior origin for the reference $`M_0`$. Consider either of the following settings.

1. $`M_0`$ is of elliptic type. In normal coordinates its area measure is $`D\,d\omega`$, with $`s=D^{-\beta}`$ the support of a convex body containing zero in its interior. In this case impose **no closeness requirement on the enclosing wall**.
2. $`M_0`$ uniquely maximizes inside a specified convex body $`K_0`$, its support $`h`$ is smooth with $`B=H(h)>0`$, and it satisfies (1) of [NR1](NR1-Nonround.md), restated in §2 below. In this case require $`d_H(K,K_0)<\epsilon`$.

In both settings $`M_0`$ has a $`C^2`$ spherical gauge $`p_0`$ with $`H(p_0)>0`$. For any body $`M`$ containing zero in its interior with a $`C^2`$ spherical gauge $`p`$ satisfying $`\|p-p_0\|_{C^2}<\epsilon`$, write
$$
 A=H(p),\qquad F(A)=(\det A)^\beta,\qquad w(p)=p^{-m},\qquad
 \lambda_p(\phi)=-\int\{w'(p)F(A)\phi+w(p)DF(A):H(\phi)\}\,d\omega.             \tag{S1}
$$
Choose $`\epsilon`$ small so $`A>0`$. Then for **every** convex body $`K\supseteq M`$ as above, the following are equivalent.

* $`M`$ maximizes affine area in $`K`$.
* $`M`$ is the unique maximizer in $`K`$.
* The distribution $`\lambda_p`$ is nonnegative, hence a finite measure, and $`p=p_K`$ on its support, where $`p_K`$ is the gauge of $`K`$ on the sphere.

For these assertions some $`\epsilon>0`$ suffices uniformly. There is also $`c>0`$ independent of $`M,K`$ in these ranges such that when the test holds, all nonempty compact convex $`L\subseteq K`$ satisfy
$$
 \delta:=\Omega(M)-\Omega(L)\ \ge\ c\,\Phi_m(d_H(L,M)),\qquad
 \Phi_m(r)=
 \begin{cases}
 r^2&m<4,\\
 r^2/(1+\log^+(1/r))&m=4,\\
 r^{m/2}&m>4.
 \end{cases}                                                               \tag{S2}
$$
Set $`\Phi_m(0)=0`$. At every fixed such pair with actual slack $`K\ne M`$, this order is attained up to constants along competitors approaching $`M`$. In particular the order is quadratic in dimension four.

For all sufficiently small deficits $`L`$ contains a common fixed interior ball about zero. With $`q=p_L,\ v=q-p,\ E=H(v)_{\rm ac}`$ the density of the absolutely continuous part and $`\perp`$ denoting the singular part, we prove the stronger bound
$$
 \delta\ \ge\ c\left[
 \int v\,d\lambda_p+\|v\|_{H^1}^2
 +\int \min\{|E|^2,|E|\}\,d\omega+\|H(q)^\perp\|_{\rm TV}\right].             \tag{S3}
$$
All summands are nonnegative. Matrix norms can be Frobenius throughout. Sobolev spaces are on the sphere with its usual smooth structure. Closeness in $`C^2`$ is imposed only on the proposed stationary body. Neither the competitors nor the wall require smoothness. The theorem does not assert existence of a nearby $`C^2`$ stationary body for every wall.

## 2. The reference, its pressure and a quadratic test

The gauge is the restriction of the degree-one Minkowski functional $`P`$. For bodies about zero the radial area formula is
$$
 J(p)=\int w(p)F(H(p)_{\rm ac})\,d\omega .
$$
This is NR1 (3), from the area and second form at Alexandrov points. Distributional $`H(p)`$ is a positive semidefinite matrix measure. For $`C^2`$ gauges with $`A>0`$, (S1) equals $`-J'(p)`$. A smooth nonnegative addition times a sufficiently small positive scalar preserves convexity and containment. Either sign is permitted with support compactly inside $`p>p_K`$. This proves necessity, by positivity of distributions and localization.

In setting 1 the classical Minkowski regularity theorem for positive Hölder densities gives $`h\in C^{2,\theta}`$, $`B>0`$, $`\det B=D`$ for any $`0<\theta<1`$. Here $`D=s^{-(m+2)}`$ is positive Lipschitz and has zero first moment as an area density. In both settings put
$$
 S=H(s),\quad T=\operatorname{tr}(B^{-1}S),\quad
 \mu=\alpha D T,\quad X=B^{-1}H(\psi),\qquad
 {\cal Q}(\psi)=\alpha\int sD[\alpha(\operatorname{tr}X)^2-\operatorname{tr}(X^2)]\,d\omega .
$$
In setting 2 smooth densities in a measure formula are taken against $`d\omega`$. The test assumed there is $`{\cal Q}(\psi)<0`$ for every nonzero $`\psi\in H^2`$ vanishing $`\mu`$-almost everywhere. The measure $`\mu`$ is the first variation in support coordinates and is nonnegative by optimality. In setting 1, $`S`$ is a positive semidefinite matrix measure, and $`\mu`$ is nonnegative too. For smooth tests $`\theta`$,
$$
 \mu(\theta)=\alpha\int s\,\operatorname{cof}B:H(\theta)\,d\omega
 =\alpha\int[-\nabla s\cdot\operatorname{cof}B\,\nabla\theta+
                    s\,\operatorname{tr}(\operatorname{cof}B)\theta]\,d\omega .       \tag{S4}
$$
Use the divergence-free cofactor of the Codazzi tensor $`B`$, with smooth approximation of $`h,s`$ separately by rotation convolution. For a support $`s`$ the smoothed $`H(s)`$ are positive with bounded mass and converge weakly as measures. Thus $`\int |g|^2\,d\mu\le C\|g\|_{H^1}^2`$ by applying (S4) to a smooth square. We always use the continuous trace from $`H^1`$ into this $`L^2`$ space.

We give details extending the pressure-kernel test to setting 1. For smooth supports and smooth $`\psi`$, integration by parts gives
$$
 \int sD[(\operatorname{tr}X)^2-\operatorname{tr}(X^2)]\,d\omega
   =\int (\psi^2 I-\nabla\psi\otimes\nabla\psi):dP_s,\qquad
 P_s=D(TB^{-1}-B^{-1}S B^{-1}).                                               \tag{S5}
$$
Indeed differentiate the cofactor integration-by-parts identity with $`s`$ fixed in direction $`\psi`$, giving the right side of NR1 (6). The resulting contraction is $`\int\psi P_s:H(\psi)`$. The tensor $`P_s`$ is the derivative of $`\operatorname{cof}B`$ in direction $`H(s)`$, so is itself divergence free. One more integration proves (S5). Smooth $`h,s`$ separately to pass to setting 1 for smooth $`\psi`$. Here $`0\le P_s\le C\mu I`$ since the trace of $`B^{-1/2}S B^{-1/2}`$ dominates that matrix. Thus (S5) extends by density to $`H^2`$. It also applies with weight $`h`$ instead of $`s`$, yielding
$$
 \int hD[(\operatorname{tr}X)^2-\operatorname{tr}(X^2)]\,d\omega
   =(m-1)\int\psi D\operatorname{tr}X\,d\omega .                               \tag{S6}
$$
If $`\psi=0`$ in $`L^2(\mu)`$, (S5) implies $`{\cal Q}(\psi)\le-\alpha\beta\int sD(\operatorname{tr}X)^2\,d\omega`$. Equality at zero implies $`H(\psi)=0`$ by (S6), since $`X`$ is similar to a symmetric matrix. Such a $`\psi`$ is linear on the sphere, by extending homogeneously and taking its distributional Hessian away from zero.

In setting 1 the mixed area measure $`S(C,M_0[m-1])`$, where $`h_C=s`$, is $`\mu/(\alpha m)`$ by polarizing the smooth determinant and then smoothing as in (S4). Here brackets indicate repeated slots. Its first moment vanishes by translation invariance. Every nonzero linear function has strictly positive integral of its absolute value against it, by taking a segment as first mixed-volume argument and bounding the other bodies below by balls. Thus its support positively spans, and the linear kernel just obtained is zero.

Also $`M_0`$ uniquely maximizes inside the bounded contact enclosure
$$
           K_*=\{x:n\cdot x\le h(n)\text{ for }n\in\operatorname{supp}\mu\}.
$$
Indeed the sequence $`a_i=V(C,L[i],M_0[m-i])`$ for a full-dimensional $`L\subseteq K_*`$ is positive and log concave by Alexandrov–Fenchel. The support constraint gives $`a_1\le a_0`$ by the mixed area formula, hence $`a_m\le a_0`$. Write the full normal area measure as $`S_L=f\,d\omega+S_L^\perp`$. Then $`\int s\,dS_L=d\,a_m\le\int sD\,d\omega`$. Applying the strict supporting line at $`D`$ to $`f^\alpha`$ in the normal formula $`\Omega(L)=\int f^\alpha\,d\omega`$ proves the comparison. Equality requires $`f=D`$ a.e. and $`S_L^\perp=0`$ since $`s>0`$. Minkowski uniqueness gives a translation, and positive spanning excludes any nonzero translation. Thin $`L`$ have zero area. This is the contact argument in Criterion, included here to make the large-distance step explicit.

## 3. Radial changes of direction at the reference

Use the correspondence
$$
 z(n)=\frac{h n+\nabla h}{|h n+\nabla h|},\qquad
 p_0(z(n))=1/|h n+\nabla h|,\qquad \nabla_{\rm amb}P_0(z(n))=n/h(n).
$$
Positive curvature and the interior origin give a $`C^1`$ diffeomorphism and $`p_0\in C^2,\ A_0=H(p_0)>0`$. For a velocity $`u`$ put $`a=u/p_0,\ \psi=-h\,a\circ z`$. Then
$$
 \lambda_0:=\lambda_{p_0}=z_\#((h/(p_0\circ z))\mu),\qquad
 J''(p_0)[u,u]={\cal Q}(\psi)+\int\left(\frac{2u^2}{p_0}
           +p_0^2|\nabla a|^2_{A_0^{-1}}\right)d\lambda_0.                 \tag{S7}
$$
The gauge second variation means the continuous quadratic extension to $`H^2`$ of the smooth-direction formula, obtained by differentiating $`wF`$ twice at the reference. The trace estimate of §2 passes to $`\lambda_0`$ by the $`C^1`$ change of variables. In particular if $`u=0`$ in $`L^2(\lambda_0)`$, then $`\psi=0`$ in $`L^2(\mu)`$ and the extra term in (S7) equals $`\int |\nabla u|^2_{A_0^{-1}}\,d\lambda_0`$. The gradient there need not vanish.

For smooth bodies and velocities, maximize $`(n\cdot z)/(p_0(z)+tu(z))`$ over $`z`$. The negative log Hessian at the initial maximizing direction is $`A_0/p_0`$ and the velocity of the log gradient is $`-\nabla a`$. Thus the support velocity is $`\psi`$, and its acceleration is $`h(2a^2+p_0|\nabla a|^2_{A_0^{-1}})\circ z`$. The first and second support variations are (S4) and $`{\cal Q}`$. This proves (S7) in the smooth case.

We justify (S7) at the regularity of setting 1. First $`h\in H^3`$. For any rotation through angle $`t`$ in a coordinate plane, let $`\theta_t`$ be the rotated $`h`$ minus $`h`$, divided by $`t`$. Formula (S6) implies
$$
      \|H(\theta_t)\|_2\le C(\|\operatorname{tr}(B^{-1}H(\theta_t))\|_2+
                                      \|\theta_t\|_2).
$$
The trace is the rotation difference quotient of $`\log D`$ up to an error bounded pointwise by $`o(1)|H(\theta_t)|`$, by uniform continuity of $`B`$ and the derivative of log determinant. The log density is Lipschitz. Absorb the error and take weak limits for each rotation generator, which together span the tangent spaces. This proves the assertion. Consequently $`z\in C^1\cap H^2`$, and the same is true of its inverse, by the first derivative inverse formula and change of variables. The displayed ambient gradient formula gives $`p_0\in H^3`$.

Smooth the reference support $`h`$ in $`C^2\cap H^3`$, keeping the radii uniformly positive, and form the corresponding $`s_\ell=(\det B_\ell)^{-\beta}`$. Then $`s_\ell\to s`$ uniformly and in $`H^1`$. Similarly $`z_\ell`$ and their inverses converge in $`C^1\cap H^2`$, and $`p_\ell\to p_0`$ in $`C^2\cap H^3`$. For the inverse assertion, the second derivative of an inverse is a contraction of the composed second derivative of the direct map with uniformly converging first derivative factors. Composition of a fixed $`L^2`$ function converges in $`L^2`$ under these diffeomorphisms by continuous approximation and uniform Jacobian bounds. Thus for fixed smooth $`u`$, $`\psi_\ell\to\psi`$ in $`H^2`$ and the support acceleration converges uniformly and in $`H^1`$. Formula (S4) for $`s_\ell`$ converges strongly in $`(H^1)^*`$ by its last expression, even if the intermediate pressures have both signs. This proves both formulas of (S7) for smooth velocities.

For general velocities approximate $`u`$ in $`H^2`$ by smooth ones. The associated $`\psi`$'s converge in $`H^1`$. They are Cauchy in $`H^2`$ as well. Indeed (S7) on differences controls $`{\cal Q}`$ by the squared $`H^2`$ norm of the velocity difference, using the trace estimate. In (S5) the negative gradient term can be discarded to obtain
$$
 \alpha\beta\int sD(\operatorname{tr}X)^2\,d\omega
             \le C\|\psi\|_{L^2(\mu)}^2-{\cal Q}(\psi).
$$
Apply (S6) to control the rest of the Hessian. This proves the Cauchy assertion and (S7) by continuity. In the smooth reference setting all composition statements are immediate. In both settings we now have
$$
  J''(p_0)[u,u]-\int |\nabla u|_{A_0^{-1}}^2\,d\lambda_0<0
       \quad\text{if }u\in H^2,\quad u\ne0,\quad u=0\text{ in }L^2(\lambda_0).
                                                                                \tag{S8}
$$

## 4. A derivative estimate for nearby stationary gauges

Consider $`p_j\to p_0`$ in $`C^2`$, with nonnegative $`\lambda_j=\lambda_{p_j}`$. Put $`A_j=H(p_j)`$, $`C_j=w(p_j)DF(A_j)`$, $`e_j=w'(p_j)F(A_j)`$. The measures $`\lambda_j`$ have uniformly bounded masses by testing (S1) on 1, and converge weakly to $`\lambda_0`$. We claim
$$
             A_j\longrightarrow A_0,\quad C_j\longrightarrow C_0
                          \quad\text{strongly in } H^1.                       \tag{S9}
$$
This estimate needs no pointwise upper bound on the pressure. Let $`R`$ denote rotation by small $`r`$ in a coordinate plane, acting by pullback also on tensor fields. Put $`D_r=R-I`$, $`D_r^2{}_{\rm cen}=R+R^{-1}-2I`$. The latter commutes with $`H`$, and its integral pairing equals minus that of the two first differences. Test (S1) on $`D_r^2{}_{\rm cen}p_j`$, allowed by $`C^2`$ approximation. Its supremum is $`O(r^2)`$, so
$$
                \left|\int D_r C_j:D_r A_j\,d\omega\right|\le C r^2 .
$$
On the compact positive matrix range $`-F''`$ is uniformly positive definite on symmetric matrices. Indeed its quadratic form divided by $`\beta F`$ is $`\operatorname{tr}((A^{-1}E)^2)-\beta(\operatorname{tr}(A^{-1}E))^2`$, with $`m\beta<1`$. The mean derivative along segments for $`(p,A)\mapsto w(p)DF(A)`$ now gives $`\|D_r A_j\|_2\le C|r|`$, absorbing $`C|r|\|D_r A_j\|_2`$. Thus the fields have weak derivatives in $`L^2`$.

Next test the difference of (S1) at $`j,0`$ against $`D_r^2{}_{\rm cen}(p_j-p_0)`$, whose supremum is $`o_j(1)r^2`$ uniformly for small $`r`$. This gives
$$
     \left|\int D_r(C_j-C_0):D_r(A_j-A_0)\,d\omega\right|\le o_j(1)r^2 .
$$
The two mean derivative tensors converge uniformly to one another because $`p_j,A_j`$ converge uniformly. Expand the first factor by subtracting the mean derivative formulas. Its main term is uniformly negative definite applied to $`D_r(A_j-A_0)`$, with error $`o_j(1)|r|`$ in $`L^2`$ by the preceding estimate and $`C^1`$ convergence of $`p_j`$. Hence $`\|D_r(A_j-A_0)\|_2=o_j(1)|r|`$, proving (S9) by taking rotation derivatives. The scalar $`e_j`$ likewise converges in $`H^1`$.

## 5. Rough rivals and the contact displacement

Consider any such sequence of candidates with the contact condition. In setting 2 take $`K_j\to K_0`$. In setting 1 the walls are uniformly bounded and every limit lies in $`K_*`$. Indeed for any $`z\in\operatorname{supp}\lambda_0`$ choose $`z_j\in\operatorname{supp}\lambda_j`$ tending to it by weak convergence and positivity. At $`z_j/p_j(z_j)`$, contact and the unique supporting plane of $`M_j`$ imply
$$
          \nabla_{\rm amb} P_j(z_j)\cdot x\le1\qquad (x\in K_j).               \tag{S10}
$$
Here the point is on $`\partial K_j`$, so a supporting plane exists and must support $`M_j`$. The limiting planes are exactly the defining planes of $`K_*`$ by (S7). A finite subset already bounds a bounded polyhedron by positive spanning. This proves both assertions. Thus in either case if $`L_j\subseteq K_j`$ and $`\limsup\delta_j\le0`$, compactness and upper semicontinuity force $`L_j\to M_0`$, since $`\Omega(M_j)\to\Omega(M_0)`$ and the limiting comparison is unique. The same sequential argument gives a common interior ball for sufficiently small upper deficits and sufficiently small reference neighborhoods.

Write $`v_j=q_j-p_j,\ t_j=\|v_j\|_2`$ as in (S3). We prove a uniform estimate $`\delta_j\ge c t_j^2`$ for such competitors. Otherwise by shrinking the reference neighborhoods and upper deficits take a contradicting sequence with $`t_j>0,\ \delta_j\le o(1)t_j^2`$. Both gauges converge uniformly to $`p_0`$. Suppress $`j`$ in intermediate inequalities. For $`E=H(v)_{\rm ac}`$, put
$$
 R_A(E)=F(A)+DF(A):E-F(A+E),\qquad
 R=\int\min\{|E|^2,|E|\}\,d\omega+\|H(q)^\perp\|_{\rm TV}.
$$
Uniformly $`R_A(E)\ge c\min\{|E|^2,|E|\}`$ for $`A+E\ge0`$, by the Hessian test of §4, strict concavity on segments to the boundary, and positive $`DF(A)`$ with sublinear growth of $`F`$ at infinity. For continuous $`v`$ with Hessian a measure, (S1) holds by rotation smoothing and weak convergence of the Hessians. Expanding yields
$$
\begin{split}
 \delta={}&\int v\,d\lambda_p+\int C:dH(q)^\perp+\int w(q)R_A(E)\,d\omega\\
 &-\int(w(q)-w(p))DF(A):E\,d\omega\\
 &-\int(w(q)-w(p)-w'(p)v) F(A)\,d\omega .
\end{split}                                                                   \tag{S11}
$$
The pressure term is nonnegative by contact. Bound the cross term by a small multiple of $`R`$ plus $`Ct^2`$, using Young on $`|E|\le1`$ and $`\|v\|_\infty=o(1)`$ elsewhere. Hence $`\delta\ge\int v\,d\lambda_p+cR-Ct^2`$. On the contradicting sequence $`R+\int v\,d\lambda_p=O(t^2)`$.

Set $`u_j=v_j/t_j`$. Then
$$
     H(u_j)=G_j\,d\omega+B_j',\qquad \|G_j\|_2\le C,\quad
                       \|B_j'\|_{\rm TV}=O(t_j),                             \tag{S12}
$$
by retaining $`E_j/t_j`$ on $`|E_j|\le1`$. Integrate its trace against $`u_j`$. These functions are individually Lipschitz, so integration by parts is valid by uniform and $`H^1`$ approximation. The bad part contributes $`O(\|v_j\|_\infty)=o(1)`$. This bounds $`\|\nabla u_j\|_2`$. Rellich compactness and distributional convergence give on a subsequence
$$
      u_j\to u\text{ in }L^2,\quad \|u\|_2=1,\quad
      G_j\rightharpoonup H(u)\text{ in }L^2,\quad u\in H^2 .
$$
The same integration by parts gives convergence of gradient norms, hence strong $`H^1`$ convergence. For any smooth $`\theta`$, $`\int\theta u_j\,d\lambda_j=O(t_j)`$ by positivity on contacts. Expanding by (S1), (S12) and uniform coefficient convergence gives $`\int\theta u\,d\lambda_0=0`$, using the trace of §3. Hence $`u=0`$ in $`L^2(\lambda_0)`$.

In (S11) the determinant remainder on $`|E_j|\le\sqrt{t_j}`$, divided by $`t_j^2`$, has lower integral limit at least $`-\tfrac12\int w(p_0) F''(A_0)[H(u),H(u)]\,d\omega`$. Indeed the retained matrices still converge weakly after division, since the deleted subset of $`|E_j|\le1`$ has vanishing measure and $`G_j`$ is bounded in $`L^2`$. Use uniform Taylor expansion and weak lower semicontinuity. Discard the remaining nonnegative remainders. The two weight terms converge by strong $`L^2`$ against weak $`L^2`$ and uniform convergence, with the part $`|E_j|>1`$ of the cross term bounded after division by $`C\|v_j\|_\infty`$. Thus
$$
 0\ \ge\ \liminf_j\delta_j/t_j^2
       \ \ge\ \liminf_j\int v_j/t_j^2\,d\lambda_j-\tfrac12J''(p_0)[u,u].     \tag{S13}
$$

Here the pressure term cannot simply be dropped for a singular reference. Let $`V`$ be any smooth tangent vector field and let $`\Phi_t`$ be its flow. At every $`z\in\operatorname{supp}\lambda_j`$, (S10) implies
$$
 q_j(\Phi_t(z))\ \ge\ \nabla_{\rm amb}P_j(z)\cdot\Phi_t(z).
$$
The right side and $`p_j(\Phi_t(z))`$ agree to first order at zero, with second-order difference given by $`A_j`$. With $`t=t_j`$, uniform $`C^2`$ convergence gives
$$
 \int\frac{v_j}{t^2}\,d\lambda_j
 \ \ge\ \int\frac{u_j-u_j\circ\Phi_t}{t}\,d\lambda_j
            -\tfrac12\int A_j[V,V]\,d\lambda_j+o(1).                         \tag{S14}
$$
The first term on the right tends to $`-\int \nabla u\cdot V\,d\lambda_0`$. Here are details of this difference quotient with moving measures.

In (S1) write the pairing as the sum of coefficients times $`H(u_j),\nabla u_j,u_j`$, integrating the Hessian as a measure. In the composed pairing, the chain rule gives the leading tensor at $`y=\Phi_t(z)`$ as the pushforward of $`-C_j`$, namely
$$
 -|\det d\Phi_t(z)|^{-1}\,d\Phi_t(z)C_j(z)d\Phi_t(z)^* .
$$
This follows first for smooth functions and then by smoothing $`u_j`$ with convergence in $`H^1`$, uniformly and weakly in the second derivative measures for each fixed $`j,t`$. Lower coefficients consist of the transported $`-e_j`$ with Jacobian and contractions of transported $`C_j`$ with smooth tensors vanishing at $`t=0`$, from second derivatives of the map and the identity term in $`H`$. Thus the coefficient differences divided by $`t`$ converge strongly in $`L^2`$ to their corresponding derivatives with the indicated difference sign at the limiting coefficients. Indeed pullback by an inverse smooth flow has difference quotients bounded $`H^1\to L^2`$ by integrating along trajectories with bounded Jacobians. Use (S9) and smooth density for the limits. The leading difference quotient also has supremum $`o(1/t)`$, since $`C_j\to C_0`$ uniformly and the maps converge in $`C^1`$ to the identity. Its pairing with $`B_j'`$ in (S12) is therefore $`o(1)`$. Pair the remaining strong coefficient limits with $`G_j,\nabla u_j,u_j`$. The resulting functional of $`u`$ is continuous on $`H^2`$, and on smooth functions equals $`-\int\nabla u\cdot V\,d\lambda_0`$ by differentiating the flow with fixed limiting measure. The trace bound extends this identity to $`H^2`$.

Taking the supremum of the limit in (S14) over smooth $`V`$, dense in $`L^2(\lambda_0)`$ for tangent fields by projection and continuous approximation, gives
$$
        \liminf_j\int \frac{v_j}{t_j^2}\,d\lambda_j
                   \ge \tfrac12\int|\nabla u|^2_{A_0^{-1}}\,d\lambda_0 .
$$
Equations (S13) and (S8) contradict one another. This proves $`\delta\ge c t^2`$ at small upper deficits, so negative deficits and all distinct ties are excluded. Formula (S11) now gives $`R+\int v\,d\lambda_p\le C\delta`$. Testing $`\operatorname{tr}H(v)`$ against $`v`$ as in (S12) gives $`\|\nabla v\|_2^2\le C\delta`$. This proves (S3).

## 6. The optimal Hausdorff orders

Put $`\eta=\|v\|_\infty`$, comparable to $`d_H(L,M)`$ under the common inner and outer ball bounds by the radial formula and dilations. For small deficits $`\eta`$ can be required uniformly small by choosing the reference neighborhood and the deficit threshold small as in §5. On each great circle $`v''\ge-C`$ distributionally by convexity of $`q`$ and the uniform $`C^2`$ bound on $`p`$. Comparing values at distances $`\sqrt\eta`$ in both directions gives $`\operatorname{Lip}(v)\le C\sqrt\eta`$. At a point attaining the absolute maximum, a ball of radius $`\rho=c_0\sqrt\eta`$ with $`c_0`$ small has one sign and $`|v|\ge\eta/2`$.

The Laplacian $`\Delta v`$ splits as an $`L^2`$ term of norm $`O(\sqrt\delta)`$ and a measure of variation $`O(\delta)`$ by (S3), separating $`|E|\le1`$ as before. Use the zero-mean Green kernel of the spherical Laplacian averaged about the point over a smooth probability bump in the ball of radius $`\rho`$, of density bounded by $`C\rho^{-m}`$. For completeness the radial kernel $`G(r)`$ with $`-\Delta G=\delta_{\rm pole}-1/|\mathbb S^m|`$ has
$$
 G'(r)=-\frac{\int_r^\pi(\sin s)^{m-1}\,ds}{|\mathbb S^m|(\sin r)^{m-1}},
$$
by radial integration, with the additive constant chosen for zero mean. The flux at zero gives unit mass. Thus the averaged kernel is bounded by $`C(1+|\log(r+\rho)|)`$ for $`m=2`$ and $`C(r+\rho)^{2-m}`$ for $`m>2`$, by direct integration inside $`2\rho`$ and the triangle inequality outside. Its $`L^2`$ norm is bounded by $`C`$ for $`m<4`$, $`C\sqrt{1+|\log\rho|}`$ for $`m=4`$, and $`C\rho^{2-m/2}`$ for $`m>4`$. Green representation against the smooth bump, with mean term bounded by $`C\sqrt\delta`$, gives
$$
    \eta\le C\big[\sqrt\delta(1+\|G_{\rm av}\|_2)
                       +\delta\|G_{\rm av}\|_\infty\big].
$$
Inserting the indicated $`\rho`$ yields (S2) in all cases. For instance the second term for $`m>2`$, if dominant, gives $`\delta\ge c\eta^{m/2}`$, and for $`m=2`$ gives $`\delta\ge c\eta/(1+|\log\eta|)`$. Larger deficits are harmless by the uniform diameter bound in §5 and monotonicity of $`\Phi_m`$.

To test the orders at any fixed pair with $`K\ne M`$, use a small buffered coordinate ball in $`p>p_K`$. A nonnegative $`C^\infty`$ addition $`v`$ supported there with sufficiently small $`C^2`$ norm produces a feasible convex gauge and $`\int v\,d\lambda_p=0`$. Taylor expansion gives $`0\le\delta\le C\|v\|_{H^2}^2`$. For $`m<4`$ take $`\eta`$ times a fixed bump of unit maximum. For $`m>4`$ take a bump of height $`\eta`$ at scale $`R\sqrt\eta`$ for fixed large $`R`$, giving squared norm $`O(\eta^{m/2})`$. For $`m=4`$ choose a fixed $`a>0`$ with the coordinate ball of radius $`a`$ inside the patch, and a radial smooth cutoff $`\chi`$ supported inside radius $`a/2`$, identically one near zero, between zero and one. Put
$$
               v(y)=\eta\,\chi(y)
                      \frac{\log(a^2/(|y|^2+\eta))}{\log(a^2/\eta)} .
$$
For small $`\eta`$ the maximum is $`\eta`$. Second derivatives are bounded by $`C\eta/[(|y|^2+\eta)\log(a^2/\eta)]`$, giving a vanishing $`C^2`$ norm. Integrating their squares in dimension four costs $`O(\eta^2/\log(a^2/\eta))`$, and the lower derivatives cost no more. These are the required matching sequences.

## 7. Scope and inputs

The stationary body can be nonsmooth at third order and need not be of elliptic type. At a smooth candidate the test in (S1) is equivalent by (S7) at that candidate to $`T\ge0`$ and equality of wall and body supports on the support of $`DT`$. Vanishing pressure in the free region is allowed even on open patches. For a singular reference one cannot conclude that the gradient vanishes from the zero trace alone. The flow estimate (S14) recovers the missing part of the second variation. For example a seam occurs already with $`s(n)=\max(a,|n_d|)`$, $`0<a<1`$. This is a positive even support, so $`s^{-(m+2)}`$ satisfies the classical Minkowski existence conditions. Its transverse derivative jump gives a nonzero singular part of $`H(s)`$. In general, the trace of a smooth defining function of a seam on it is zero while its gradient there is nonzero.

The inputs are NR1 §§1–2 and 6, Criterion (R1)–(R6), Elliptic (E1)–(E6) and Compactness. The reference details and the comparisons used here are provided above, using classical background on Alexandrov differentiability, affine area upper semicontinuity and the normal formula, the area formula, compactness, mixed volumes and Sobolev approximation. For the normal convention see [Schneider, equation (3)](https://home.mathematik.uni-freiburg.de/rschnei/Aff.surf.ell.type.pdf). For the precise positive-density regularity and mixed inequality see Böröczky, Figalli and Ramos, [Theorem 9.2.6](https://www.renyi.hu/~carlos/Book-Brunn-Minkowski.pdf#page=411) and [Theorem 7.4.7](https://www.renyi.hu/~carlos/Book-Brunn-Minkowski.pdf#page=288). Elliptic uses a uniform trace margin for its near-reference self-maximization argument. The present criterion only imposes nonnegativity and contact for the candidate, using either reference in §1. The conclusion for setting 1 is conditional on finding a $`C^2`$-near stationary candidate. It does not show general uniqueness in arbitrary containers, or even assert regularity of all maximizers in walls near a singular reference.

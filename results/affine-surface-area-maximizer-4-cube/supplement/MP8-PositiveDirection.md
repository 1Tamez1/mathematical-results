# Note MP8. A strictly positive free second variation forces distinct global maximizers

## 1. Statements

Put $`m=d-1\ge2,\ \beta=1/(m+2),\ \alpha=1-\beta`$. Use
$`\Omega(L)=\int_{\partial L}\kappa_L^\beta\,dS`$
with a.e. generalized curvature on convex bodies, zero on thin compact convex sets. A tie means that at least two distinct nonempty compact convex subsets of one bounded convex body with interior achieve the global maximum of $`\Omega`$ in that body. Put $`H(h)=\nabla^2_S h+h I`$. Let $`M`$ have smooth support $`h`$ with $`B=H(h)>0`$. Write
$$
  D=\det B,\quad s=D^{-\beta},\quad T=\operatorname{tr}(B^{-1}H(s)),\qquad
  {\cal Q}(\psi)=\alpha\int_{\mathbb S^m}sD
           \big[\alpha(\operatorname{tr}X)^2-\operatorname{tr}(X^2)\big]\,d\omega,
       \qquad X=B^{-1}H(\psi),
$$
where $`\omega`$ is ordinary spherical area. Consider the sign test
$$
 T\ge0,\qquad
 \exists\ \psi\in H^2(\mathbb S^m)\text{ real with }
                    T\psi=0\text{ a.e.},\qquad {\cal Q}(\psi)>0 .             \tag{1}
$$
The form is the continuous quadratic extension of the support second variation. No absolute-value $`H^2`$ condition is imposed.

**M22.** If (1) holds at any such $`M`$, then there is a tie in this dimension with a **smooth positively curved wall**.

**M23.** If moreover $`M`$ is the unique maximizer in itself, there are smooth positively curved walls $`K_j\to M`$ in $`C^\infty`$ with ties. Fix an interior origin of $`M`$ and use spherical gauges there. With $`p`$ the gauge of $`M`$, there are numbers $`t_j>0`$ tending to zero such that
$$
 \|p_{K_j}-p\|_2\le C t_j,\qquad
 \sup_{L\text{ maximizes in }K_j}\|p_L-p\|_2\le C t_j,\qquad
 \operatorname{diam}_{L^2}\{p_L:L\text{ maximizes in }K_j\}\ge c t_j .        \tag{2}
$$
In fact the separated optimizers may be distinguished at this scale by a fixed finite-dimensional orthogonal projection. The gauges in (2) are defined for all sufficiently large $`j`$.

**M24.** Consequently, for a smooth positively curved $`M`$ maximizing uniquely in itself, strict negativity on the nonzero $`H^2`$ pressure kernel implies uniqueness in all sufficiently close Hausdorff walls, and a strictly positive direction in this kernel implies ties arbitrarily close even among smooth walls. For walls approaching such an $`M`$, the sign test thus leaves only the nonpositive form with nonzero nullspace undecided when strict negativity fails. Global uniqueness in a dimension would force $`{\cal Q}\le0`$ on this kernel at **every** smooth positively curved body with $`T\ge0`$, without a prior self-maximality hypothesis.

These are implications. No example satisfying (1), unconditional tie or assertion of global uniqueness is claimed.

## 2. Passing to gauges and a finite-dimensional subspace

When $`M`$ fails to maximize uniquely in itself, $`T\ge0`$ alone gives a smooth positively curved wall with a tie by [AF1, F3](AF1-AffineFlow.md). We may therefore assume throughout the construction that $`M`$ maximizes uniquely in itself. Use the fixed interior origin as zero. For spherical gauges $`q`$ near $`p`$ write
$$
       J(q)=\int q^{-m}F\big(H(q)_{\rm ac}\big)\,d\omega,
           \qquad F(A)=(\det A)^\beta .
$$
This is the affine area by [NR1, §2](NR1-Nonround.md), with the density matrix taken before the determinant for nonsmooth gauges. At $`p`$, $`A=H(p)>0`$ smoothly. Let $`\lambda=-J'(p)`$ denote the smooth pressure density relative to $`\omega`$. It is nonnegative, since its measure is the pushforward of $`\alpha D T h/(p\circ z)\,d\omega`$ by the smooth diffeomorphism $`n\mapsto z(n)`$ from outer normal to radial direction. On the closed real Hilbert subspace
$$
                   {\cal H}=\{u\in H^2:\lambda u=0\text{ a.e.}\}
$$
consider $`Q(u)=J''(p)[u,u]`$, again the quadratic extension from smooth variations. By NR1 §2 it equals $`{\cal Q}(-h(u/p)\circ z)`$, with the displayed support velocity giving a linear isomorphism to the support pressure kernel. In particular (1) gives a positive direction. Also by [OS1, O1](OS1-OneSided.md),
$$
                  0\ne u\in{\cal H},\quad u\ge0\quad\Longrightarrow
                                   Q(u)<0 .                                \tag{3}
$$
Indeed the associated support velocity is one-signed. The sign of general $`u`$ remains unrestricted.

Let $`Q(u,v)`$ be the polarized form. There is a finite-dimensional nonzero subspace $`E\subset{\cal H}`$ with $`Q\ge0`$ on $`E`$, $`Q<0`$ on every nonzero vector in its $`L^2`$-orthogonal complement in $`{\cal H}`$, and
$$
        Q(u,v)=Q(\Pi u,v)\qquad (u\in{\cal H},\ v\in E)                     \tag{4}
$$
for the $`L^2`$ projection $`\Pi`$ onto $`E`$. In fact
$`Q(u)\le C\|u\|_2^2-c\|u\|_{H^2}^2`$:
$`F''(A)`$ is uniformly negative definite on the compact positive range here since $`m\beta<1`$. Absorb the mixed term in $`J''`$ by Young's inequality and use the spherical Hessian estimate with an $`L^2`$ term. Thus $`a(u,v)=C_0\langle u,v\rangle_2-Q(u,v)`$ is an equivalent Hilbert inner product on $`{\cal H}`$ for $`C_0>0`$ large. The operator with $`a(Su,v)=\langle u,v\rangle_2`$ is positive, compact and self-adjoint by compact $`L^2`$ embedding. Take the span of eigenvectors with eigenvalue at least $`1/C_0`$. The spectral theorem gives the claims, including all null modes of the form. Fix $`e\in E`$ with $`Q(e)>0`$ and $`\|e\|_2=1`$.

## 3. Smooth walls with two competitors

Let $`{\mathbb B}_E`$ be the closed unit ball of $`E`$ for the $`L^2`$ norm. For $`v\in{\mathbb B}_E`$ put $`r=1-\|v\|_2`$. We will construct a family of walls with gauges
$$
       P_j(v)=p+t_j(v_j-r a_j),\qquad
      q_j^\pm(v)=p+t_j(v_j\pm r e_j)                                       \tag{5}
$$
for the two trial gauges. Here $`v_j,e_j,a_j`$ are the same nonnegative-kernel smoothings of $`v,e,|e|`$, respectively, with $`v\mapsto v_j`$ linear. In particular $`a_j\ge|e_j|`$ and both trial bodies are contained in the wall. The two trials coincide with the wall on the parameter sphere $`r=0`$. The wall family is continuous in $`v`$ for each $`j`$.

We give details of the scales to handle kernels which may lack smooth dense test functions. Let $`Z`$ be the closed set where $`\lambda`$ and all its derivatives vanish. Almost every point of $`\{\lambda=0\}`$ lies in $`Z`$. This follows by first-order locality on level sets applied successively to every derivative in a countable smooth atlas. Thus all functions in $`{\cal H}`$ vanish a.e. outside $`Z`$. Use positive smooth approximate identities supported within distance $`\epsilon`$, tending to the identity in $`H^2`$ there for $`H^2`$ inputs and in $`L^2`$ for $`L^2`$ inputs. For example take a fixed finite system of buffered charts, multiply by a smooth nonnegative partition of unity, convolve in the charts with nonnegative bumps at a sufficiently small constant times $`\epsilon`$, and add the outputs on the sphere. The $`L^2`$ to $`C^l`$ bounds grow at most polynomially in $`1/\epsilon`$ for each fixed $`l`$. Their outputs on our data are supported in the $`\epsilon`$-neighborhood of $`Z`$, where $`\lambda`$ is $`O_N(\epsilon^N)`$ for every $`N`$ by Taylor's theorem.

Choose $`\epsilon_j\downarrow0`$ and $`t_j\downarrow0`$ so that uniformly in the parameter
$$
\begin{gathered}
 v_j-v\to0\ \text{in }H^2,\quad e_j-e\to0\ \text{in }H^2,\quad
 a_j-|e|\to0\ \text{in }L^2,\\
 t_j(v_j,e_j,a_j)\to0\ \text{in every }C^l,\qquad
 \int\lambda(|v_j|+|e_j|+a_j)\,d\omega=o(t_j).                               \tag{6}
\end{gathered}
$$
For the last two requirements, at step $`j`$ use $`t_j=\epsilon_j^{L_j}`$ for a fixed sufficiently large power dominating all derivative bounds through $`j+2`$, then take $`\epsilon_j`$ small using the vanishing estimate with $`N>L_j`$. The other convergences are uniform by finite dimensionality of the input family. This constructs smooth positive gauges with $`H>0`$ in (5), after omitting finitely many indices. The positive homogeneous extensions are convex by their Hessian condition. The bodies have smooth boundary with positive Gauss curvature and approach $`M`$ in $`C^\infty`$, equivalently in gauges or supports by the smooth radial and normal diffeomorphisms.

By (6) the linear area term for the trials is $`o(t_j^2)`$. The quadratic expansion is uniform since their unscaled velocities are bounded in $`H^2`$ and the actual changes tend to zero in $`C^2`$. Indeed the integrand in $`q,H(q)`$ has uniformly continuous second derivative on the compact positive range. Therefore every optimizer with gauge $`q`$ in this wall satisfies
$$
       J(q)-J(p)\ge \tfrac12 t_j^2\big(Q(v)+r^2 Q(e)\big)-o(t_j^2),          \tag{7}
$$
by averaging the two trial values. The wall change has ordinary $`L^2`$ norm bounded by $`C t_j`$. All optimizers tend uniformly in Hausdorff distance to $`M`$ as $`j\to\infty`$, by upper semicontinuity of affine area, (7), compactness and the assumed self-uniqueness. This proves existence of their gauges at the stated origin for large $`j`$. In (7) for any earlier indices one can simply use the optimizer's area.

## 4. Limits of actual maximizers

Choose $`v=v^{(j)}\to v_*`$ in $`{\mathbb B}_E`$, and any maximizing gauges $`q`$ in these walls. Set $`w=q-p`$. Then
$$
             w\ge t_j(v_j-r a_j),\qquad
                   \int\lambda w_-\,d\omega=o(t_j^2)                       \tag{8}
$$
by containment and (6). We prove that $`w/t_j`$ is precompact in $`L^2`$, and that every limit $`u`$ satisfies, with $`r_*=1-\|v_*\|_2`$,
$$
         u\in{\cal H},\qquad u\ge v_*-r_*|e|,\qquad
                   Q(u)\ge Q(v_*)+r_*^2 Q(e).                              \tag{9}
$$

Here it is important to allow nonregular optimizing bodies. We spell out the second-order argument of [SC1, (S11)–(S12)](SC1-Stationary.md) and OS1 §4 for the slight sign change in (8). For $`E_w=H(w)_{\rm ac}`$, let
$$
     R_w=\int \min\big(\|E_w\|_{\rm F}^2,\|E_w\|_{\rm F}\big)\,d\omega
                       +\|H(q)^\perp\|_{\rm TV},
$$
where $`\perp`$ denotes the singular part and $`\mathrm F`$ the Frobenius norm. Write $`W(p)=p^{-m}`$. Then
$$
\begin{split}
 J(p)-J(q)={}&\int\lambda w\,d\omega+
       \int W(p)DF(A):dH(q)^\perp\\
 &+\int W(q)\big[F(A)+DF(A):E_w-F(A+E_w)\big]\,d\omega\\
 &-\int (W(q)-W(p)) DF(A):E_w\,d\omega\\
 &-\int (W(q)-W(p)-W'(p)w)F(A)\,d\omega .                                 \tag{10}
\end{split}
$$
Here the first derivative pairing is distributional with smooth coefficients. The singular and determinant remainders dominate $`cR_w`$, by positive definiteness of $`DF`$, uniform negative definiteness of $`F''`$ near the reference range, strict tangent gap away from equality and sublinear growth at infinity. Absorb the mixed term by Young's inequality for $`\|E_w\|_{\rm F}\le1`$ and by $`\|w\|_\infty=o(1)`$ on the rest. By (7)–(8), for $`\sigma_j=\max(t_j,\|w\|_2)`$,
$$
              R_w+\int\lambda|w|\,d\omega\le C\sigma_j^2 .
$$
Hence $`H(w/\sigma_j)=G_j\,d\omega+B_j'`$, with $`G_j`$ bounded in $`L^2`$ by keeping $`E_w/\sigma_j`$ on $`\|E_w\|_{\rm F}\le1`$, and $`\|B_j'\|_{\rm TV}\le C\sigma_j`$. Testing the trace against $`w/\sigma_j`$ shows boundedness in $`H^1`$, since the measure error costs $`O(\|w\|_\infty)`$. This integration by parts is justified by smooth approximation uniformly and in $`H^1`$ of each Lipschitz test. Thus after extraction
$$
              w/\sigma_j\to U\text{ in }L^2,\qquad
              G_j\rightharpoonup H(U)\text{ in }L^2,\qquad U\in{\cal H}.
$$
Indeed $`H(U)`$ is identified distributionally, giving $`U\in H^2`$, and the pressure restriction follows from the $`\lambda|w|`$ bound.

For the area comparison (10), retain the nonnegative determinant remainder only on $`\|E_w\|_{\rm F}\le\sqrt{\sigma_j}`$. The discarded part of $`G_j`$ is on a set of vanishing area, so this further restriction preserves its weak limit. A uniform Taylor expansion and weak lower semicontinuity bound the lower limit of this retained remainder divided by $`\sigma_j^2`$ by the corresponding nonnegative quadratic term from below. The mixed term on $`\|E_w\|_{\rm F}>1`$ costs $`O(\|w\|_\infty)`$ after division. The two weight terms thus have their quadratic limits by strong $`L^2`$ convergence against weak $`L^2`$, and uniform convergence $`w\to0`$. Dropping the singular term and using (8) gives
$$
                \limsup_j\frac{2(J(q)-J(p))}{\sigma_j^2}\le Q(U).
$$
If $`\|w\|_2/t_j`$ were unbounded, take a subsequence diverging to infinity. Then $`\|U\|_2=1`$ and $`U\ge0`$ by (8) and the bounded $`L^2`$ norms on its right after division by $`t_j`$. Inequality (7) gives $`Q(U)\ge0`$, contradicting (3). Thus $`\|w\|_2\le C t_j`$ uniformly. Repeating the argument with $`t_j`$ in place of $`\sigma_j`$ now proves (9), including precompactness. In particular no regularity of the actual maximizers was presumed.

## 5. Forcing a tie by varying the wall

Define the nonempty compact sets in $`E`$
$$
          G_j(v)=\{\Pi((q-p)/t_j):q\text{ maximizes in the wall }P_j(v)\}.
$$
They are uniformly bounded. For each fixed sufficiently large $`j`$ this correspondence is upper semicontinuous. Indeed the walls vary continuously, and their maximum values vary continuously by monotonicity and homogeneity of the maximum, using dilations about the common interior origin. Limits of maximizing bodies maximize in the limit wall by upper semicontinuity of affine area. The common inball for the optimizers gives continuity of the gauges under these limits.

For any convergent $`v^{(j)}\to v_*`$ and $`z_j\in G_j(v^{(j)})`$ converging to $`z`$, there is by (9) some $`u`$ as there with $`z=\Pi u`$. If $`\|v_*\|_2<1`$, (9) gives $`Q(u)>0`$, so $`z\ne0`$ by the choice of $`E`$. If $`\|v_*\|_2=1`$, we have $`u-v_*\ge0`$ and $`Q(u)\ge Q(v_*)\ge0`$. Either $`u=v_*`$, giving $`z=v_*`$, or $`Q(u-v_*)<0`$ by (3). In the latter case
$$
      2Q(z,v_*)=Q(u)+Q(v_*)-Q(u-v_*)>2Q(v_*) ,
$$
using (4). In particular $`z`$ cannot be any nonpositive multiple of $`v_*`$. By compactness these two exclusions give an $`\eta>0`$ such that, for all large $`j`$,
$$
  \operatorname{dist}(0,G_j(v))\ge\eta\quad(v\in{\mathbb B}_E),\qquad
  \operatorname{dist}(G_j(v),-\mathbb R_{\ge0}v)\ge\eta
                                     \quad(\|v\|_2=1).                      \tag{11}
$$

For each such $`j`$, some $`G_j(v)`$ has diameter at least $`\eta/4`$. Otherwise for every center $`v`$ choose a point $`z_v\in G_j(v)`$. By upper semicontinuity there is a relative neighborhood of $`v`$ on which all the sets are contained in the ball of radius $`\eta/2`$ about $`z_v`$. Use a finite subcover and a subordinate continuous partition of unity to form the convex averages $`Z(v')`$ of these centers' points. This continuous map lies within $`\eta/2`$ of each point in $`G_j(v')`$. It avoids zero everywhere and avoids the nonpositive ray through $`v'`$ on the sphere, by (11). But $`v'\mapsto-Z(v')/\|Z(v')\|_2`$ is a continuous self-map of the closed ball, with no possible fixed point even on its sphere. This contradicts Brouwer's theorem. Taking the wall at a parameter with the claimed diameter proves (2), even after projection in the last bound. This proves M23 and finishes M22.

Finally [NR1, §1](NR1-Nonround.md) gives the strict-negative side of M24 using $`K_0=M`$. The pressure sign at a smooth self-maximizer follows from inward support variations. For the other side apply M23. In particular the existence of a positive direction at a smooth positively curved body with $`T\ge0`$ would contradict universal uniqueness by M22.

## 6. Scope and checks

The proof never requires either of the two trials to be a global optimizer. Positivity supplies an interior value gain in the parameter ball, while one-sided negativity controls both the scale and the boundary of that ball. When $`\dim E=1`$, (11) forces opposite signs at the two endpoints and the same argument reduces to the intermediate value obstruction. When $`Q`$ has null modes they are retained in the parameter space, since merely removing the positive directions would leave a possible zero projection in the boundary argument. At a ball the pressure is positive and the kernel is zero. At smooth $`M`$ with $`T\ge0`$ satisfying (1), every witnessing velocity must violate the absolute-value $`H^2`$ restriction by OS1. Neither a nonnegative test alone nor stationarity of two bodies supplies the strict hypothesis here.

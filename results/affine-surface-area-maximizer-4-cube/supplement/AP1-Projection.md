# Note AP1. A projective comparison for enclosed bodies and a rigidity test for competing projections

## 1. Statement

Let $`d=m+1\ge3,\ \beta=1/(m+2),\ b=m\beta,\ \alpha=1-\beta`$. Fix a compact convex body $`K`$ with interior in $`\mathbb R^d`$, use generalized affine area $`\Omega(N)=\int_{\partial N}\kappa_N^\beta\,dS`$, and set it to zero on thin compact convex sets. Let $`M\subseteq K`$ be a convex body satisfying either hypothesis.

* It is a global maximizer. In this case no regularity is assumed.
* It is a smooth positively curved stationary candidate. Precisely, with $`h=h_M,\ H(g)=\nabla^2_Sg+gI,\ B=H(h)>0,\ D_0=\det B`$, its support variation measure
$$
           d\mu=\alpha D_0\operatorname{tr}(B^{-1}H(D_0^{-\beta}))\,d\omega
$$
is nonnegative and supported where $`h=h_K`$. Global optimality is **not** assumed here.

Write $`x=(y,z)`$ in any orthonormal splitting with $`y\in\mathbb R^m`$ and last axis a unit vector $`e`$. Write $`\pi x=y`$, $`D=\pi M,\ d\nu_N=\kappa_N^\beta\,dS`$, and $`c_N=\int \pi x\,d\nu_N(x)/\Omega(N)`$ when the denominator is positive. Let
$$
  {\mathsf P}=\begin{pmatrix}A&u\\ \ell^t&a\end{pmatrix}\in GL(m+1),\qquad
  l(y)=a+\ell\cdot y>0\quad(y\in D),\qquad
  T(y)=(Ay+u)/l(y).
$$
For every convex body $`N\subseteq K`$ with $`\pi N=T(D)`$ one has
$$
 \boxed{\quad C=(m+2)l(c_M)-\operatorname{tr}{\mathsf P}\ \ge0,\qquad
       \int l(T^{-1}\pi x)^m\,d\nu_N(x)
               \ \le\ (|\det{\mathsf P}|\,C)^b\,\Omega(M).\quad}               \tag{A1}
$$
This is homogeneous in the representative of the projective map. Replacing $`{\mathsf P}`$ by a positive scalar multiple multiplies both sides of the comparison by the $`m`$-th power of that scalar. A further nonnegative gap is given in (A5). In the smooth stationary case $`C>0`$, and equality at positive left side requires $`T=\operatorname{id}`$ and $`N=M`$.

For affine $`T(y)=Ay+u`$ this gives
$$
 \operatorname{tr}A\le m+1,\qquad
       \Omega(N)\le[|\det A|(m+1-\operatorname{tr}A)]^b\,\Omega(M).             \tag{A2}
$$
In particular a homothetic copy $`R D+u`$ with $`R>0`$ inside $`\pi K`$ has $`R\le1+1/m`$. The bounds apply also to the mass of a rival above $`T(D)`$ when its projection contains $`T(D)`$, by cutting the rival to that base.

Two consequences concern possible **distinct global maximizers** $`M,N`$ in the same $`K`$.

1. No projection along a line can satisfy $`\pi N=A\pi M+u`$ with all eigenvalues of $`A`$ real and positive. This includes translations, arbitrary positive homotheties and positive unipotent shears in the projection. No diagonalizability is required.
2. If $`\pi N=T(D)`$ as above, and all eigenvalues of $`{\mathsf P}`$ are real and positive, then necessarily
$$
                        l(c_M)\,l_-(c_N)>1,                                 \tag{A3}
$$
where $`l_-`$ is the corresponding denominator for the **matrix inverse** $`{\mathsf P}^{-1}`$. In particular $`T(c_M)=c_N`$ is impossible.

The theorem requires a relation between the two projections for a full-body comparison. It does not assert such a relation for arbitrary maximizers.

## 2. Interpolating the fibers

For any body with base $`D'`$ write its fibers on $`\operatorname{int}D'`$ as $`[g_-(y),-g_+(y)]`$, where both $`g_\pm`$ are convex. Put $`F(U)=(\det U)^\beta`$. The projected affine area has density
$$
                  f(y)=\sum_{\sigma=\pm}F((D^2g_\sigma)_{\rm ac}(y))
                          \quad(y\in\operatorname{int}D')
$$
and no edge mass. The slope factors cancel in the graph formula at Alexandrov points. Over $`\partial D'`$, use the cylinder $`\partial D'\times\mathbb R`$ with surface measure the product of $`\mathcal H^{m-1}`$ and length by local Lipschitz parametrizations. Fiber endpoints there are null. At the other points a line segment in the boundary has the point in its relative interior, giving zero curvature at every regular second-order point. This proves the formula. Cutting to a smaller full-dimensional base simply restricts the integral to that base. Any such base inside $`\pi K`$ is the projection of the body obtained by cutting $`K`$, since interior projection points are projections of interior points.

Pull $`N`$ back to $`D`$ with functions $`p_\sigma(y)=l(y)g_{N,\sigma}(T(y))`$. They are convex by perspective, since clearing the positive affine denominator turns the convexity inequality into a weighted one. For each of them,
$$
 D^2p_\sigma=l\, (DT)^t D^2 g_{N,\sigma}(T) DT,\qquad
 |\det DT|=|\det{\mathsf P}|/l^{m+1}.
$$
The Hessian identity follows by the chain rule with $`lT`$ affine, at almost every point since $`T`$ is a diffeomorphism. The determinant follows by the block determinant identity, or by subtracting $`T(y)`$ times the last row after translating $`y`$ to zero. Write $`P_\sigma=(D^2 p_\sigma)_{\rm ac}`$, $`U_\sigma=(D^2g_{M,\sigma})_{\rm ac}`$ and $`f_P=\sum F(P_\sigma)`$. Then
$$
           \int_D f_P=|\det{\mathsf P}|^{-b}
                    \int l(T^{-1}\pi x)^m\,d\nu_N(x),                       \tag{A4}
$$
because $`1-2\beta=b`$ and $`b(m+2)=m`$.

For $`\gamma>0`$ and small $`t\ge0`$, use $`{\mathsf P}_t=(1-t)I+t\gamma{\mathsf P}`$ with associated denominator $`l_t`$ and map $`T_t`$. Over $`T_t(y)`$ take the negative-upper and lower graph functions
$$
               \frac{(1-t)g_{M,\sigma}(y)+t\gamma p_\sigma(y)}{l_t(y)} .
$$
They define by closure a convex body $`M_t\subseteq K`$, by perspective with the inverse matrix and the interval order. Indeed the endpoints and all fiberwise combinations are convex combinations of corresponding points of $`M,N`$ with weights $`(1-t)/l_t,\ t\gamma l/l_t`$. The Hausdorff change is $`O(t)`$ for fixed data by this description, using interior base fibers and closure. Applying (A4) locally in reverse gives
$$
 \Omega(M_t)=|\det{\mathsf P}_t|^b
   \int_D l_t^{-m}\sum_{\sigma=\pm} F((1-t)U_\sigma+t\gamma P_\sigma)\,dy .
$$
Write
$$
 G_\gamma=\sum_{\sigma=\pm}
  \left[F((U_\sigma+\gamma P_\sigma)/2)
              -(F(U_\sigma)+\gamma^b F(P_\sigma))/2\right]\ge0 .
$$
Determinant-root concavity and $`0<b<1`$ give the sign. By interpolating from zero to the midpoint, the sum in the last integral for $`0\le t\le1/2`$ is at least $`(1-t)f_M+t\gamma^b f_P+2tG_\gamma`$. The gap is integrable by the affine area formula for the body with averaged graph functions on $`D`$. The weight has uniform derivative at zero. Thus
$$
 \liminf_{t\downarrow0}\frac{\Omega(M_t)-\Omega(M)}t
      \ge \gamma^b\int_D f_P+2\int_D G_\gamma
                           -(1-b+b\gamma C)\Omega(M).                       \tag{A5}
$$
Indeed the derivative of the weight is $`b(\gamma\operatorname{tr}{\mathsf P}-m-1)-m(\gamma l-1)`$, and the graph term contributes another $`-1`$ times the initial density.

The left side is nonpositive under global maximality. It is also nonpositive for a smooth stationary candidate by §3. Hence $`C\ge0`$ by taking $`\gamma`$ large. If $`C=0`$ the same limit forces the integral of $`f_P`$ to vanish. Otherwise put $`\gamma=1/C`$ in (A5) and use (A4), proving (A1). The affine specialization and the trace bound on homotheties follow immediately.

## 3. Smooth stationary candidates against rough competitors

Choose an interior origin for $`M`$ for the radial argument alone. Let $`p`$ be the spherical gauge of $`M`$, $`q_t`$ that of $`M_t`$, and $`v_t=q_t-p`$. Then $`\|v_t\|_\infty=O(t)`$ by the common ball bounds and radial dilation comparison. In direction $`z_0=z_0(n)`$ corresponding to outer normal $`n`$, the radial pressure is the pushforward
$$
                   \lambda=(z_0)_\#((h/(p\circ z_0))\mu).
$$
This is the negative first gauge variation by differentiating $`\max_{z_0} n\cdot z_0/p(z_0)`$, as in [SC1, (S7)](SC1-Stationary.md) at a smooth body. The supports in this formula are relative to the chosen origin. The pressure is nonnegative, and $`v_t\ge0`$ on its support by contact.

For $`E=(H(v_t))_{\rm ac}`$ one has
$$
 \Omega(M)-\Omega(M_t)\ \ge\ \int v_t\,d\lambda
   +c\left(\int\min(|E|^2,|E|)\,d\omega+\|H(q_t)^\perp\|_{\rm TV}\right)-O(t^2).    \tag{A6}
$$
This local estimate uses no reference hypothesis from SC1. In the radial formula $`\Omega=\int p^{-m}F(H(p)_{\rm ac})`$, expand at $`p`$ using the supporting plane of $`F`$ at $`H(p)>0`$. Its nonnegative gap dominates $`c\min(|E|^2,|E|)`$ on $`H(p)+E\ge0`$, by strict negative Hessian near the reference, strict concavity and sublinear growth at infinity. Counting the linear term against the full Hessian measure gives an extra positive cost against its singular part since $`DF(H(p))>0`$. This integration by parts is valid by rotation smoothing. Expanding the weight costs $`O(t^2)+C t\int |E|`$, and the latter term is absorbed with another $`O(t^2)`$ error using the gap. This proves (A6) and the upper derivative bound needed in (A5).

Suppose now equality holds in (A1) with positive left side. For $`\gamma=1/C`$ the lower bound before taking the derivative in (A5), dropping the gap, is $`\Omega(M_t)\ge\Omega(M)-O(t^2)`$ by the uniform second derivative bound of the weight. Hence all nonnegative terms on the right in (A6) are $`O(t^2)`$.

For a normal $`n`$ with $`n\cdot e\ne0`$, write $`X(n)`$ for the smooth support point of $`M`$, $`y=\pi X(n)`$ in the original coordinates. This base point is interior since an edge point would have a horizontal supporting normal as well. Let $`Y(n)`$ be the endpoint of $`N`$ over $`T(y)`$ on the same side, upper if $`n\cdot e>0`$. Then the support derivative of $`M_t`$ at zero is
$$
              \gamma l(y)\,n\cdot(Y(n)-X(n)).
$$
Indeed maximizing base points must converge to $`y`$ by uniqueness of the initial support point, compactness and the $`O(t)`$ displacement. On a compact neighborhood in the base both endpoint functions are continuous and the displayed velocity follows by bounding the maximum above and below using maximizers at $`t`$ and zero. Translations of the common origin do not affect the result.

At any normal of positive pressure with $`n\cdot e\ne0`$, this derivative is nonpositive by containment and contact. If strictly negative it forces a strictly positive lower limit of $`v_t(z_0(n))/t`$, since $`q_t(z_0)\ge (n\cdot z_0)/h_{M_t}(n)`$ in radial coordinates. By Fatou and $`\int v_t\,d\lambda=O(t^2)`$ the derivative is zero for almost every such normal. On the open positive-pressure set $`h_K=h`$, so $`K`$ has singleton supporting face $`X(n)`$ there by differentiability of the support. Thus $`Y(n)=X(n)`$ throughout this set off the equator by continuity. The pressure is positive on a nonempty open set on each side, since $`\int h\,d\mu=db\Omega(M)>0`$ and $`\int n\,d\mu=0`$ by homogeneity and translations. Interior projection of either patch is open. The projective map fixes an open set and hence is the identity by its defining polynomial equations.

The same support calculation excludes $`C=0`$ for a smooth stationary candidate. In this case (A5) and (A6) imply
$`\limsup_{t\downarrow0}\int v_t/t\,d\lambda\le(1-b)\Omega(M)`$
for every fixed $`\gamma>0`$. The lower bound from the support velocity on positive-pressure contacts is a nonnegative function times $`\gamma`$, independent of $`\gamma`$ after removing this factor. By Fatou and then letting $`\gamma`$ grow, that function vanishes almost everywhere. Hence $`T`$ again fixes an open set. Its matrix is a positive scalar multiple of the identity, which has $`C>0`$, a contradiction.

Return to equality at positive left side. Normalize now $`{\mathsf P}=I`$, so $`\gamma=1`$. Write $`w_\pm`$ for the signed **height** differences of the two graph endpoints of $`N,M`$. We know each vanishes on an open subset of the base. By (A5), $`G_1=0`$ a.e. Since $`U_\sigma>0`$, strict concavity along each nonconstant segment from $`U_\sigma`$ gives equality of the a.e. Hessians. We must exclude a singular second derivative in the differences.

Indeed $`u_t=v_t/t`$ are bounded in $`L^\infty`$, and $`H(u_t)`$ is a sum of a bounded $`L^2`$ density and an $`O(t)`$ measure in variation, by (A6) splitting at $`|E|=1`$. Any weak $`L^2`$ limit thus lies in $`H^2`$. On each interior graph chart the pointwise limit is
$$
               -\frac{p(z_0)}{h(n)}(n\cdot e)\, w_\sigma(y).
$$
To see this intersect the ray with the graph of the endpoint of $`M`$ plus $`t w_\sigma`$. The intersection changes by $`O(t)`$ and transversality holds since $`n\cdot z_0>0`$. Project the displacement onto $`n`$, using smoothness of the initial graph and continuity of $`w_\sigma`$. This gives the formula after differentiating the reciprocal radial distance. All coordinate changes and nonzero factors are smooth locally in the interior. Bounded convergence now implies that $`w_\sigma\in H^2_{\rm loc}`$, so each difference is affine and vanishes identically since it vanishes on an open set. Closure gives $`N=M`$.

## 4. Linear Hessian regularity used for the rough equality case

For clarity we reconstruct the part of Hessian needed here, since an equality of a.e. Hessians by itself need not imply equality up to an affine function. A global maximizer has locally $`W^{2,1}`$ physical graphs on the interior of each projection. The argument uses [RL1, §2](RL1-RollingRadius.md), including positive curvature a.e. and its two shear bounds (R5).

Take the two radial charts $`Y=(y,\pm1)`$ of the gauge about an interior origin as in RL1. Use $`\varphi=P_M(Y),\ A=(D^2\varphi)_{\rm ac},\ f=F(A),\ U=\sqrt f,\ w=\varphi^{-m}`$. In this section overbars with subscript $`h`$ denote uniform translation averages in a chosen base coordinate $`i`$ over $`[-h,h]`$, on both hemispheres as induced by one ambient shear family. Write $`M_h=(D^2\bar\varphi_h)_{\rm ac}`$, $`J_h=F(M_h)-\bar f_h,\ q_h=J_h/F(M_h)`$ and $`D_h=\bar\varphi_h-\varphi`$. By (R5) for uniform and two-atom shifts, for small $`h`$,
$$
 \int w J_h\le C h^2,\qquad
 \int w (U_s-U)^2\le C h^2\quad(|s|\le h).                                  \tag{A7}
$$
Here $`U_s`$ is translated by $`s`$ in direction $`i`$. Weights at these shifts are uniformly comparable and their ratios are $`1+O(h)`$, since $`\varphi\asymp1+|y|`$ with bounded slopes. Estimates of nonnegative quantities apply separately to each full chart.

Write $`\sigma`$ for the line second derivative, and $`x`$ for the line center. At a.e. center, $`a=(M_h)_{ii}=\sigma([x-h,x+h])/(2h)>0`$. We use
$$
 \|\sigma-a\,du\|_{{\rm TV},[x-h,x+h]}\le C h a\sqrt{q_h},\qquad
         \sigma^\perp([x-h,x+h])\le C h a q_h .                               \tag{A8}
$$
Indeed normalize $`T=M_h^{-1/2}A_s M_h^{-1/2}`$ with uniform shifts, so $`\mathbb E T\le I`$, $`\mathbb E F(T)=1-q_h`$. The tangent inequality at the identity with remainder gives
$$
 q_h\ge\beta\operatorname{tr}(I-\mathbb E T)
         +c\,\mathbb E\min(\|T-I\|^2,\|T-I\|).
$$
The entry in direction $`M_h^{1/2}e_i/\sqrt a`$ is $`(A_s)_{ii}/a`$. Its missing mean is the singular fraction by line disintegration. Its mean absolute deviation from one is $`O(\sqrt{q_h})`$ by the displayed bound. This proves (A8). The hinge representation on lines gives
$$
 D_h(x)=\int\frac{(h-|x-u|)_+^2}{4h}\,d\sigma(u).
$$
Thus for $`|s|\le h`$, both $`D_h(x+s)`$ and $`D_h(x)`$ differ from $`(M_{2h})_{ii}h^2/6`$ by at most $`C(M_{2h})_{ii} h^2\sqrt{q_{2h}}`$.

Choose a fixed $`\eta>0`$ with $`\eta|\cdot|\le P_M/2`$, and set $`\psi=|Y|,\ B_0=D^2\psi`$ in each chart. For $`0<t<1/8`$ let
$$
      W(y)=\Pr_{u\ {\rm uniform\ on}\ [1,2]}
                   [ut<D_h(y)/(\bar\varphi_h(y)-\eta\psi(y))].
$$
The probability as a function of its positive ratio argument has bounded Lipschitz constant on a log scale uniformly in $`t`$. Hence for $`|s|\le h`$,
$$
                         |W_s-W|\le C(\sqrt{q_{2h}}+h).
$$
For small $`q_{2h}`$ use the preceding relative numerator bound and the $`1+O(h)`$ denominator ratio. For larger $`q_{2h}`$ use the trivial bound one.

Use the inward gauge
$`\max(P_M,(1-ut)\bar P_{M,h}+ut\eta|\cdot|)`$, with the averaged gauge in ambient coordinates. It dominates $`P_M`$, and on the active set $`ut\le C D_h/\varphi\le Ch`$. Its weighted determinant integrand there is bounded below by
$$
                   w(1-C D_h/\varphi)F(M_h+t\eta B_0).
$$
This follows by factoring $`1-ut`$ from the Hessian and using the upper bound $`\bar\varphi_h`$ on the gauge. Ties are null on averaging in $`u`$. Maximality, averaging and absorption of an $`O(h)`$ multiple of the nonnegative gap imply
$$
                \int w W [F(M_h+t\eta B_0)-\bar f_h]\le C h^2 .              \tag{A9}
$$
To check the error terms, sum over both full charts in the maximality inequality. On each, $`\int w(D_h/\varphi)\bar f_h=O(h^2)`$: replace $`\bar f_h`$ by $`f`$ at this cost using (A7), then use
$$
           \int g D_h=\tfrac12\mathbb E_s\int(g-g_s)(\varphi_s-\varphi),
               \qquad g=wf/\varphi .
$$
Indeed $`\int|g-g_s|\le C h`$ by (A7) and the weights, and $`|\varphi_s-\varphi|\le Ch`$. The other error $`|\int w W(\bar f_h-f)|`$ is bounded by
$$
        C\mathbb E_s\int w(\sqrt{q_{2h}}+h)|U_s-U|(U_s+U)
$$
by the same symmetric change of variables. This is $`O(h^2)`$ by Cauchy–Schwarz and (A7), since $`\bar f_h\le2 F(M_{2h})`$ gives $`\int w q_{2h}\bar f_h=O(h^2)`$, and $`\int w q_{2h} f`$ has the same bound by the difference estimate. This proves (A9) uniformly in $`t`$.

On a compact box put $`N=(M_{h/2})_{ii}\le C/h`$. At levels $`a_0\le N<2a_0`$ choose $`t=c_0 h^2 a_0`$ with small fixed $`c_0>0`$. The hinge formula gives $`D_h\ge c h^2N`$, so $`W=1`$ there. Also $`w\ge c>0,\ B_0\ge cI`$ on the box, and
$$
 F(M_h+t\eta B_0)-\bar f_h
     \ge q_h F(M_h+t\eta B_0)
     \ge c q_h t^{(m-1)\beta}(M_h)_{ii}^{\beta}
     \ge c' q_h h^{2(m-1)\beta}N^b .
$$
Use one eigenvalue at least $`(M_h)_{ii}\ge N/2`$ and every other one at least $`ct`$ in the perturbed matrix. By (A9), the integral of $`N q_h`$ on that level is at most $`C h^{6\beta}a_0^{2\beta}`$. Sum dyadically up to $`C/h`$ to obtain $`\int N q_h\le C h^{4\beta}`$. The singular line mass on the middle interval divided by $`h`$ is bounded by $`C N q_h`$. For $`q_h`$ bounded below this is immediate. Otherwise (A8) gives $`N\asymp(M_h)_{ii}`$ and bounds the singular mass even on the full interval. Integrating on the box and reversing the line integrals now forces the singular mass on every smaller box to be zero.

This holds for each diagonal direction, hence the positive semidefinite singular Hessian measure vanishes. The chart gauge is locally $`W^{2,1}`$. The graph gradient on any compact interior graph patch consists of ratios of normal components, with denominator bounded away from zero in unit normals. In gauge coordinates the normal is proportional to $`(\nabla\varphi,\ \pm(\varphi-y\cdot\nabla\varphi))`$, locally $`W^{1,1}`$, bounded and bounded away from zero in length. The change between graph and gauge coordinates is locally bi-Lipschitz by the two Lipschitz surface parametrizations with Lipschitz inverses. Smooth approximation of the normal components followed by change of variables gives $`W^{1,1}`$ after this change, and the ratio rule gives locally $`W^{1,1}`$ graph gradients. This proves the claimed regularity.

## 5. Equality and the centroid test

Suppose $`M,N`$ are global maximizers and $`T(y)=Ay+u`$ with eigenvalues $`a_i>0`$ real. By (A2) and arithmetic-geometric means,
$$
       1\le \prod_{i=1}^{m} a_i\left(m+1-\sum_{i=1}^{m}a_i\right)\le1 .
$$
The last factor is positive, and equality forces every $`a_i=1`$. This need not make $`A`$ the identity. However $`A_t=(1-t)I+tA`$ has determinant one for every $`t`$, and $`\gamma=1`$ in (A5) gives $`G_1=0`$ a.e. Both sets of graph Hessians are positive definite a.e. by RL1 §2. Hence their corresponding Hessians on $`D`$ agree a.e. by strict concavity. They agree distributionally by §4 and the affine change of base. Thus each height difference is affine on $`\operatorname{int}D`$.

These two affine differences agree on $`\partial D`$. Indeed almost every edge fiber is a singleton for each body by positive curvature surface-a.e. and the cylinder observation in §2. The corresponding base points have full $`\mathcal H^{m-1}`$ measure and are dense on $`\partial D`$, also after pulling back by the affine map. At any such point the two thicknesses tend to zero from the interior by compactness, giving the assertion there and then everywhere by continuity. The boundary affinely spans, so the two differences are one affine function $`s(y)`$. By closure $`N=R M`$, where $`R(y,z)=(Ay+u,z+s(y))`$. Each $`R_t=(1-t)\operatorname{id}+tR`$ on $`[0,1]`$ has linear determinant one and $`R_tM\subseteq K`$. This gives a two-sided affine pencil at $`R_{1/2}M`$, itself a maximizer, with field $`(R-\operatorname{id})\circ R_{1/2}^{-1}/2`$. By [RL1, (R11)](RL1-RollingRadius.md) this field vanishes. Hence $`R=\operatorname{id}`$, as required.

Finally suppose $`{\mathsf P}`$ has real positive eigenvalues. On $`T(D)`$, $`l(T^{-1}y')=1/l_-(y')`$. Jensen applied to (A1) at a tie gives
$$
   (m+2)l(c_M)\ge\operatorname{tr}{\mathsf P}
              +(\det{\mathsf P})^{-1} l_-(c_N)^{-(m+2)}
              \ge (m+2)/l_-(c_N).
$$
The second inequality applies arithmetic-geometric means to the $`m+1`$ eigenvalues and the last positive summand. In equality, $`l_-`$ is constant on the projected affine measure of $`N`$, which has full support $`T(D)`$ by positive a.e. curvature or the graph formula. Thus $`l`$ is constant and the map is affine with real positive linear eigenvalues. The preceding argument then gives $`N=M`$, proving (A3). Since $`l_-(T(y))=1/l(y)`$, mapping the centroids to one another is excluded at a distinct tie.

## 6. Inputs and limits

The inputs are Revolution (V7) for axial rescaling, Projection for the common-projection test and edge argument, Hessian (N1)–(N7) and Rigidity (H1)–(H4) for regularity, and the other indicated notes. Section 4 reconstructs the needed linear Hessian argument from the RL1 bounds. The smooth branch uses the smooth first-variation convention and supporting-plane remainder of SC1 (S7),(S11), reproduced for the needed scope. For the directional curvature and gauge formulas see also [Sheng, Trudinger and Wang, equations (1.1)–(1.4)](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf) and [Schneider, equation (3)](https://home.mathematik.uni-freiburg.de/rschnei/Aff.surf.ell.type.pdf).

The translation case of (A2) is consistent with the earlier common-projection result. A direct determinant comparison cannot eliminate a nonidentity Jordan block with all eigenvalues one. The affine-pencil step is essential for that equality test in the proof given here. Unlike an arbitrary nonlinear horizontal reparametrization, the projective one has a positive affine denominator canceling the extra Hessian terms. No projective matching premise for arbitrary rival projections or all-wall uniqueness claim is made.

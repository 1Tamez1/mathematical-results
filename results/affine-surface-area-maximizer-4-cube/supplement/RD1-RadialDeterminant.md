# Note RD1. Radial variational inequality, curvature measure and regularity away from singular contact pressure

## 1. Statements

Put $`m=d-1\ge2,\ \beta=1/(m+2),\ \alpha=1-\beta,\ b=m\beta`$, and $`F(A)=(\det A)^\beta`$ on positive semidefinite $`m\times m`$ matrices. Let $`L`$ maximize $`\Omega(L)=\int_{\partial L}\kappa^\beta\,dS`$ among compact convex subsets of a convex body $`K\subset\mathbb R^{m+1}`$, with value zero on thin sets. Then $`L`$ has interior. Use unnormalized spherical and ordinary surface area. Write
$$
 F_L(n)=\{x\in L:n\cdot x=h_L(n)\},\qquad
 {\cal N}(E)=\{n\in{\mathbb S}^m:F_L(n)\cap E\ne\varnothing\}.
$$
The nonnegative support pressure $`\lambda`$ is the measure in [RL1, (R2)](RL1-RollingRadius.md) for arbitrary $`L`$ as above. It is carried by $`h_L=h_K`$. Define the closed sets
$$
 \Sigma=\{n:\lambda\text{ has no }L^m(d\omega)\text{ density on any neighborhood of }n\},
 \qquad C=\bigcup_{n\in\Sigma}F_L(n).
$$
Put $`S(x)=\bigcup_{n\in{\cal N}(\{x\})}F_L(n)`$. This compact set consists of $`x`$ and every $`y\in\partial L`$ joined to $`x`$ by a boundary segment.

* **D1.** With any interior origin, the gauge satisfies a concave variational inequality with a frozen weight and a signed measure term, (1)–(2) below. A single measure on normal-point pairs suffices for all tests at this origin.
* **D2.** There is an upper bound on the **full** curvature measure,
$$
                 \omega({\cal N}(E))\le C_0\,{\cal H}^m(E)
                   \qquad(E\subset\partial L\text{ Borel}).                 \tag{D2}
$$
Here $`C_0`$ can be taken uniform under fixed concentric inner and outer ball bounds on $`L`$. In particular $`\kappa\le C_0`$ a.e. and the ordinary area measure of $`L`$ dominates $`C_0^{-1}d\omega`$. Its density $`D`$ in (R2) is bounded below a.e., so the retained degenerate term of (R3) vanishes.
* **D3.** At every $`x`$ such that $`S(x)\cap C=\varnothing`$, the normal is unique and the exposed face for it is $`\{x\}`$. Near that point the boundary is strictly convex, of class $`C^{1,\eta}`$ for some $`\eta>0`$, with a positive lower bound on the a.e. Gauss curvature. In particular every nontrivial maximal exposed face meets $`C`$. Here maximal refers to inclusion among proper exposed faces.
* **D4.** For $`\lambda\in L^m(d\omega)`$ the conclusions of D3 hold globally. If instead one knows $`\partial L`$ is $`C^1`$, every normal outside $`\Sigma`$ has a singleton face and D3 holds there. In the latter statement no condition on $`\lambda`$ near $`\Sigma`$ is needed.

The results concern every global optimizer in the dimensions indicated. They give no unconditional strict convexity or $`C^1`$ assertion at points with $`S(x)\cap C\ne\varnothing`$, and no unconditional uniqueness theorem.

## 2. Passing from support pressure to a radial inequality

Use an interior origin. Write $`P`$ for the gauge of $`L`$, $`p=P|_{\mathbb S^m}`$, and $`f_p=F((\nabla^2_Sp+pI)_{\rm ac})`$. By [NR1, §2](NR1-Nonround.md) the radial formula is $`\Omega(L)=\int p^{-m} f_p\,d\omega`$. In a rotated chart $`Y=(y,1)`$, $`u(y)=P(Y)`$, $`X(y)=Y/u(y)`$, it reads $`u^{-m} F(D^2u)\,dy`$ on the chart. Throughout, applying $`F`$ to a nonsmooth Hessian means using its a.e. density. The **full** Monge–Ampère measure of a convex function $`u`$ is denoted by $`\mu_u(E)=|\partial u(E)|`$.

We recall a local upper semicontinuity fact. For convex functions converging locally uniformly, the limsup of $`\int a F(D^2u_j)`$ is at most $`\int a F(D^2u)`$ for any nonnegative continuous compactly supported weight $`a`$. Indeed their distributional Hessians have locally bounded trace masses by testing with a cutoff, and $`F\le C(\operatorname{tr})^b,\ b<1`$. Mollify on an interior buffer. Jensen's inequality for the concave matrix function $`F`$ and monotonicity on adding a positive matrix bound the convolution of the densities $`F(D^2u_j)`$ by $`F`$ of the mollified Hessian, including its singular part. The cost of moving convolution onto $`a`$ tends uniformly to zero. For fixed mollification pass to the limit, then use a.e. differentiation of Hessian measures and uniform integrability from the trace bound to remove the mollification. This also applies in the radial formula on the sphere using a partition of unity. Hausdorff convergence at a full body about the origin is uniform gauge convergence there. If in addition the areas converge, the radial affine measures converge weakly by applying the upper bound also to constants minus the tests.

For the gauge $`Q`$ of any body $`V`$ about the same origin put $`q=Q|_{\mathbb S^m}`$, and
$$
 {\cal I}(Q)=\int_{\mathbb S^m}
 [p^{-m}(f_q-f_p)-m p^{-m-1}f_p(q-p)]\,d\omega .
$$
There exists a finite positive measure $`\gamma`$ on $`n\in{\mathbb S}^m,\ x\in F_L(n)`$ with first marginal $`\lambda`$ such that for every $`Q`$,
$$
             {\cal I}(Q)\ \le\ -\int h_L(n)(Q(x)-1)\,d\gamma(n,x).          \tag{1}
$$
To see this first fix smooth $`\Phi\ge h_V-h_L`$. For $`t>0`$ small let $`s=t/(1-t)`$, and let $`L_s`$ be the Wulff body defined by the bounds $`h_L-s\Phi`$. By (R2) its area is $`\Omega(L)-s\int\Phi\,d\lambda+o(s)`$. Its gauge $`P_s`$ tends to $`P`$ uniformly on the sphere. The body with gauge $`(1-t)P_s+tQ`$ is contained in $`(1-t)L_s+tV`$ by the harmonic-arithmetic mean inequality on each ray. The latter is contained in $`L`$ by the support bounds. Apply maximality and bound the determinant factor from below by $`(1-t)f_{p_s}+tf_q`$. The weight at this mixture equals $`p_s^{-m}-tm p_s^{-m-1}(q-p_s)+O(t^2)`$ uniformly. Using weak convergence just proved gives $`{\cal I}(Q)\le\int\Phi\,d\lambda`$. Approximate the support difference from above.

Apply this estimate to $`Q_r=(1-r)P+rQ`$, with $`{\cal I}(Q_r)\ge r{\cal I}(Q)`$ by concavity. Its body's support is $`\max_{x\in\partial L} n\cdot x/[1+r(Q(x)-1)]`$. The derivative at $`0+`$ is $`\max_{x\in F_L(n)}-h_L(n)(Q(x)-1)`$ by compactness, with uniformly bounded difference quotients. The integral of this maximum is the supremum of the right side of (1) over the compact convex family of measures with the required marginal and support. Indeed partition the sphere into Borel sets of mesh tending to zero, put each cell's mass at an incident pair maximizing the integrand over the closed cell, and take a weak limit. Finally (1) can be imposed simultaneously. Otherwise finitely many inequalities are incompatible by compactness, and strict separation in their finite-dimensional vector of right sides gives nonnegative weights of sum one for which their weighted right side is always too small. The weighted average gauge contradicts this by concavity of $`{\cal I}`$. We require no uniqueness of $`\gamma`$ or joint selection with any other moment constraints.

In any bounded chart ball $`B_0\subset\mathbb R^m`$ let
$$
 a=u^{-m},\quad
 d\mu=m u^{-m-1} F(D^2u)\,dy-d\sigma,\qquad
 \sigma=(X^{-1})_\# \big[(h_L(n)/u(X^{-1}x))\,d\gamma(n,x)\big]
$$
where the pushforward uses chart points $`x=X(y)`$. For every convex $`v`$ on the chart equal to $`u`$ outside $`B_0`$,
$$
       \int_{B_0} a[F(D^2v)-F(D^2u)]\,dy
                           \ \le\ \int_{B_0}(v-u)\,d\mu .                    \tag{2}
$$
Use the chart formula for (1), with the test $`u+r(v-u)`$ for small positive $`r`$, and divide by $`r`$ using determinant concavity. The homogeneous extension is convex on the open chart cone by perspective and agrees with $`P`$ off the angular patch. This gives convexity on lines missing zero by local convexity, and through zero by positivity. No sign is needed on $`v`$ itself. The weight $`a`$ is positive Lipschitz on compact sets and $`\mu^+\in L^{m+2}`$ there since $`\int F(D^2u)^{m+2}\le\mu_u(B_0)`$, bounded by the volume of a ball of slopes. The negative part can be singular.

## 3. Smooth approximation with a variable coefficient and measure data

We give details to ensure the positive part of the approximating right side is controlled independently of the possibly singular negative part. Write $`B`$ for a larger Euclidean ball of radius $`R`$ containing $`\overline B_0`$ in its interior. All choices in this section can be made with $`B`$ as large as needed. Extend $`u`$ from a neighborhood of $`\overline B_0`$ to a convex Lipschitz $`g`$ on a neighborhood of $`\overline B`$, equal to a radial quadratic $`Q_0`$ about the center near $`\partial B`$, by taking the maximum with a sufficiently steep such quadratic, well below $`u`$ near $`\overline B_0`$. Put $`c=Q_0|_{\partial B}`$. Use smooth convex mollifications $`g_j`$ equal to $`Q_0`$ near the boundary (subtract the constant introduced there by a centered mollifier). Extend $`a`$ positively and Lipschitz, and take smooth approximations $`a_j`$ converging uniformly with common positive bounds and Lipschitz bound. Take $`f_j`$ to be smooth nonnegative-kernel mollifications of the signed measure $`\mu|_{B_0}`$ extended by zero, with radii tending to zero. They have uniformly bounded $`L^1`$ norms and compact support in a fixed interior ball, and $`f_j^+`$ has bounded $`L^m`$ norm. If $`\mu^-`$ has $`L^m`$ density on $`B_0`$, the same holds uniformly for $`f_j^-`$. Choose smooth $`\chi\ge0`$, zero on $`\overline B_0`$, positive outside it.

There are smooth uniformly convex $`v_j`$ on $`\overline B`$, locally uniformly converging to $`u`$ on $`B_0`$, satisfying, with $`H=D^2v_j,\ D_v=\det H,\ U=\operatorname{cof}H`$,
$$
 U^{ij}w_{ij}=G,\qquad w=a_jD_v^{-\alpha},\qquad
 G=\beta^{-1}[f_j+2(1+j\chi)(v_j-g_j)],\quad
 v_j=c,\quad w=1\ \text{on }\partial B .                                  \tag{3}
$$
In particular $`G^+`$ is uniformly bounded in $`L^m(B_0)`$, and so is $`G^-`$ under the extra negative-part condition. Interior slopes are bounded uniformly on fixed compacta by convexity.

### 3.1. Existence for each fixed j

Include a homotopy parameter $`t\in[0,1]`$ multiplying $`G`$ in the equation. For a smooth uniformly convex solution $`v`$ with $`w=a_jD_v^{-\alpha}`$, the concave functional
$$
 {\cal J}_{j,t}(v)=
  \int_B \{a_j F(D^2v)-t[f_jv+(1+j\chi)(v-g_j)^2]\}\,dy
     -\frac{\beta}{m}\int_{\partial B}R^{1-m} v_\nu^m\,dS                    \tag{4}
$$
has zero first variation among functions with fixed boundary value $`c`$, and hence is maximized against smooth convex competitors with these values. Here $`\nu`$ is outward and $`v_\nu\ge0`$. Indeed the determinant derivative is $`\beta w U^{ij}`$, the cofactor is divergence free and $`U^{\nu\nu}=(v_\nu/R)^{m-1}`$ at the boundary, exactly canceling the boundary derivative. Also
$$
        m\int_B D_v=\int_{\partial B}R^{1-m}v_\nu^m\,dS=:I
$$
by divergence. Supporting planes at boundary points give $`0\le c-v(y)\le 2R v_\nu(z)`$ for any $`z\in\partial B,\ y\in B`$. The affine term in (4) is at most $`C I^\beta`$ by Hölder. Comparing to $`g_j`$, which has uniformly bounded boundary terms, yields
$$
          I+t\int_B(1+j\chi)(v-g_j)^2\le C,\qquad \|v\|_\infty\le C          \tag{5}
$$
independently of $`j,t`$, since the linear term in $`f_j`$ costs at most $`C(1+I^{1/m})`$.

For the remaining existence estimates constants may depend on $`j`$, uniformly in $`t`$. Now $`tG`$ is bounded. Use $`L_H=\operatorname{tr}(H^{-1}D^2)`$. At an interior maximum of $`\log w+A|y|^2`$, centering the ball at zero and choosing $`A>0`$ small, we have
$$
  0\ge L_H(\log w+A|y|^2)\ge -C D_v^{-\beta}+A\operatorname{tr}H^{-1}.
$$
Here $`D_v w=a_j D_v^\beta`$, and the square of $`2Ay`$ in the inverse metric is absorbed. Since $`1/m>\beta`$, this bounds $`w`$ above, including the boundary alternative. Thus $`D_v\ge c_j>0`$. The barrier $`1-C(R^2-|y|^2)`$ lies below $`w`$ for large $`C`$, by $`\operatorname{tr}U\ge m D_v^{1-1/m}`$ and the maximum principle. This bounds $`D_v`$ above in a fixed boundary collar. A sufficiently deep paraboloid $`c+M(|y|^2-R^2)`$ is below $`v`$ on the inner collar sphere by (5) and throughout the collar by determinant comparison. This bounds outward derivatives, hence all slopes by convexity.

At an interior maximum of $`-\log w+A|Dv|^2`$, writing $`r=2A Dv`$, we have $`D\log w=Hr`$ and
$$
  0\ge -tG/(a_jD_v^\beta)+2A\operatorname{tr}H
              +r\cdot D\log a_j/\alpha-(\beta/\alpha)r^tHr .
$$
This follows using $`D\log D_v=(D\log a_j-D\log w)/\alpha`$. For small fixed $`A>0`$ the last term is absorbed, giving the other determinant bound, again including the boundary alternative.

For clarity, use Leray–Schauder degree on strictly positive $`w`$ in $`C^\theta(\overline B)`$. Given $`w`$, solve $`\det D^2v=(a_j/w)^{1/\alpha},\ v=c`$ on the boundary, and return the solution of $`U^{ij}\tilde w_{ij}=tG`$ with $`\tilde w=1`$ on the boundary, computing $`G`$ from this $`v`$. The Dirichlet theorem for positive Hölder Monge–Ampère data on the smooth ball gives $`C^{2,\theta}`$ and uniform convexity on bounded sets with $`w`$ bounded away from zero. Linear Schauder theory gives a compact continuous map there (continuity also follows by compactness in lower exponents and uniqueness). Fixed points bootstrap to smoothness by the two equations. The preceding determinant bounds at fixed points and the global Hölder estimate for the linearized Monge–Ampère equation give a uniform $`C^\rho`$ bound on fixed $`w`$ for some $`\rho>0`$ depending on $`j`$, independently of the input exponent. The background $`v`$ is Lipschitz with constant boundary trace on the smooth ball, determinant bounded both ways, the source bounded and the $`w`$ boundary data constant. Take $`0<\theta<\rho`$. On a sufficiently large open $`C^\theta`$ ball intersected with $`\inf w>\epsilon_j>0`$ sufficiently small there are no boundary fixed points. At $`t=0`$ the map is constant one, of degree one for identity minus the map. This proves existence at $`t=1`$. The precise PDE results used are listed in §7. We do not assume a ready-made solvability theorem for (3).

### 3.2. Identification of the limit

By (5), along any locally uniformly convergent subsequence in $`B`$ the limit $`v_*`$ agrees with $`g`$ outside $`\overline B_0`$, hence on $`\partial B_0`$ too. It is a convex replacement of $`u`$ on $`B_0`$, since $`g=u`$ on a neighborhood there and one may glue by local convexity. The limsup of the affine term is bounded by the limit affine term by §2 and the uniform boundary-layer bound $`C|\text{layer}|^{1-\beta}`$ from (5). For $`g_j`$ the reverse liminf inequality follows from a.e. Hessian convergence and Fatou. The liminf boundary penalty for $`v_j`$ dominates that for $`g`$ by Fatou and inward normal secants limiting to the known quadratic in a collar. The $`f_j`$ integrals converge by local uniform convergence, bounded total variation and weak convergence on a common compact set. Comparing (4) to $`g_j`$, dropping the exterior square cost and canceling the unchanged exterior terms, gives
$$
  \int_{B_0} |v_*-u|^2
       \le\int_{B_0}a[F(D^2 v_*)-F(D^2 u)]-\int_{B_0}(v_*-u)\,d\mu\le0
$$
by (2). Thus the limit is $`u`$, proving all assertions about (3). The interior square penalty avoids any prior uniqueness or nonsingularity assumption on the limiting variational problem.

## 4. Interior determinant bounds

Here all smooth functions solve $`U^{ij}w_{ij}=G,\ w=a D_v^{-\alpha}`$ as in (3), dropping the index on $`a`$. The smooth positive $`a`$ has bounded logarithm and log gradient. Work on a bounded interior region with bounded $`|v|,|Dv|`$. One may subtract any fixed affine function from $`v`$ while retaining the same $`H,w,G`$. We use $`B_H=H^{-1}`$ and $`L_H`$ as above. The two tests below adapt the cutoffs of Trudinger–Wang, *The affine Plateau problem*, Lemmas 4.1–4.2. We give the estimates with the weight and one-sided $`L^m`$ sources explicitly.

### 4.1. Upper estimate

Suppose $`v<0`$ on a section with closure inside the region and $`v=0`$ on its boundary. Assume $`\|G^+\|_{L^m}\le C`$ there. Then on this section
$$
                        (-v)^\ell D_v^\alpha\le C'                           \tag{6}
$$
for fixed $`\ell>m+1`$. No lower bound on $`G`$ enters. Let
$$
 Z=-\log w+\ell\log(-v)+A|Dv|^2,\qquad Z_h=Z-h\cdot Dv .
$$
Choose $`A>0`$ small using the slope bound, and then $`|h|\le\delta`$ sufficiently small but with $`\delta>0`$ fixed. At an interior maximum of $`Z_h`$, with $`r=2A Dv-h`$, one has $`D\log w=\ell Dv/v+Hr`$, so
$$
 \begin{split}
 L_H Z_h={}&-G/(aD_v^\beta)+\ell m/v+\ell(\ell-1)Dv^t B_H Dv/v^2\\
   &+\ell(2-1/\alpha)Dv\cdot r/v +2A\operatorname{tr}H
     +r\cdot D\log a/\alpha-(\beta/\alpha)r^tHr\\
 \ge{}& A\operatorname{tr}H-C(1+1/|v|)-G^+/(aD_v^\beta).
 \end{split}                                                               \tag{7}
$$
In computing this identity use $`L_H(v_i)=(\log D_v)_i`$. For each smooth approximant the maximum is attained in the interior, since the logarithmic cutoff tends to $`-\infty`$.

If $`M=\sup Z`$ is large, all these maximizing points have $`Z\ge M-C`$, hence
$$
 D_v^{1/m}\ge c\,\exp(M/(m\alpha)) |v|^{-\ell/(m\alpha)} .
$$
Since $`\ell\ge m\alpha`$, the trace absorbs $`C(1+1/|v|)`$. Pass to coordinates $`\xi=Dv(y)`$, writing $`\widehat Z=Z\circ(Dv)^{-1}`$. At these contacts $`D_\xi\widehat Z=h,\ D^2_\xi\widehat Z\le0`$, and $`L_H Z_h=\operatorname{tr}(H D^2_\xi\widehat Z)`$ since the first-order term cancels. By (7) and the matrix arithmetic-geometric mean,
$$
       |\det D^2_\xi\widehat Z|\le C (G^+)^m D_v^{-m\beta-1}.
$$
The gradient mapping of $`\widehat Z`$ on the contact set covers the ball $`|h|\le\delta`$. This set can be taken compact for each approximant by using the closed parameter ball and the cutoff. The area formula and $`d\xi=D_v\,dy`$ therefore give
$$
           |B_\delta|\le C\int_{\rm contacts}(G^+)^m D_v^{-m\beta}\,dy .
$$
The right side would tend to zero along any sequence $`M\to\infty`$, proving (6). The perturbation is linear in **gradient** coordinates. Perturbing by a linear function of $`y`$ here would introduce an uncontrolled inverse trace.

### 4.2. Lower estimate

Center the chart's independent variable as needed, and put $`\phi=v-y\cdot Dv+\epsilon`$, with a fixed constant $`\epsilon>0`$. Suppose $`\{\phi>0\}`$ is nonempty with compact closure in the region. Assume $`\|G^-\|_{L^m}\le C`$ there. Then on this set
$$
                         \phi^\ell D_v^{-\alpha}\le C'                       \tag{8}
$$
for fixed $`\ell>m+1`$. No upper bound on $`G`$ enters. Use
$$
 Z=\log w+\ell\log\phi + A|y|^2,\qquad Z_h=Z-h\cdot y,\qquad r=2Ay-h .
$$
At a maximum $`D\log w=\ell Hy/\phi-r`$. Since $`D\phi=-Hy`$ and $`L_H\phi=-m-y\cdot D\log D_v`$, we have
$$
 \begin{split}
 L_H Z_h={}&G/(aD_v^\beta)
   +(\ell^2\beta/\alpha-\ell)y^tHy/\phi^2
   +\ell(2-1/\alpha)y\cdot r/\phi\\
   &-\ell m/\phi-\ell y\cdot D\log a/(\alpha\phi)-r^t B_H r+2A\operatorname{tr}B_H\\
 \ge{}& A\operatorname{tr}B_H-C/\phi-G^-/(a D_v^\beta)
 \end{split}
$$
for $`A>0`$ small and $`|h|\le\delta`$ small, since $`\ell>\alpha/\beta`$. Again for high $`M=\sup Z`$, all the maximizing points have $`D_v^{-1/m}\ge c\,\exp(M/(m\alpha))\phi^{-\ell/(m\alpha)}`$. The inverse trace absorbs $`C/\phi`$. At these contacts $`DZ=h,\ D^2Z\le0`$, so
$$
          |B_\delta|\le\int_{\rm contacts}|\det D^2Z|\,dy
              \le C\int_{\rm contacts}(G^-)^m D_v^{1-m\beta}\,dy .
$$
Now $`1-m\beta>0`$. This proves (8).

## 5. Upper bound on the full curvature measure

Translate so $`r\mathbb B\subset L\subset R_0\mathbb B`$ with $`r>0`$, where $`\mathbb B`$ is the Euclidean unit ball. In any radial chart of §2,
$$
       |(y,1)|/R_0\le u(y)\le |(y,1)|/r,\qquad \operatorname{Lip}(u)\le 1/r .
$$
For a given fixed compact chart ball, choose a large constant $`T`$ exceeding $`\sup u+2`$ on this ball, and then $`B_0`$ so large that $`u>T+2`$ in an interior annulus surrounding the ball. Choose both using just the displayed bounds. By §3 the sections $`v_j<T`$ meeting the given ball lie in a fixed compact subset of $`B_0`$ for large $`j`$. There $`v_j,Dv_j`$ are bounded uniformly from the same data by convergence and convexity on a buffer. The positive part of $`G`$ in (3) has a uniform $`L^m`$ bound there from (2) and the slope bound on $`u`$. Apply (6) to $`v_j-T`$ to obtain uniform upper bounds on $`\det D^2v_j`$ on the given ball. Weak continuity of the full Monge–Ampère measure under locally uniform convex convergence gives
$$
                           \mu_u\le C\,dy                                    \tag{9}
$$
there. This step controls possible singular mass as well as a.e. determinants.

Here are details transferring (9). On bounded chart patches, $`y\mapsto X(y)`$ is bi-Lipschitz with bounds as above. At $`y`$, for each $`z\in\partial u(y)`$ the vector
$$
                       (z,u(y)-y\cdot z)
$$
supports $`P`$ at $`(y,1)`$. Indeed the subgradient inequality extends by homogeneity to a local support and hence a global one. Conversely each incident unit normal $`n`$ gives this vector as $`n/h_L(n)`$. Its length is between $`1/R_0`$ and $`1/r`$. The last component as a function of $`z`$ is Lipschitz on the subgradient image of the patch, since its value is the infimum of $`u(y')-z\cdot y'`$ with a minimizer in the bounded patch. Thus $`z\mapsto n`$ is Lipschitz on that image, with Lipschitz inverse given by the horizontal component of $`n/h_L(n)`$. In particular $`\omega({\cal N}(X(E)))\le C |\partial u(E)|`$ for the corresponding base sets. This and a finite rotated chart cover prove (D2). Equivalently one can work first with compact sets and use regularity of the measures. The normal-image measure is ordinary spherical area pushed to the supporting point uniquely defined for a.e. normal by differentiability of the support function. The a.e. curvature is its ordinary surface density, or follows directly from $`\kappa=(u/|\nabla P|)^{m+2}\det D^2u`$ a.e. in a chart by the radial first and second forms. The surface-null set of nonsmooth points has null normal image by (D2). Thus for a spherical set $`A`$, the area of its inverse image at regular points, times $`C_0`$, dominates $`\omega(A)`$. This proves the claimed lower bound on ordinary area measure, including $`D\ge C_0^{-1}`$ a.e. by its standard density formula used in (R2).

## 6. Localization using every face incident to one point

Fix $`x_0\in\partial L`$ with $`S(x_0)\cap C=\varnothing`$. On any compact patch disjoint from $`C`$, the normals incident to it form a compact subset of $`\mathbb S^m\setminus\Sigma`$. There $`\lambda`$ has $`L^m`$ density on a neighborhood by a finite cover. On such a patch the measure $`\sigma`$ in (2) has $`L^m`$ density as well. Indeed for $`\omega`$-a.e. incident normal the supporting point is unique. The pushforward of $`\omega`$ under this assignment is bounded by $`C_0\,dS`$ by (D2). Use Hölder on the sphere and the bounded chart factors to bound the action of $`\sigma`$ on test functions by their $`L^{m/(m-1)}`$ norms on the base.

Choose a radial chart, allowing a new interior origin, with all of $`S(x_0)`$ contained in a bounded part of the chart. To justify this choose a singleton exposed point $`z\ne x_0`$ outside $`S(x_0)`$ with unique normal. Such a point exists because almost every normal exposes a singleton, and the normal image of all nonregular points and of $`x_0`$ is null by (D2). Its own exposing functional is strictly greater there than on the compact set $`S(x_0)`$. Choose the origin in the interior very near $`z`$ and the upper chart direction opposite that functional. This gives strict separation with a margin. The support and chart argument in §§2–5 applies at the new origin. Existence of a bounded patch for the entire union, including faces larger than the smallest face at $`x_0`$, is essential here.

Translate the independent variable in the chart to put $`x_0=X(0)`$, and subtract $`u(0)`$ from $`u`$ and the approximants for the rest of this section. Denote the shifted functions by $`v,v_j`$, so $`v(0)=0`$, and put $`P_0=\partial v(0)`$. The letter $`P_0`$ here denotes a compact convex set of slopes. An equality $`v(y)=p\cdot y,\ p\in\partial v(y)`$ means exactly $`p\in P_0`$ and $`X(y)\in S(x_0)`$ with the corresponding common plane. This follows from the supporting-form description in §5, using unshifted chart coordinates there.

Take $`B_0`$ in §3 large enough to contain the compact base set $`E=X^{-1}S(x_0)`$ in its interior. Choose an open bounded neighborhood $`O`$ of $`E`$ with closure inside $`B_0`$ and $`X(\overline O)\cap C=\varnothing`$. The negative parts of $`G_j`$ are uniformly bounded in $`L^m(O)`$ by the density just proved on a buffer and the mollification construction. On $`\partial O`$, $`v(y)-y\cdot p`$ is strictly negative for every $`p\in\partial v(y)`$, with a uniform gap by compactness of the subgradient graph. Hence for sufficiently small fixed $`\epsilon>0`$,
$$
                 \phi_j=v_j-y\cdot Dv_j+\epsilon<0
$$
on $`\partial O`$ for all large $`j`$, by local uniform convergence and closedness of limiting subgradients. The set $`\{\phi_j>0\}\cap O`$ contains zero and has closure in $`O`$. Estimate (8) applies to it, independently of any behavior of the source outside $`O`$.

Choose a closed ball $`B_1`$ containing $`\overline O`$ in its interior and interior to $`B_0`$. Define $`v_j^*(p)=\max_{y\in B_1}(p\cdot y-v_j(y))`$ and likewise $`v^*`$. These converge uniformly. For $`p\in P_0`$, all maximizers for $`v`$ lie in $`E`$ and $`v^*(p)=0`$. Thus on an open bounded convex neighborhood $`W`$ of $`P_0`$, for all large $`j`$ every maximizing $`y`$ is in $`O`$ and $`v_j^*(p)<\epsilon/2`$, by compactness and continuity. At these points $`p=Dv_j(y)`$ and $`\phi_j(y)>\epsilon/2`$. Consequently the primal determinants are bounded below there. They are also bounded above there on the **same approximants**. Indeed for each $`p_0\in P_0`$, $`v(y)-p_0\cdot y`$ has positive minimum on $`\partial B_1`$, uniformly in $`p_0`$. On shrinking $`W`$, for each $`p\in W`$ a fixed small positive sublevel of $`v_j(y)-p\cdot y`$ lies compactly inside $`B_1`$ and its minimum is separated from that level. Use (6) on this section, with the bounded slopes and $`L^m`$ source from §3. Hence
$$
                c'\le \det D^2 v_j^*\le C' \quad\text{on } W
$$
by the smooth inverse-gradient formula. The same inequalities hold as full measure bounds on $`v^*`$ by weak continuity locally.

Since $`v^*\ge0`$ with exact zero set $`P_0`$, a sufficiently small positive sublevel is compactly contained in $`W`$. Here compactness follows also from growth at infinity, since $`0`$ lies inside $`B_1`$. Caffarelli's strict convexity theorem on this sublevel with constant boundary data and the interior $`C^{1,\eta}`$ estimate show $`P_0`$ is a singleton, say $`\{p_0\}`$, and $`v^*`$ differentiable there. Every primal maximizing $`y`$ at $`p_0`$ is a subgradient of $`v^*`$ there, so $`E=\{0\}`$. These are the asserted uniqueness of normal and supporting point. To obtain the local regularity on the primal side directly, the uniform bound on $`Dv_j`$ shows $`\phi_j>\epsilon/2`$ on a fixed small ball about zero for large $`j`$. Apply (8), pass to the limit and use (9). The small sublevels of $`v-p_0\cdot y`$ are compactly contained in this ball. The same strict convexity and interior $`C^{1,\eta}`$ estimates apply. The radial formulas transfer these results to the physical boundary.

If a maximal nontrivial exposed face were disjoint from $`C`$, the set $`S(x)`$ for any relative interior point $`x`$ of that face would be precisely the face, a contradiction. This proves D3. Under the first hypothesis of D4, $`C`$ is empty. Under the second, for $`x\in F_L(n)`$ we have $`S(x)=F_L(n)`$, and no point of this face belongs to $`C`$ when $`n\notin\Sigma`$, by uniqueness of the normal at each point. This proves D4.

## 7. Inputs, reproduction and limits

* The inputs from these notes are RL1 (R2), and the radial chart formula of NR1 §2. The uniqueness and second-variation hypotheses of NR1 are unnecessary for that coordinate formula.
* The global Dirichlet and linearized estimates are [Trudinger and Wang, Theorem 1.1](https://arxiv.org/pdf/math/0509342v1#page=2) and [Le, Theorem 1.4](https://arxiv.org/pdf/1202.2191v1#page=3), as stated in [Le's lecture notes, Theorems 2.2–2.3](https://arxiv.org/pdf/1702.08366v2#page=19). The degree method parallels §2.1 of those notes. The local cutoff calculations adapt [Trudinger and Wang, Lemmas 4.1–4.2](https://arxiv.org/pdf/math/0405541v1#page=14). The constant-boundary strict convexity and interior $`C^{1,\eta}`$ inputs are [Le, Theorems 8.5(i) and 8.13](https://arxiv.org/pdf/1702.08366v2#page=74), applying the latter after normalizing a compact section. Standard facts used include Alexandrov differentiability and weak continuity of Monge–Ampère measures, linear elliptic Dirichlet and Schauder theory, the area formula and Leray–Schauder degree.
* As checks, at the unit ball the two source terms in (2) are ordinary densities and (9) is local in every chart. For a finite pressure supported on finitely many normals, the negative part of $`G_j`$ can be unbounded in $`L^m`$ near the corresponding faces, so (8) may only be used with the localization in §6. To reproduce the determinant signs, note the two contact integrals have factors $`D_v^{-m\beta}`$ and $`D_v^{1-m\beta}`$, respectively. The full determinant measure enters through weak continuity under locally uniform convergence of convex functions.
* This is an analytic argument.

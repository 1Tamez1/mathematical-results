# Note RL1. A rolling-radius estimate and supporting-plane variations in every dimension

## 1. Statements

Put $`d=m+1\ge3,\ \beta=1/(m+2),\ b=m\beta,\ \alpha=1-\beta,\ k=db`$. Let $`M`$ maximize generalized affine surface area
$`\Omega(L)=\int_{\partial L}\kappa_L^\beta\,dS`$ among nonempty compact convex subsets of a convex body $`K`$, with zero value for thin sets. Write $`d\nu=\kappa_M^\beta\,dS`$ in physical coordinates. The body $`M`$ has interior since the maximum is positive. We impose **no** differentiability, strict convexity or symmetry hypothesis on $`M`$ or $`K`$.

At a regular boundary point $`x`$ of $`M`$ with outer unit normal $`n`$, let $`r(x)`$ be the largest radius of an inside ball tangent there. Equivalently, writing $`h=h_M`$,
$$
 r(x)=\inf_{v\in\mathbb S^m,\ v\ne n}
            \frac{h(v)-v\cdot x}{1-v\cdot n}.
$$
This follows by testing the support of the ball centered at $`x-r n`$. We have
$$
                        \int_{\partial M}r(x)^{-2}\,d\nu(x)<\infty .           \tag{R1}
$$
The bound is uniform given fixed common inner and outer ball bounds on $`M`$. In particular $`\nu\{r\le t\}=o(t^2)`$ for each fixed maximizer. Inverse radius means $`+\infty`$ at zero, and nonregular points are surface null.

Let $`H(g)=\nabla^2_S g+gI`$ on the unit sphere with ordinary area $`d\omega`$. Write $`B=H(h)_{\rm ac}`$ for the a.e. density of the radii measure in **normal** coordinates, and $`D=\det B`$. For any smooth real $`\phi`$ and small signed $`t`$, define
$$
    W_t=\{x:n\cdot x\le h(n)+t\phi(n)\text{ for all }n\in\mathbb S^m\},
       \quad E_t=\{h_{W_t}=h+t\phi\}.
$$
Then $`\operatorname{rank} B\le m-2`$ a.e. on $`D=0`$. There is a nonnegative finite measure $`\lambda`$ on the sphere such that
$$
 \left.\frac{d}{dt}\Omega(W_t)\right|_{t=0}
   =\alpha\int_{\{D>0\}}D^\alpha\operatorname{tr}(B^{-1}H(\phi))\,d\omega
   =\int \phi\,d\lambda,\qquad
 \operatorname{supp}\lambda\subseteq\{h=h_K\},\quad
 \int n\,d\lambda=0,\quad\int h\,d\lambda=k\Omega(M).                         \tag{R2}
$$
A second expansion keeps a possible residual term. Put $`X=B^{-1}H(\phi)`$ on $`D>0`$, $`P_2(n)=[t^2]\det(B+tH(\phi))`$ for the polynomial coefficient, and
$$
 {\cal Q}_M(\phi)=
    \alpha\int_{\{D>0\}}D^\alpha
       \big[\alpha(\operatorname{tr}X)^2-\operatorname{tr}(X^2)\big]\,d\omega .
$$
Then
$$
 \Omega(W_t)=\Omega(M)+t\int\phi\,d\lambda+\tfrac12 t^2{\cal Q}_M(\phi)
        +|t|^{2\alpha}\int_{E_t\cap\{D=0\}}(P_2)_+^\alpha\,d\omega+o(t^2).    \tag{R3}
$$
In particular $`{\cal Q}_M(\phi)\le0`$ whenever the first variation is zero and $`W_t\subseteq K`$ for arbitrarily small nonzero $`t`$. On the open complement of $`\operatorname{supp}\lambda`$ one has $`\operatorname{rank}B\le m-3`$ a.e. on $`D=0`$. A negative rank bound means that set is null. The residual in (R3) is not presumed absent on the pressure support.

The pressure has an additional contact property. There is a measure $`\gamma\ge0`$ on pairs $`(n,x)`$ with first marginal $`\lambda`$, supported where $`x\in M,\ n\cdot x=h(n)=h_K(n)`$, such that
$$
        \int x\otimes n\,d\gamma=b\,\Omega(M) I,\qquad
        \int h(n)x\,d\gamma=m\int x\,d\nu(x).                               \tag{R4}
$$
In these formulas the same $`\lambda`$ serves all moment constraints. For a polytope wall it is supported on the finite set of facet normals, regardless of possible nonsmooth contacts.

## 2. Chart estimates by symmetric shears

Fix $`r_0\mathbb B\subseteq M\subseteq R_0\mathbb B`$ about an interior origin. Use the homogeneous gauge $`P`$ of $`M`$. In either of the charts $`Y=(y,\pm1)`$, put
$$
 \varphi(y)=P(Y),\quad A=(D^2\varphi)_{\rm ac},\quad
 F(A)=(\det A)^\beta,\quad f=F(A),\quad U=\sqrt f,\quad w=\varphi^{-m}.
$$
The radial parametrization $`x=Y/\varphi(y)`$ has area factor $`|\nabla P(Y)|\varphi^{-m-1}`$ and second form $`A/(\varphi|\nabla P(Y)|)`$ in the positive convention, giving $`d\nu=w f\,dy`$. These formulas hold at Alexandrov points. Equators are negligible by the radial Lipschitz parametrization. The gauge is Lipschitz and comparable to the Euclidean norm. We use $`\Omega(M)\le C`$ from fixed radii, for instance by Hölder in the normal formula and monotonicity of ordinary area.

Adding a small multiple of the Euclidean norm to $`P`$ gives an inward competitor. Its chart weight loses at most a relative $`O(t)`$ for coefficient $`t>0`$, and the determinant factor increases. On the singular a.e. matrices the gain is at least $`t^b F(D^2|Y|)`$ with a positive coefficient. Since $`b<1`$, maximality implies $`A>0`$ a.e.

For any coordinate $`i`$ and any centered distribution of $`s`$ on $`[-h_1,h_1]`$, average the gauges $`P(y+s z e_i,z)`$ in ambient variables $`(y,z)`$. This gauge dominates $`P`$ by convexity, so its body is feasible. A subscript $`s`$ denotes the corresponding chart translation by $`\pm s e_i`$, and a bar denotes averaging. The a.e. Hessian $`A_*`$ of $`\bar\varphi`$ dominates $`\bar A`$ since any density from the singular part is positive semidefinite. Write $`G=F(A_*)-\bar f\ge0`$. The shear estimates of Rigidity give
$$
 G\ge (1-b)\operatorname{Var}(U_s),\qquad
                    \sum_\pm\int w G\le C h_1^2 .                           \tag{R5}
$$
Here is a derivation. Determinant-root concavity gives $`F(A_*)\ge(\mathbb E f_s^{1/b})^b`$. Hölder interpolation between the powers $`1/2,1/b`$ and weighted AM–GM give
$`(2-b)\bar f\le(1-b)(\mathbb E U_s)^2+F(A_*)`$. For the second estimate, each individual translated integral has the same value as before translation. The relative change $`(\varphi_s-\bar\varphi)/\bar\varphi`$ is $`O(h_1)`$ with mean zero. Taylor expansion thus gives
$$
 \mathbb E[\varphi_s^{-m} f_s]\le
   \bar\varphi^{-m}\big[(1+C h_1^2)\bar f
              +C h_1\sqrt{\bar f\,\operatorname{Var}(U_s)}\big].
$$
In the linear term subtract $`(\mathbb E U_s)^2`$ and use Cauchy–Schwarz. Absorb the last term into $`G/2+C' h_1^2\bar f`$, integrate and use maximality of $`M`$ and comparability of the weights. This proves (R5). For symmetric two-point shifts, translating the midpoint and using the first bound shows that $`U`$ belongs locally to $`H^1`$, with local norm controlled uniformly on fixed buffered boxes. Indeed each directional squared $`L^2`$ difference is $`O(h_1^2)`$.

### 2.1. A weighted Hessian square

Fix $`i`$ and write $`a=A_{ii}`$. We claim
$$
                     \int_Q f a^2\,dy\le C_Q                                \tag{R6}
$$
on every bounded box $`Q`$. For positive definite $`A,A'`$ put
$$
 G_2=F((A+A')/2)-(f+f')/2,\qquad a'=A'_{ii},\qquad U'=\sqrt{f'}.
$$
Then
$$
 (U-U')^2+(f+f')\frac{(a-a')^2}{(a+a')^2}\le C G_2 .
$$
The first term follows from (R5). For the second normalize by congruence with the inverse square root of the midpoint. The two matrices now have eigenvalues $`1\pm \xi_j`$ in a common basis, $`|\xi_j|\le1`$. The diagonal ratio before normalization is a Rayleigh quotient in absolute value at most $`\max|\xi_j|`$. The normalized gap divided by $`F`$ of the original midpoint equals
$$
      1-\tfrac12\left(\prod(1+\xi_j)\right)^\beta
        -\tfrac12\left(\prod(1-\xi_j)\right)^\beta .
$$
It dominates $`c\sum \xi_j^2`$, by the strictly negative second derivative of $`F`$ at the identity and compactness with strict concavity on the interior of every nonconstant segment through it. The negative Hessian there is $`\beta[\operatorname{tr}(E^2)-\beta(\operatorname{tr}E)^2]`$ on symmetric $`E`$. This proves the bound, since $`f+f'\le2 F((A+A')/2)`$.

For $`L>0`$ use the truncation $`a_L=La/(L+a)`$, and let $`g=f a_L`$. The relative difference of two truncated values divided by their sum is bounded by the original relative difference. Thus
$$
             |g-g'|\le C\sqrt{G_2}\,(U a_L+U' a'_L).                        \tag{R7}
$$
For $`f,f'`$ within a factor four, split the product difference and use the preceding estimates. Otherwise $`\sqrt{G_2}\ge c(U+U')`$ already.

Let $`0\le\eta\le1`$ be a smooth compact cutoff equal to one on $`Q`$, and $`I_L=\int\eta^2 f a_L^2`$. Formula (R7), (R5) for symmetric shifts with translated centers and Cauchy–Schwarz give
$$
    \limsup_{\delta\downarrow0}\int
       \frac{|(\eta^2g)(y+\delta e_i)-(\eta^2g)(y)|}{\delta}\,dy
                                  \le C I_L^{1/2}.
$$
Indeed pair $`\sqrt{G_2}/\delta`$, bounded in $`L^2`$ on the buffer, with $`\eta^2(Ua_L+(Ua_L)_{\delta})`$. For each fixed $`L`$ the translated factor converges locally in $`L^2`$. The cutoff term is bounded in the limit by $`C\int \eta f a_L\le C I_L^{1/2}`$. The constant is independent of $`L`$.

The forward difference quotients of $`\partial_i\varphi`$ are nonnegative a.e. on lines, and converge a.e. to $`a`$. Apply Fatou with multiplier $`\eta^2g`$ and move the difference onto that multiplier. The slope bound gives
$$
    I_L\le\int\eta^2 f a_L a
         \le C I_L^{1/2}.
$$
Let $`L`$ increase to infinity. This proves (R6) without differentiating a Hessian entry.

### 2.2. Singular line curvature

On almost every line in direction $`i`$, let $`d\sigma=a\,du+d\sigma^\perp`$ denote the one-dimensional second derivative of $`\varphi`$, with $`u`$ the line coordinate. The measures have mass bounded by twice the Lipschitz constant. The disintegration of the distributional $`ii`$ derivative is given by these line measures by Fubini, and the density on a.e. line agrees with the a.e. directional second derivative by monotonicity of the first derivative. Use the absolutely continuous representative of $`U`$ on such lines. We need only
$$
                             U=0\qquad \sigma^\perp\text{-a.e.}                \tag{R8}
$$
For uniform shifts on $`[-h_1,h_1]`$, at a.e. center the averaged Hessian entry $`(A_*)_{ii}`$ equals $`\sigma(I)/(2h_1)`$, $`I=[u-h_1,u+h_1]`$, by convolution on the line. In particular with $`S_*=A_*-\bar A\ge0`$, its $`ii`$ entry is $`\sigma^\perp(I)/(2h_1)`$. Using concavity first at $`A_*`$, then on the shifts, gives
$$
    G\ge DF(A_*):S_*\ge\beta F(A_*)\,\frac{\sigma^\perp(I)}{\sigma(I)}
                \ge c\,\min_I U^2\,\sigma^\perp(I).
$$
Here $`A_*>0`$ at a.e. center, the trace bounds the directional ratio and $`\sigma(I)`$ is bounded. Integrate over a buffered box and divide by $`2h_1`$. The left side tends to zero by (R5). On every smaller box, reversing the line integrals and applying Fatou to the minima, using line continuity, shows that $`\int U^2\,d\sigma^\perp`$ vanishes on almost every line there. Use a countable exhaustion. This proves (R8), with no assumption that the line curvature was absolutely continuous.

## 3. From directional estimates to the rolling ball

Work on a smaller chart box $`Q`$ inside a fixed larger box. At a differentiability point $`Y=(y,\pm1)`$, let $`x=Y/\varphi(y)`$ and let $`n`$ be its unique outer normal. Then $`n/h(n)`$ supports $`P`$ at $`Y`$. Suppose $`0<t`$ is small and for another unit vector $`v`$ one has
$$
           h(v)-v\cdot x<t\,|v-n|^2 .
$$
Put $`\theta=|v-n|>0`$. The form $`v/h(v)`$ lies below $`P`$, missing the value at $`Y`$ by at most $`C t\theta^2`$. The difference from $`n/h(n)`$ has length at least $`c\theta`$ by the ball bounds. Its horizontal component has length at least $`c'\theta`$, since its scalar product with $`Y`$ has absolute value at most $`C t\theta^2`$ and $`y`$ is bounded. In some coordinate $`i`$ the two slopes therefore differ by at least $`c''\theta`$. Compare the two supporting affine functions at displacements $`\pm l e_i`$ in the chart, with $`l=C_0 t\theta`$ for a sufficiently large fixed $`C_0`$. The secant slope on one side differs from the derivative at the center by at least $`c''\theta/2`$, using the lower affine bound with the larger slope on the right, or the smaller one on the left. The line interval $`I`$ of radius $`l`$ has
$$
           \sigma(I)\ge c_1\theta,\qquad |I|/\sigma(I)\le C t,\qquad |I|\le C t .
$$

Let $`{\mathscr M}_i`$ be the one-dimensional centered Hardy–Littlewood maximal operator on these lines, extending the inputs by zero outside the buffered box. At almost every $`y`$ the line assertions for all $`i`$ hold simultaneously. By (R8),
$$
 \begin{split}
 U(y)&\le \sigma(I)^{-1}\int_I U\,d\sigma+\operatorname{osc}_I U\\
     &\le C t\big[{\mathscr M}_i(U A_{ii})(y)+{\mathscr M}_i(|\partial_i U|)(y)\big].
 \end{split}
$$
The right side divided by $`t`$, summed over the finitely many directions, has bounded $`L^2(Q)`$ norm by (R6), (R5), the one-dimensional $`L^2`$ maximal theorem and Fubini. This single bound works for every such $`t,v`$ at the point. When $`r(x)`$ is small, take $`t`$ decreasing to $`r(x)/2`$ from above, by the infimum in §1. Thus $`U/r(x)`$ has bounded $`L^2`$ norm on $`Q`$, with $`r(x)=0`$ excluded a.e. by $`U>0`$. Where $`r`$ is bounded below use the original $`U`$ bound. A finite rotated chart cover proves (R1), and absolute continuity of the integral gives the little-oh estimate.

## 4. Wulff shapes and the expansion

We use the classical normal formula
$$
             \Omega(N)=\int(\det H(h_N)_{\rm ac})^\alpha\,d\omega .
$$
More precisely the normal pushforward of physical affine area has this density. Indeed the a.c. part of ordinary area measure has density $`\det H(h_N)_{\rm ac}`$. The Gauss map on the positive-curvature regular part has Jacobian $`\kappa`$ and a unique inverse point for almost every normal there, giving the factor $`\kappa^\beta`$ with $`\kappa=1/\det H(h_N)_{\rm ac}`$ at inverse pairs. The zero-curvature part contributes zero. See §7. Thus for almost every $`n`$ on $`D>0`$ there is a regular supporting point $`x(n)`$ with $`r(x(n))>0`$. Put $`R(n)=r(x(n))`$ there. The support of the tangent inner ball is below $`h`$ with equality at $`n`$. Quadratic expansion gives $`B(n)\ge R(n) I`$ a.e. on $`D>0`$. In particular
$$
                \int_{\{D>0\}} D^\alpha\|B^{-1}\|^2\,d\omega<\infty          \tag{R9}
$$
by (R1).

The elementary symmetric polynomials of $`B`$ are integrable. For instance expand $`\det(B+I)`$, the a.e. ordinary density for $`M+\mathbb B`$, whose integral is bounded by the full ordinary area. Nonnegative coefficients give all the bounds. Also $`(1+t/r_0)^{-1}(M+t\mathbb B)\subseteq M`$ for $`t>0`$ by support order. Homogeneity and maximality give
$$
              \int[\det(B+tI)^\alpha-D^\alpha]\,d\omega\le C t .
$$
The integrand is nonnegative. At rank $`m-1`$ its ratio to $`t`$ goes to infinity. Fatou excludes that rank on a set of positive measure.

For sufficiently small $`|t|`$, $`W_t`$ is a convex body converging to $`M`$, by sandwiching with small homotheties. At almost every $`n\in E_t`$, the two second derivatives of $`h_{W_t}`$ and $`h+t\phi`$ coincide by the quadratic expansions and density of their equality set. The normal area measure of $`W_t`$ is supported on $`E_t`$, since each boundary point has an active constraint by compactness, and at a regular point its unique normal is the active one. Hence
$$
             \Omega(W_t)=\int_{E_t}\det(B+tH(\phi))^\alpha\,d\omega .
$$
Only a.e. values on $`E_t`$ are used where the matrix is positive semidefinite.

The discarded positive-density directions are controlled directly. Write $`\bar\phi`$ for the degree-one extension of the test to ambient space, unrelated to the chart averages above. For $`n`$ as in (R9), consider $`x(n)+t\nabla\bar\phi(n)`$. It attains the defining plane in direction $`n`$. In every unit direction $`v`$,
$$
 h(v)-v\cdot x(n)\ge R(n)(1-v\cdot n),\qquad
       |\phi(v)-v\cdot\nabla\bar\phi(n)|\le C_\phi(1-v\cdot n)
$$
by the tangent ball and smooth Taylor bounds. Thus $`R(n)\ge C_\phi|t|`$ implies $`n\in E_t`$. In particular the discarded integral of $`D^\alpha`$ is $`o(t^2)`$, and discarding the linear derivative $`t\alpha D^\alpha\operatorname{tr}X`$ there costs $`o(t^2)`$ too, by (R1) in normal variables.

For clarity, we justify second-order integration even without a lower bound on $`D`$. Put $`P(t)=\det(B+tH(\phi))=D+tP_1+t^2P_2+\cdots`$. All coefficients are bounded by $`C_\phi G_0`$, where $`G_0`$ is the sum of the elementary symmetric polynomials including one. This follows by diagonalizing the positive semidefinite $`B`$ and expanding in principal minors. On $`D>0`$, $`|P_1|\le C D/R`$, $`|P_2|\le C D/R^2`$. Replacing $`(P(t))_+^\alpha`$ by $`(D+tP_1+t^2P_2)_+^\alpha`$ costs $`O(|t|^{3\alpha}\int G_0^\alpha)=o(t^2)`$ in $`L^1`$, since $`3\alpha>2`$. On $`R\ge C'|t|`$ for $`C'`$ sufficiently large the second-order quotient after subtracting the constant and linear terms of the truncated power is bounded by $`C D^\alpha/R^2`$ by scalar Taylor expansion. On $`R<C'|t|`$ the same bound follows from
$$
          |(x+y)_+^\alpha-x^\alpha|\le x^{\alpha-1}|y|\quad (x>0)
$$
and $`|t|/R\le C' t^2/R^2`$ on that set. Thus dominated convergence gives the quadratic coefficient $`\tfrac12{\cal Q}_M(\phi)`$. Removing the discarded directions costs $`o(t^2)`$ also for the remainder by the same domination and the $`L^1`$ truncation error.

On $`D=0`$ we have $`P_1=0`$ a.e. by the rank bound. On $`E_t`$ the power there equals $`|t|^{2\alpha}(P_2)_+^\alpha`$ up to an $`O(|t|^{3\alpha}G_0^\alpha)`$ error. This gives (R3) with the linear functional in (R2), and also differentiability since $`2\alpha>1`$. There is no presumption of a uniform $`o(t)`$ estimate on the difference of the support functions $`h_{W_t}`$ and $`h+t\phi`$.

## 5. Pressure, sign and rank off its support

For smooth $`\phi\le0`$, $`W_t\subseteq M`$ for $`t>0`$, so the linear functional in (R2) is nonpositive on such tests. Its positivity gives a finite nonnegative measure. Both signs of any smooth test supported compactly in $`h<h_K`$ are feasible for small $`t`$, giving the support assertion. Linear tests have vanishing $`H`$, so $`\int n\,d\lambda=0`$. If a smooth $`\phi\ge h`$, then $`(1+t)W_{-t/(1+t)}\subseteq M`$ for small positive $`t`$. This yields $`\int\phi\,d\lambda\ge k\Omega(M)`$. For smooth $`\phi\le h`$, use $`(1-t)W_{t/(1-t)}`$ to obtain the reverse inequality. Approximate $`h`$ uniformly from both sides to conclude. This establishes (R2). For any test with zero first variation and a sequence of feasible nonzero $`t\to0`$, (R3) gives the asserted nonpositive quadratic variation because its displayed residual term is nonnegative.

Here are details on the stronger rank bound. Fix $`p\notin\operatorname{supp}\lambda`$ and $`x_*\in M`$ with $`p\cdot x_*=h(p)`$. A direct cutoff using $`x_*`$ on a neighborhood need not control other supporting points there. Instead use the following countable family. Choose a vector $`z`$ with rational coordinates and a positive integer $`c`$. On any spherical ball $`U`$ from a countable base with closure disjoint from the pressure support and $`c z\cdot n>1`$ throughout $`\overline U`$, take a smooth cutoff $`0\le\chi\le1`$ supported in $`U`$ and equal to one on a smaller ball $`V`$ from a countable base, $`\overline V\subset U`$. Use
$$
                              \phi(n)=\chi(n)(1-c z\cdot n).
$$
The test is nonpositive, has zero first variation and is feasible for every sufficiently small $`t>0`$. Therefore (R3) gives $`\int_{E_t\cap\{D=0\}}(P_2)_+^\alpha\,d\omega=O(t^{2-2\alpha})`$.

For every $`p,x_*`$ as above, choose $`z`$ within $`r_0/4`$ of $`x_*`$, $`c>4/r_0`$, and such balls $`V,U`$ with $`p\in V`$. At every supporting normal $`v`$ of $`M`$ at $`x_*`$, $`v\cdot z\ge3r_0/4`$. Where $`v\cdot z>r_0/2`$, we have
$$
                 \phi(v)\ge 1-c z\cdot v\ge v\cdot(p-c z).
$$
On the complementary compact set $`h(v)-v\cdot x_*>0`$ uniformly. Consequently $`x_*+t(p-c z)`$ belongs to $`W_t`$ for all sufficiently small $`t>0`$, and $`p\in E_t`$. On $`V`$, $`H(\phi)=I`$, so $`P_2`$ is the elementary symmetric polynomial of degree $`m-2`$ of $`B`$. Fatou along a positive sequence tending to zero, for each fixed test, excludes positive measure of eventually retained rank-$`(m-2)`$ points of $`V`$. The countable family covers every $`p`$ off the support in the sense just proved. This gives the rank conclusion without any uniqueness of the normal at $`x_*`$.

## 6. Projective moments with the prescribed normal marginal

For a fixed matrix $`A_1`$ and vectors $`a,\ell`$, write
$$
           V(x)=A_1 x+a+(\ell\cdot x)x,\qquad
           T_t x=\frac{(I+tA_1)x+t a}{1-t\ell\cdot x}.
$$
Denominators are positive on a common enclosing ball for small $`|t|`$. These maps preserve segments as sets between the transformed endpoints and hence preserve convexity. For a body $`L`$ about zero,
$$
 \Omega(T_t L)=|\det(I+tA_1+t^2 a\otimes\ell)|^b
                         \int(1-t\ell\cdot x)^{-m}\,d\nu_L(x).
$$
Indeed $`x\mapsto x/(1-t\ell\cdot x)`$ changes the homogeneous gauge by subtraction of the linear form $`t\ell`$, leaving the chart Hessian unchanged and changing only the weight. Apply the remaining affine map and its determinant factor. The physical affine measures of $`W_{-t}`$ converge weakly to $`\nu`$ by convergence of masses and upper semicontinuity on nonnegative continuous tests as in [CT1, §§5–6](CT1-Continuous.md). Alternatively the proof of (R3) gives $`L^1`$ convergence of the normal affine densities, and support points converge at almost every normal of unique support by compactness. This proves weak convergence directly.

On the compact set $`\Gamma=\{h=h_K\}`$ put $`F_M(n)=\{x\in M:n\cdot x=h(n)\}`$ and $`q(n)=\max_{x\in F_M(n)} n\cdot V(x)`$. This is upper semicontinuous by compactness. If a smooth $`\phi`$ strictly majorizes $`q`$ on $`\Gamma`$, then $`T_t W_{-t}\subseteq K`$ for all small $`t>0`$. Otherwise a sequence of violating normals and points in $`W_{-t}`$ limits along a subsequence to $`n\in\Gamma,\ x\in F_M(n)`$, and $`n\cdot V(x)\ge\phi(n)`$ by the defining inequalities and the uniform expansion of $`T_t`$. Apply maximality and (R2), then approximate $`q`$ from above by smooth strict majorants to obtain
$$
    b\Omega(M)\operatorname{tr}A_1 + m\int \ell\cdot x\,d\nu
                           \ \le\ \int q\,d\lambda .                         \tag{R10}
$$
Such approximation follows by taking the supremum of $`q(u)-j|n-u|`$ over $`u\in\Gamma`$, then uniformly smoothing with a small positive buffer. The Lipschitz majorants decrease to $`q`$ on $`\Gamma`$.

The right side of (R10) is the maximum of $`\int n\cdot V(x)\,d\gamma`$ over all nonnegative lifts of $`\lambda`$ on the compact contact relation. For the lower bound partition $`\Gamma`$ into cells of arbitrarily small diameter. In each positive-mass cell choose a point with $`q`$ at least its cell average up to a vanishing error, and choose a maximizing contact point there. Give the pair the cell mass and pass to a weak limit. The limit has the required marginal, and $`n\cdot V(x)`$ is continuous on pairs. The upper bound is immediate. The set of lifted moment vectors is compact and convex. Separation, using (R10) for every $`A_1,\ell`$ and $`\int n\,d\lambda=0`$, gives one lift satisfying (R4). If $`K`$ is a polytope, a test vanishing at all its facet normals gives $`W_t\subseteq K`$ for both signs by the facet inequalities alone. This forces the asserted support restriction without excluding any nonsmooth point of $`M`$.

## 7. A further consequence for competing shapes

No nonzero affine field $`V(x)=Lx+c`$ can satisfy
$$
                        x\pm V(x)\in K\qquad (x\in M).                        \tag{R11}
$$
In particular a nonconstant affine pencil of bodies $`M_t=(I+tL)M+t c`$ cannot pass through an interior parameter at a maximizer with feasibility on both sides. The conclusion concerns affine **pencils**, not arbitrary pairs related by one affine map.

To prove this, fix $`\Gamma`$ as in §6 and put
$$
       Z=\{n\in\Gamma:L^T n\text{ is proportional to }n\}.
$$
We show $`Z`$ positively spans $`\mathbb R^d`$. Otherwise some unit $`e`$ satisfies $`n\cdot e\le0`$ on $`Z`$. Put $`W(x)=e(e\cdot x+2R_0)-\delta x`$ for $`0<\delta<1/d`$. This affine field has strictly positive linear trace. It points strictly inward in every plane with normal $`n\in Z`$ at every $`x\in F_M(n)`$, since $`h(n)\ge r_0`$.

Consider regular points $`x`$ of $`\partial M`$ such that $`x+tW(x)`$ is not in $`\operatorname{int}K`$, with $`t>0`$ small. Some unit normal $`v`$ has $`h_K(v)-v\cdot x\le t\,v\cdot W(x)\le C t`$. For all such pairs the vector $`L^T v`$ has perpendicular component to $`v`$ of length at least some $`a_0>0`$. If this failed along $`t\downarrow0`$, a limiting contact pair would have normal in $`Z`$ and nonnegative scalar product with $`W`$, impossible. From (R11), the two linear forms with vectors $`v_\pm=v\pm L^T v`$ satisfy
$$
       0\le h_M(v_\pm)-v_\pm\cdot x\le C' t .
$$
Indeed their upper bounds on $`M`$ are $`h_K(v)\mp v\cdot c`$, and $`|v\cdot V(x)|\le h_K(v)-v\cdot x`$. The vectors have lengths bounded below and above, and their unit directions are uniformly separated by the perpendicular bound and compactness. At least one stays a fixed positive distance from the outer normal at $`x`$. The rolling-ball formula gives $`r(x)\le C''t`$. If the set of such pairs is eventually empty the same area estimate below is immediate.

Consequently the affine mass discarded in intersecting $`(\operatorname{id}+tW)M`$ with $`K`$ is bounded before transformation by $`o(t^2)`$, by (R1). More explicitly every retained boundary point with image in $`\operatorname{int}K`$ has unchanged boundary geometry in its image neighborhood after intersection. Thus the intersection has affine area at least
$$
    \det(I+t(e\otimes e-\delta I))^b\,(\Omega(M)-o(t^2))>\Omega(M)
$$
for small positive $`t`$. This contradicts maximality and proves positive spanning.

The halfspaces $`n\cdot x\le h(n)`$ for $`n\in Z`$ now bound a convex body $`P_*`$ with interior. If $`L^T n=a_n n`$, (R11) at a contact gives $`n\cdot c=-a_n h(n)`$. Therefore
$$
    n\cdot(x+tV(x))-h(n)=(1+t a_n)(n\cdot x-h(n)) .
$$
For all small $`|t|`$ every factor is positive and the affine map is invertible, so it preserves $`P_*`$ onto itself. Hence $`\det(I+tL)\equiv1`$ as a polynomial. Since the eigenvectors in $`Z`$ span for $`L^T`$, all eigenvalues vanish and $`L=0`$. The relations for $`c`$ then give $`c=0`$. This proves the claim.

## 8. Checks, sources and limitations

At the Euclidean unit ball the rolling radius is one, $`B=I`$ and (R2) is $`\lambda=\alpha m\,d\omega`$. Its mass is $`k\Omega(M)`$. In (R3), $`\phi=1`$ gives the constant and first two derivatives of $`(1+t)^k\Omega(M)`$, and a linear test gives zero derivatives. In contrast an unsupported normal with several active planes can have a support-function error of order $`|t|`$. The argument controls the omitted **affine mass** using (R1). Removing the residual from (R3) by an ordinary first-order estimate would be unjustified since $`2\alpha<2`$.

The inputs are Rigidity (H1)–(H4), Hessian (N1)–(N3), Corners (C10)–(C15), Wulff (W1)–(W9), Contact (C2)–(C3), Projection (P10), and CT1 for weighted upper semicontinuity. We supply the needed arguments. Earlier Wulff used a $`C^1`$ boundary assumption above ambient dimension five. The rolling estimate uses directional differences and the vanishing trace on singular line curvature in place of that assumption. The contact calculation gives a lift with prescribed marginal, extending the finite-moment formulation. The comparison in §7 extends the free shear obstruction of Projection (P10) by using the same rolling bound.

Background includes Alexandrov differentiability, the area formula, standard weak derivative and one-dimensional maximal theorems, affine covariance and the normal formula for generalized affine area. See Böröczky, Figalli and Ramos, [Remark 8.2.3 and Proposition 8.2.5](https://www.renyi.hu/~carlos/Book-Brunn-Minkowski.pdf#page=325), and [Schneider, equation (3)](https://home.mathematik.uni-freiburg.de/rschnei/Aff.surf.ell.type.pdf). No lower bound on positive curvature, $`C^1`$ conclusion for all dimensions, universal uniqueness or formal certification is claimed.

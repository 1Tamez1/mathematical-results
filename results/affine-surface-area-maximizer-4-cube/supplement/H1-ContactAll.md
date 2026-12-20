# Note H1. Uniform leading terms at cube and simplex contacts in all dimensions at least four

## 1. Statements

Put $`m=d-1\ge3,\ \beta=1/(m+2),\ b=m/(m+2),\ a=m^2/2,\ q_0=a/(a-1)`$. Let $`K`$ be the cube or regular simplex centered at zero with inradius one, $`N`$ its number of facets and $`\Omega`$ the maximum generalized affine surface area among compact convex subsets of $`K`$. Put $`\sigma_{m-1}=|\mathbb S^{m-1}|`$. Define
$$
  \mathcal L=\frac{(m^2-2)\Omega}{(m-2)N\sigma_{m-1}},\qquad
  C=\frac{\sqrt{a-1}}{a}\,\mathcal L^{-(m+2)/2},\qquad
  K_0=\frac{a-1}{a}(aC)^{-1/(a-1)} .
$$
For a global maximizer $`M`$, at each unit facet normal $`n`$, write its inward graph as $`(1-u(x))n+x`$ at the contact $`n`$, $`x\in n^\perp\simeq\mathbb R^m`$. Let $`g(y)=h_M(n+y)-1`$, $`y\in n^\perp`$.

**H1.** Uniformly over all global maximizers and facets, as $`r\downarrow0`$,
$$
        \frac{u(r\,\cdot)}{r^a}\longrightarrow C|\cdot|^a,\qquad
        \frac{g(r\,\cdot)}{r^{q_0}}\longrightarrow K_0|\cdot|^{q_0}.       \tag{1}
$$
The convergence is locally uniform including zero, and smooth to every fixed order on compact sets off zero.

**H2.** Uniformly in the same sense, if $`\Omega_n(t)`$ denotes the affine area of the cap in $`X\cdot n\ge1-t`$, then
$$
                        \lim_{t\downarrow0}\frac{\Omega_n(t)}t
                         =\frac{m^2-2}{m-2}\,\frac{\Omega}{N}.               \tag{2}
$$
These normalizations are before any affine change. The results can be applied in these coordinates after pulling back an affine image of $`K`$, using affine covariance.

We use only local annular regularity and a direct variation of all caps. In particular no regularity of the rest of the free boundary is needed. The weighted identity extends Note [T1](T1-Tangent.md), which adapted the level formulas of the September 2026 OpenAI affine Bernstein preprint. The profile compactness input Note [Lat-R1](Lat-R1-Profiles.md) simplifies the limiting argument substantially.

## 2. Local input and pressure

Note [C1](C1-Contacts.md) gives the exact contacts and the two-sided bounds $`u(x)\asymp |x|^a,\ g(y)\asymp |y|^{q_0}`$. Each maximizer is invariant under the full reflection group of its wall. By Note [Lat-R1](Lat-R1-Profiles.md) the inward graphs are smooth with positive Hessians on a common small punctured patch. For any choices of maximizers and scales tending to zero the rescaled graphs have subsequences converging locally uniformly and in $`C^4`$ on compact sets off zero. Each limit is smooth with positive Hessian there. On fixed closed annuli away from zero there are uniform $`C^{4,\alpha}`$ estimates and positive upper and lower Hessian bounds for the rescalings, for any fixed $`0<\alpha<1`$. These estimates also give all higher interior derivative bounds. Indeed on a slightly larger annulus the affine maximal graph equation
$$
        (\operatorname{cof}D^2u):D^2[(\det D^2u)^{\beta-1}]=0
$$
is uniformly elliptic of order four up to an overall sign, with leading symbol a positive multiple of $`(\xi^T(D^2u)^{-1}\xi)^2`$ after that sign choice. The leading coefficients are smooth functions of $`D^2u`$, and the other terms are quadratic in $`D^3u`$ with such coefficients. Differentiate and apply the interior linear elliptic Schauder estimate on smaller annuli, iterating for any prescribed order. In using Note [Lat-R1](Lat-R1-Profiles.md) the nonnegative local comparison follows from the uniform graph patches of C1, as detailed in Note [Lat-R1](Lat-R1-Profiles.md) §4.

Write $`A=D^2u,\ F=(\det A)^\beta`$. For any smooth radial cutoff $`\chi`$ compactly supported inside the small graph patch and equal to one near zero,
$$
                 \int F A^{-1}:D^2\chi\,dx
                            =-m(m+1)\Omega/N.                             \tag{3}
$$
Indeed in each patch change the graph to $`u+s\chi`$ with the same profile of $`\chi`$ at each contact. For both signs of small $`s`$ this gives a convex body before imposing the wall. The varying Hessian occurs on compact smooth strictly convex annuli. Near zero the change is a translation, and near the patch rim it vanishes. More explicitly, on the full projection in the normal direction the inward endpoint remains convex by local convexity, stays below the opposite endpoint, and the projection and opposite endpoint are unchanged. The finitely many disjoint changes can be made in succession, since they are confined to disjoint small neighborhoods of the contacts with fixed outer collars. For each of the next changes its local graph and a positive gap to the opposite endpoint persist, by taking $`|s|`$ sufficiently small.

In each facet direction the new support value is $`1-s`$, by the constant shift near its unique contact and fixed positive slack elsewhere outside that neighborhood. Thus dilation by $`(1-s)^{-1}`$ gives a feasible body. The dilation multiplies area by $`(1-s)^{-(m+1)b}`$. Even without smoothness elsewhere the area before dilation changes by just the graph integrals on the transition annuli. Differentiating at zero and using facet transitivity gives (3) since $`(m+1)b/\beta=m(m+1)`$. The same formula holds on every rescaled patch for a fixed compact radial cutoff in the scaled coordinates, by $`(a-2)(b-1)=2-m`$.

## 3. Level support variables

Let $`h(t,e)`$ be the support of $`\{u\le t\}`$ at $`e\in\mathbb S^{m-1}`$, for sufficiently small $`t>0`$. These smooth strictly convex sublevels contain zero in their interiors. Put
$$
 \begin{split}
 x(t,e)&=he+\nabla_e h,\qquad J=-h_{tt},\qquad R=\nabla_e^2h+hI,\\
 \alpha_0&=(J/\det R)^\beta,\qquad f=\log(\alpha_0/h),\qquad
                                 w=x\cdot\nabla u.
 \end{split}
$$
Here $`\nabla_e`$ is spherical. We use $`\alpha_0`$ only for this scalar, unrelated to a Hölder exponent. Since $`\nabla u=e/h_t,\ h_t>0`$, differentiating $`u(x(t,e))=t`$ shows that the pullback of $`h_t A`$ is the block matrix $`\operatorname{diag}(J,R)`$. Indeed $`e\cdot x_{tt}=h_{tt}`$, $`e\cdot x_{te}=0`$ in angular directions, and $`e\cdot\nabla_e^2x=-R`$. In particular $`J>0,\ R>0`$. The Jacobian of $`x`$ is $`h_t\det R`$, so
$$
 \begin{split}
    F&=\alpha_0/h_t,\qquad w=h/h_t,\qquad e^f=F/w,\\
    d\mathcal A&=F\,dx=J^\beta(\det R)^{1-\beta}\,dt\,de,\\
    d\mu&=e^{m f/2}d\mathcal A=h^{-m/2}\sqrt{J\det R}\,dt\,de .             \tag{4}
 \end{split}
$$
Use the metric $`\operatorname{diag}(J,R)/h`$ and define
$$
 D_t=\sqrt{h/J}\,\partial_t,\quad T_t=(h/J)\partial_{tt},\quad
 T_e=hR^{-1}:\nabla_e^2,\quad
      \langle D_e v,D_e z\rangle=hR^{-1}[\nabla_e v,\nabla_e z].
$$
Write $`p=D_t\log h,\ d_f=D_t f,\ q=D_t\log t,\ p_e=D_e\log h,\ f_e=D_e f`$.

Compactly supported smooth variations of $`h`$ in this open strip are admitted in both signs by positivity of $`h_t,J,R`$, nestedness and unchanged collars. The block formula gives convexity of the resulting level graph. Using the divergence-free spherical cofactor of $`R`$, stationarity of (4) gives
$$
             -\partial_{tt}(\alpha_0^{-(m+1)})
                 +(m+1)\operatorname{cof}R:(\nabla_e^2\alpha_0+\alpha_0 I)=0 .
$$
Dividing by $`(m+1)\alpha_0^{-(m+1)}J/h`$, using $`\log\alpha_0=f+\log h`$ and $`T_e\log h=m-1-h\operatorname{tr}R^{-1}-|p_e|^2`$, gives
$$
 m-2+T_t f+T_e f-p^2-(m+1)(p+d_f)^2+
                          2\langle p_e,f_e\rangle+|f_e|^2=0 .              \tag{5}
$$

## 4. A monotone quantity

Put
$$
 c_0=(m+2)/2,\quad \eta=(m-2)/m,\quad D_0=m^2+2m-4,\quad
 \theta=\frac{m^2(m-2)}{2D_0},\quad
 \widehat f=f+\tfrac2m\log t,\qquad dW=e^{\theta\widehat f}d\mu .
$$
For smooth $`\zeta(t)`$ compactly supported in the positive height strip and any smooth $`z`$, integrate by parts to obtain
$$
 \begin{split}
 \int\zeta^2 T_t z\,dW&=
 \int [\zeta^2(mp+(c_0-\theta)d_f-\tfrac{2\theta}m q)
                                  -2\zeta D_t\zeta]\,D_tz\,dW,\\
 \int\zeta^2 T_e z\,dW&=-\int\zeta^2
            \langle 2p_e+(c_0+\theta)f_e,D_e z\rangle\,dW .
 \end{split}
$$
In fact the coordinate density of $`\mu`$ times $`h/J`$ is $`h^{-m}e^{-c_0 f}`$, and times $`hR^{-1}`$ is $`h^2e^{c_0 f}\operatorname{cof}R`$. These identities give both formulas including the differentiated weight.

In each row below, integration of the left column against $`\zeta^2\,dW`$ gives the integral of the right column against $`2\zeta D_t\zeta\,dW`$. The equations used are $`T_t\log h=-1-p^2,\ T_t\log t=-q^2`$, and (5).
$$
 \begin{array}{ll}
  1+(m+1)p^2+(c_0-\theta)p d_f-\frac{2\theta}m p q &p\\
  (1-\frac{2\theta}m)q^2+m p q+(c_0-\theta)d_f q &q\\
 -(m-2)+(m+2)p^2+(m+2)p d_f+(m/2+\theta)(d_f^2+|f_e|^2)
                                  +\frac{2\theta}m d_f q &-d_f .
 \end{array}
$$
Add with weights $`m-2,\eta,1`$ respectively. Put $`P=p-q/a,\ Z=d_f+2q/m`$. The left hand sum is
$$
 \mathcal E=(P,Z)
   \begin{pmatrix}
       m^2 & m(2m^2-m-2)/D_0\\
       m(2m^2-m-2)/D_0 & m(m^2-2)/D_0
   \end{pmatrix}
    \binom{P}{Z} +(m/2+\theta)|f_e|^2.                                       \tag{6}
$$
Here $`\binom{P}{Z}`$ denotes the two-entry column. The matrix determinant is
$`m^2(m-2)(m-1)(m^3+m^2-m-2)/D_0^2>0`$.

Write $`dW=\rho\,dt\,de`$ and define
$$
              B(t)=\int_{\mathbb S^{m-1}}\rho\sqrt{h/J}\,
                                    [(m-2)p+\eta q-d_f]\,de .
$$
Integration by parts in $`t`$ in the summed identity gives
$$
                            B'(t)=-\int\rho\,\mathcal E\,de\le0 .           \tag{7}
$$
Indeed the right side before integration by parts is $`\int(\zeta^2)' B\,dt`$ and all quantities are smooth on the open strip.

If $`u_s(x)=s^{-a}u(sx)`$ then $`h_s(t,e)=s^{-1}h(s^a t,e)`$ and $`f_s(t,e)=f(s^a t,e)+m\log s`$. Thus $`\widehat f_s(t,e)=\widehat f(s^a t,e)`$, $`\rho_s(t,e)=s^a\rho(s^a t,e)`$, and $`B_s(t)=B(s^a t)`$. These identities also follow directly from the metric $`\operatorname{diag}(J,R)/h`$. At height one of the rescaled graphs the bounds of §2 on fixed annuli give uniform boundedness of $`B_s(1)`$ as $`s\to0`$. Indeed the level set and its normals are smoothly parametrized by inverting $`x\mapsto (u_s(x),\nabla u_s(x)/|\nabla u_s(x)|)`$. By growth it stays on a compact annulus, its gradient is bounded away from zero by convexity, and the inverse has uniformly bounded derivatives by the positive Hessian bounds. Equivalently pass to converging subsequences in §2. Hence $`B(0+)`$ exists and is finite.

## 5. Identification and uniformity

First fix a maximizing graph and take any tangent limit $`v`$ along the rescalings of §2. On each positive height interval the levels of $`u_s`$ converge smoothly along the subsequence to those of $`v`$. The monotone quantity of $`v`$ is constant by the scaling rule and existence of $`B(0+)`$. Equations (6)–(7) force $`P=Z=f_e=0`$ everywhere. Thus $`h(t,e)=t^{1/a}h(1,e)`$ for these limiting levels, and $`\widehat f`$ is constant. In particular $`v`$ is homogeneous of degree $`a`$, $`w=a v`$, and
$$
           (\det D^2v)^\beta=\text{const}\cdot v^{1-2/m},
           \qquad
           \det D^2v=\text{const}\cdot v^{m-4/m}\qquad(x\ne0).
$$
Put $`\lambda=2/a`$ and $`z=v^\lambda`$, the square of the gauge of $`\{v\le1\}`$. It is convex and homogeneous of degree two. Euler's identity gives $`D^2v\,x=(a-1)\nabla v`$, so off zero
$$
 \det D^2 z
   = \lambda^m v^{m(\lambda-1)}\det D^2v
          \left(1+(\lambda-1)\frac a{a-1}\right)
   =\text{positive constant}.
$$
An elementary argument suffices on this punctured domain. For each fixed unit vector $`e`$, differentiating the constant log determinant twice gives
$$
  (D^2z)^{-1}:D^2 z_{ee}
       =\left|(D^2z)^{-1/2}(\partial_eD^2z)(D^2z)^{-1/2}\right|^2\ge0 .
$$
The degree-zero function $`z_{ee}`$ attains a maximum on the unit sphere, hence in the connected open punctured space. The strong maximum principle gives a constant there. This holds for every $`e`$, so $`z`$ is quadratic. Invariance under the facet stabilizer makes its matrix scalar, by irreducibility on the tangent space as in Note [C1](C1-Contacts.md). Thus $`v(x)=C'|x|^a`$ for some $`C'>0`$.

To identify $`C'`$, pass (3) to the limit with a radial cutoff equal to one near zero. Only a fixed annulus contributes. The limiting tensor has tangential eigenvalue $`L r^{2-m}`$ and radial eigenvalue $`L r^{2-m}/(a-1)`$, with $`L=(a C')^{-2/(m+2)}(a-1)^\beta`$. Since $`\int_0^\infty r\chi''\,dr=1,\ \int_0^\infty\chi'\,dr=-1`$, we have
$$
                \sigma_{m-1}L\left(m-1-\frac1{a-1}\right)
                              =m(m+1)\Omega/N .
$$
Thus $`L=\mathcal L,\ C'=C`$, independent of the graph and subsequence.

The limit $`B(0+)`$ is consequently common to every maximizing graph. For every fixed small $`t>0`$, the function $`B(t)`$ depends continuously on the maximizer in Hausdorff distance. Indeed convex graph convergence is locally uniform on a common buffered patch, and the uniform annular estimates in §2 give smooth convergence on the compact annulus of levels near $`t`$. Hence for the compact maximizing family $`B(t)\to B(0+)`$ uniformly by Dini's theorem on a decreasing sequence of heights and monotonicity. There are finitely many facets. For any sequence of varying graphs and scales tending to zero, every tangent limit now again has constant $`B`$. The classification and (3) therefore apply as above. This proves the claimed uniform smooth convergence for the primal graphs off zero. The common growth bound covers zero in local uniform convergence.

For bounded scaled slopes the original support points are in the graph patch for sufficiently small scales by compactness and singleton contact. The two-sided growth bounds confine the scaled optimizing points to a fixed bounded set. Legendre transformation thus gives locally uniform convergence of the rescaled supports to the conjugate of $`C|x|^a`$, namely $`K_0|y|^{q_0}`$. Here the slope scale corresponding to $`s`$ in the graph is $`s^{a-1}`$. On compact slope annuli the inverse gradient maps stay on compact annuli off zero and converge smoothly by the positive Hessian bounds. This proves (1).

Finally $`m+(a-2)b=a`$, so cap area divided by $`t`$ is the affine area of the normalized unit cap with $`s=t^{1/a}`$. On its fixed bounding ball the densities are bounded by $`C_1|x|^{a-m}`$ by §2, integrable at zero. Convergence of sublevels away from the limiting level sphere and (1) give limiting area
$$
  \sigma_{m-1}(aC)^b(a-1)^\beta
              \int_0^{C^{-1/a}}r^{a-1}\,dr
     =\sigma_{m-1}\mathcal L .
$$
This proves (2).

## 6. Checks and provenance

* At $`m=3`$ the matrix in (6) is $`\tfrac1{33}\left(\begin{smallmatrix}297&117\\117&63\end{smallmatrix}\right)`$, giving the identity of Note [T1](T1-Tangent.md). Formula (2) gives $`7\Omega/8`$ for the four-dimensional cube, and $`7\Omega/5`$ for the four-dimensional simplex. At $`m=2`$ both the determinant and the radial pressure factor vanish. No conclusion in that case follows from this argument.
* Note [C1](C1-Contacts.md), all-maximizer contact scope. Note [Lat-R1](Lat-R1-Profiles.md), R1–5 and §4 for annular compactness. No use of global Plateau regularity or a pre-existing homogeneity assertion.
* The level method adapts [OpenAI, The affine Bernstein theorem in dimensions three through nine, §§4.1–4.3](https://raw.githubusercontent.com/openai/math/main/preprints/The-affine-Bernstein-theorem-in-dimensions-three-through-nine-September-24-2026/main.pdf), PDF, and Note [T1](T1-Tangent.md). The calculation here is in one base variable, with a different scale weight and a log-height identity. We invoke no entire affine Bernstein theorem for these singular graphs.

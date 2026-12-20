# Note F10. A comparison on the weight simplex and the cost of retaining the vertex term

## 1. Statements

Fix the single cube $`K=[-1,1]^4`$. Maximize generalized affine area
$`\Omega=\int_{\partial M}\kappa^{1/5}dS`$ using a.e. curvature, zero area on thin sets and all nonempty compact convex subsets as competitors. Take any global maximizer $`M`$. Put
$$
 \alpha=4/5,\quad\beta=1/5,\quad b=3/5,\quad k=4b=12/5.
$$
Use the open probability simplex of weights $`w`$. Use ordinary Lebesgue measure $`du`$ in the three coordinates $`u=(w_1,w_2,w_3)`$. Put $`e=(1,1,1)^t,\ c=e/4,\ x=u-c`$. Write $`v_i`$ for the vertices in **centered** coordinates, so $`v_4=-c`$. Functions below use $`x`$ as argument, with $`u`$ and $`w`$ understood.

Use the log support and the area law of Note [Lat-L1](Lat-L1-LogBlocks.md) and Note [Q4](Q4-SimplexEntropy.md),
$$
 \begin{split}
 F=F_M&=\max_{X\in M,\ X_i>0}\sum_i w_i\log X_i,\quad
 G=(\textstyle\sum_i w_i\log w_i)'',\quad U=F'',\\
 A&=U^{-1},\quad B=(G-U)^{-1},\quad R=\alpha A-\beta B,\\
 \rho\,du&=\text{law of }(X_iY_i)_i\text{ under affine area divided by }\Omega(M).
 \end{split}
$$
Here $`Y`$ is the supporting covector normalized by $`X\cdot Y=1`$ at the sampled boundary point. Primes mean differentiation in the three coordinates. For a second global maximizer $`N`$ let
$$
 f=F_N-F,\quad D=f'',\quad j=f-x\cdot df,\quad
 \Delta_x(D)=\det(I+A D)^\alpha\det(I-B D)^\beta,\qquad -U<D<G-U .
$$
We also allow $`f`$ to be any sufficiently small multiple of a smooth permutation-invariant test on the closed simplex vanishing at the vertices. Then $`F+f`$ specifies a feasible competitor $`N`$.

**F1.** Put $`L(z)=(e^{kz}-1)/k,\ f_0=f(0)`$, and let
$$
 \begin{split}
 P(f)&=b\sum_{i=1}^4\left\{f_0 L'(f_0)-L(f_0)
       +\int_0^1\frac{L(j(tv_i))-L(f_0)-L'(f_0)(j(tv_i)-f_0)}{t^2}\,dt\right\}\ge0,\\
 C(x)&= k [x]^t\!\left[\int_1^{r_*(x)} \lambda\,\rho(\lambda x) R(\lambda x)\,d\lambda\right][x].
 \end{split}                                                            \tag{1}
$$
The end parameter $`r_*`$ is the supremum along this ray in the simplex and $`[x]z=x\times z`$. The field $`C`$ is defined a.e. The following comparison has no closeness assumption on the two maximizers.
$$
 \boxed{\quad\frac{\Omega(N)}{\Omega(M)}-1
 =\int e^{kj}\{\rho[\Delta_x(D)-1-R:D]-C:\operatorname{cof}D\}\,du-P(f).\quad}
                                                                         \tag{2}
$$
For different maximizers the integral must therefore reach $`P(f)`$. One sufficient test for equality of all maximizing bodies would be an upper bound
$$
                \int \rho e^{k j} J(x,D)\,du\ \le\ 1-\theta P(f)           \tag{3}
$$
on maximizing pairs, with $`\theta\ge0,\ J\ge\Delta`$, strict majorization for $`D\ne0`$ a.e. in $`x`$. Indeed the area ratio is the integral with $`\Delta`$, and an affine $`f`$ with the prescribed vertex values vanishes. A natural strict majorant is $`\det(I+R D)`$. We test extending (3) to all the small smooth perturbations above. This is relevant also to trying to dominate the integrand in (2) pointwise after adding divergences.

**F2.** Suppose a Borel measurable majorant $`J(x,D)`$ dominates $`\Delta_x(D)`$ for a.e. $`x`$ and **all** $`-U<D<G-U`$, with $`J(x,0)=1`$. Suppose it is affine in the list of minors of $`D`$, including the entries. Allow arbitrary measurable coefficients. If (3) holds on sufficiently small multiples of each of the smooth tests above, then
$$
                 \theta\le 1-\frac3\pi(1-1/\sqrt3).                       \tag{4}
$$
In particular one cannot keep the full term $`P`$ by this procedure. This rules out pointwise domination by the tangent plus $`C:\operatorname{cof}D/\rho`$ itself, or by any pointwise majorant of this type obtained by adding terms that integrate to zero with the prescribed weight. Already non-strict domination is excluded at $`\theta=1`$.

**F3.** For a second obstruction keep the domination, touching and small-test hypotheses but replace affinity in the minors by a Peano expansion
$$
           J(x,D)=1+R:D+H_x[D,D]+o_x(|D|^2)
$$
a.e., with $`H_x`$ a quadratic form in the symmetric entries, nonnegative on $`D=z z^t`$ for every $`z`$. This last hypothesis holds for rank-one convex majorants. Average over the permutations of $`w`$ if necessary, with the corresponding coordinate changes on $`D`$. Then
$$
              \rho H_x[D,D]=\Lambda(x):\operatorname{cof}D
                                                                        \tag{5}
$$
a.e., with $`\Lambda`$ locally essentially bounded in the open simplex. Put $`n=v_4/|v_4|`$, $`x=r n+y,\ y\perp n`$. For any nonempty open interval $`I`$ compactly inside $`0<r<|v_4|`$, the compression $`\Lambda_\perp`$ to $`n^\perp`$ satisfies
$$
 \lim_{\epsilon\downarrow0}\operatorname*{ess\,sup}_{r\in I,\ |y|<\epsilon}
        \operatorname{diam}\operatorname{spec}\Lambda_\perp(r n+y)
              \ \ge\ \frac{9\sqrt3}{50\pi}\,\theta .                      \tag{6}
$$
Hence no positive fraction is possible with continuous quadratic coefficients. Even continuity of the averaged coefficients at a single point of the open ray is impossible for $`\theta>0`$.

These obstructions concern extending a proof to small feasible perturbations. They leave (3) open on actual maximizing pairs, and they leave open the zero-fraction bound for the determinant majorant. No tie or uniqueness is proved.

## 2. Area, vertex regularity and pressure

Use Note [J1](J1-Stationary.md) J1–2 and Note [J2](J2-Critical.md) §§5–6. Our global maximizers are invariant under all signed permutations and touch the wall only at the eight axial poles. They are analytic with positive curvature away from those poles. In the positive orthant write $`X=X_M(w)`$ for the maximizing point of the logarithmic expression defining $`F`$. By Note [Q4](Q4-SimplexEntropy.md) §§2–4 and Note [Lat-L1](Lat-L1-LogBlocks.md) §1, $`T=G^{-1/2} U G^{-1/2}`$ has spectrum in a compact subinterval of $`(0,1)`$, and
$$
 \rho=\frac{16}{\Omega(M)}
      \prod_i w_i^{-4/5} X_i^{3/5}\,
        (\det T)^\alpha\det(I-T)^\beta,\qquad
 \frac{\Omega(N)}{\Omega(M)}=\int \rho e^{k j}\Delta_x(D)\,du .            \tag{7}
$$
Indeed $`\sum_i\log X_i=4(F-x\cdot dF)`$. The same convexity argument as in Note [Q4](Q4-SimplexEntropy.md) §4 gives
$$
      \int \rho\{R:\phi''+k(\phi-x\cdot d\phi)\}\,du=b\sum_i\phi(v_i)      \tag{8}
$$
for a Lipschitz $`\phi`$ on the closed simplex, smooth inside, with bounded $`G^{-1/2}\phi''G^{-1/2}`$. Subtract its affine vertex interpolant. Both signs of small multiples can be added to $`F`$ since the two required convexities are preserved by the spectrum bound. The log support and the complementary log support determine a feasible unconditional body by Note [Lat-L1](Lat-L1-LogBlocks.md) §1, with unit axial intercepts. Differentiate (7) by bounded domination under $`\rho\,du`$ and use maximality. The interpolant gives exactly the right side. This also proves feasibility for the stated smooth tests.

For the determinant majorant conjugate $`I+A D,I-B D`$ simultaneously to $`T^{-1}(T+D_*),(I-T)^{-1}(I-T-D_*)`$ with $`D_*=G^{-1/2}D G^{-1/2}`$. The first matrix times the inverse of the second has positive eigenvalues and is diagonalizable. Indeed it is similar to the product of $`(I-T)T^{-1}`$ and $`(T+D_*)(I-T-D_*)^{-1}`$, both positive definite. Apply weighted arithmetic-geometric mean to each eigenvalue and one. Equality forces the two matrices equal, hence $`D=0`$.

For clarity we give details on estimates uniform in direction up to the open edges near a vertex. Work at $`v_4`$, put $`s=e\cdot u,\ y=u/s,\ a=9/2,\ S=\operatorname{diag}(\sqrt{u_i})_{i\le3}`$. By Note [J1](J1-Stationary.md) (4) and the inversion in Note [Q3](Q3-PlaneProjections.md) §§2–3,
$$
 X_i=(s/(a C_M))^{1/a}\sqrt{y_i}\,(1+O_*(s^{1/a}))\ (i\le3),
 \qquad X_4=1+O_*(s).                                                     \tag{9}
$$
Here $`C_M`$ is the inward graph coefficient there. Stars allow any fixed number of $`s\partial_s`$ and angular simplex derivatives. In detail the signed angular variable of Note [Q3](Q3-PlaneProjections.md) is $`\zeta`$ with $`\zeta_i^2=y_i`$. The transverse graph position divided by $`(s/(a C_M))^{1/a}`$ is $`\zeta+O_*(s^{1/a})`$ first in smooth sphere charts. Each component is odd in its own coordinate, so divide by that coordinate using one more derivative. The quotient is even in all the vanishing coordinates. On a chart with one coordinate bounded away from zero, differentiation in the squares of the remaining coordinates uses $`(2\zeta_l)^{-1}\partial_{\zeta_l}`$. Each iteration on even functions costs at most two derivatives by integrating the odd derivative from zero. This proves the asserted estimates up to the sides. The same parity argument on the free charts gives positive analytic extensions of $`X_i/\sqrt{w_i}`$ across free mirrors where the $`i`$-th coordinate vanishes.

Since $`\partial_i F=\log(X_i/X_4)`$, the singular logarithms cancel in $`df`$. Hence $`df=O(1)`$, $`D=O(s^{-7/9})`$ near each vertex and both are bounded on the remaining closed region. Also, writing $`p=(\sqrt{y_i})_{i\le3}`$,
$$
 \begin{split}
 SGS&=I+O(s),\qquad SUS=\tfrac12 I-\tfrac5{18} pp^t+O(s^{2/9}),\\
 S^{-1}R S^{-1}&=r_t I+(r_r-r_t)pp^t+O(s^{2/9}),
 \qquad r_t=6/5,\quad r_r=117/35,\\
 \rho&=\frac{7}{36\pi}\frac{s^{-2}}{\sqrt{y_1 y_2 y_3}}(1+O(s^{2/9})).
 \end{split}                                                            \tag{10}
$$
The Hessian line follows by differentiating (9), and the next line by inversion. For the last line Note [Q3](Q3-PlaneProjections.md) §3 has normalized density $`7/(144\pi)+O(s^{2/9})`$ in $`ds\,d\zeta`$ at each signed pole. Sum the sixteen orthants and use $`d\zeta=dy_1dy_2/(4\sqrt{y_1y_2y_3})`$ on the positive octant and $`du=s^2ds\,dy_1dy_2`$. In particular $`|R|=O(s)`$ and $`G\ge I/s`$ here.

## 3. Radial integration

Use the radial inversion of Note [Lat-L1](Lat-L1-LogBlocks.md) §2, specifically the operation behind (68), with the exponential of the support **difference** in (7). Define
$$
       \phi(x)=L(f_0)-\int_0^1[L(j(tx))-L(f_0)]\,\frac{dt}{t^2}.
$$
It satisfies $`\phi-x\cdot d\phi=L(j)`$. The numerator is $`O(t^2)`$ at zero since $`dj=-D x`$. Moreover
$$
 \phi''-e^{k j}D
   =k\int_0^1 e^{k j(tx)}\{D(tx)[tx,tx]\,D(tx)
                      -(D(tx)tx)(D(tx)tx)^t\}\,dt .                      \tag{11}
$$
Indeed differentiate twice, using $`j''(tx)=-(tD(tx))'`$ with the last prime in $`t`$, and integrate by parts. The right side is bounded off vertex neighborhoods and is $`O(s^{-5/9})`$ near a vertex by integration of $`(s+1-t)^{-14/9}`$. Thus $`\phi`$ has bounded gradient by integrating its Hessian along rays, and meets (8). Replacing $`L`$ by the identity recovers $`f`$ since $`df(0)=0`$ by symmetry. Along each vertex ray this gives $`\int_0^1(j(tv_i)-f_0)\,dt/t^2=f_0`$. Consequently $`-b\sum_i\phi(v_i)=P(f)`$, with the sign by convexity of $`L`$.

The brace at $`z=tx`$ is $`[z]^t(\operatorname{cof}D(z))[z]`$, as is seen on a diagonal matrix. Integrate against $`\rho R`$ and use $`z=tx,\ \lambda=1/t`$. The Jacobian $`t^{-3}`$ combines with $`dt`$ to give $`\lambda\,d\lambda`$ with reversed limits. These changes are absolutely integrable by the preceding estimates for (11), also with absolute values inside, since $`\rho`$ is integrable and $`R=O(s)`$ near the vertices. In particular $`C`$ is integrable, by the same change with a bounded matrix in place of the cofactor. Equations (7)–(8) now give (2).

## 4. Quadratic consequence and the cap test

Permutation averaging preserves the hypotheses. Indeed a permutation acts linearly on $`x`$ by a map of absolute determinant one, Hessians transform by congruence, and the density and determinant ratio respect the change. Thus we assume equivariance throughout. In (1) $`C`$ has the tensor transformation paired with $`\operatorname{cof}D`$, by the cross-product formula or directly by (11).

In F2 the linear coefficient is forced by touching. Write
$$
     \rho J=\rho(1+R:D)+\Lambda:\operatorname{cof}D + d(x)\det D .
$$
The coefficient fields can be taken measurable by extracting polynomial coefficients. The two new coefficients are $`O(\rho)`$. Indeed the domain includes a fixed ball around zero since $`U,G-U\ge c_1 G`$ for a constant $`c_1>0`$, and $`G\ge I`$. Test on small rank-two matrices in each plane with cofactor of either sign and determinant zero. Nonnegativity bounds each quadratic form value of $`\Lambda/\rho`$ on unit vectors. Next test small scalar matrices of either sign. In using signed patterns one can take the two nonzero eigenvalues $`(t,t)`$ and $`(t,-t)`$.

For a smooth test $`f`$, the coefficient of $`\epsilon^2`$ in $`P(\epsilon f)`$ is
$$
       P_2(f)=\frac{kb}2\sum_i\int_0^1
                    \left|\frac{d}{dt} f(tv_i)\right|^2\,dt .
$$
To see this expand $`L`$ in (1). On a ray the constant contribution inside the sum is $`f_0^2`$ after factoring $`kb/2`$, and $`(j-f_0)^2/t^2`$ is the derivative square minus the derivative of $`(f-f_0)^2/t`$. The endpoint cancels $`f_0^2`$. Thus (2)–(3), applied with $`\epsilon f`$, imply
$$
         \int(\Lambda-C):\operatorname{cof}D\,du\le(1-\theta)P_2(f).
                                                                         \tag{12}
$$
All Taylor expansions here for F2 pass under the integral by the bounds just obtained.

Put $`m=e/3`$, $`P_y=\operatorname{diag}(y)-yy^t`$ and $`\Sigma_2=\{y_i>0,\ e\cdot y=1\}`$, with $`dy=dy_1dy_2`$. For $`h`$ smooth on its closure take any smooth extension and put
$$
              \mathcal J(h)=[e]^t h''[e].
$$
This only uses the tangential Hessian. Let $`h>0`$ be permutation-invariant, and $`g=\sqrt h`$. On the cap $`s<1/4`$ use the test
$$
                  f=\chi(s)g(y)\frac{\sin(Ns)}N ,
$$
where $`\chi`$ is smooth and compactly supported in $`0<s<1/4`$. Copy it at the other three vertices by the permutations and extend by zero. This is a smooth permitted test for each $`N`$.

In (12) the cofactor on one cap converges against integrable coefficients, as $`N\to\infty`$, to $`-\chi^2\mathcal J(h)/(4s^2)`$. Indeed for amplitude $`a_*=\chi g`$ the Hessian is
$$
   -N\sin(Ns)a_* ee^t+\cos(Ns)(e\,da_*^t+da_*e^t)+N^{-1}\sin(Ns)a_*'' .
$$
The first term pairs only with the last in the cofactor. Averaging the squared sine and cosine gives $`-[e]^t(a_*^2)''[e]/4`$, with the other contributions tending to zero. On the ray $`s=3(1-t)/4,\ y=m`$, the limit of $`P_2`$ per cap is $`K_0 h(m)\int\chi^2ds/4`$, with
$`K_0=3kb/4=27/25`$. All four contributions are identical. By varying $`\chi`$, for almost every $`s`$ one has
$$
        \int_{\Sigma_2}\Lambda:\mathcal J(h)\,dy
         \ \ge\ \int_{\Sigma_2} C:\mathcal J(h)\,dy-(1-\theta)K_0 h(m).
                                                                         \tag{13}
$$
The fields inside are evaluated at $`x=sy-c`$.

## 5. The two sides of (13)

Let $`Y`$ here denote a random point of $`\Sigma_2`$ with density $`(2\pi\sqrt{y_1y_2y_3})^{-1}`$, given by squaring the coordinates on the uniform two-sphere. Put
$$
             \varphi(l)=\mathbb E h(m+l(Y-m)).
$$
Integration by parts gives
$$
 \mathbb E\, P_Y:h''(m+l(Y-m))=\frac{3}{2l}\varphi'(l),\qquad 0<l\le1.     \tag{14}
$$
Indeed in $`y_1,y_2`$ the divergence of the corresponding block of $`P_y`$ times the density is $`-3(y-m)/2`$ in those two components times the density. The boundary flux vanishes, as seen by truncating the three coordinates below by a common small number. Each normal row has the corresponding small coordinate as a factor and the other inverse square roots are integrable along the side.

For the $`C`$ integral change variables in (1). When $`x=sy-c`$, write $`c+\lambda x=slY`$, so that
$`\lambda=(3/4-sl)/(3/4-s)`$ and $`y=m+(l/\lambda)(Y-m)`$. In the double integral the new range is $`0<l<1,\ Y\in\Sigma_2`$, with angular Jacobian $`(l/\lambda)^2`$ and $`|d\lambda|=s\,dl/(3/4-s)`$. Use (10) at $`slY`$. The limit of $`[x]\mathcal J(h)[x]^t`$ in these variables is $`(9/16)\Pi h''(m+l(Y-m))\Pi`$, where $`\Pi`$ projects onto $`e^\perp`$. The integrand including Jacobians is bounded by a constant times $`l/\sqrt{Y_1Y_2Y_3}`$ for small $`s`$. Thus
$$
 \begin{split}
 \lim_{s\downarrow0}\int C:\mathcal J(h)\,dy
    &=\frac{3k}{4}\frac7{18}\int_0^1
             l\left\{ r_t\frac3{2l}\varphi'(l)+r_r\varphi''(l)\right\}dl\\
    &=K_0(h(m)-\mathbb E h(Y))+\frac{117}{50}\varphi'(1).
 \end{split}                                                            \tag{15}
$$
Here $`R/(sl)`$ tends to $`r_t P_Y+r_r YY^t`$ and (14) gives the first term. This computation uses the full pressure including the masses at all four vertices.

Now assume $`h`$ is concave. Test domination of $`\Delta`$ in F2 with $`D=S^{-1} D_* S^{-1}`$ and put
$$
                 \widehat\Lambda=\frac{S\Lambda S}{\rho\,u_1u_2u_3}.
$$
Thus the quadratic term in $`J`$ is $`\widehat\Lambda:\operatorname{cof}D_*`$. For any unit $`\ell\perp p`$, complete $`p,\ell`$ by a perpendicular unit vector $`q`$ and choose
$$
         D_*=-(1-\delta)\big(\tfrac29 pp^t+\tfrac12 qq^t\big)
$$
with $`0<\delta<1`$. This is admissible uniformly in direction for small enough $`s`$ by (10). Since $`\det D_*=0`$, use $`J\ge0`$, then let $`\delta`$ decrease to zero, to obtain uniformly
$$
     \ell^t\widehat\Lambda\ell
       \ge 9\big(\tfrac29 r_r+\tfrac12 r_t-1\big)-o(1)
       =108/35-o(1).                                                      \tag{16}
$$
This test is in the pointwise majorization hypothesis. The small variations used in (12)–(13) need only be feasible for sufficiently small factors depending on the test.

For $`z\perp e`$ one has $`S^{-1}z\perp p`$. Since $`\mathcal J(h)\le0`$ with range in $`e^\perp`$, (16) gives an upper bound upon contraction. Use
$$
         (u_1u_2u_3)[e]S^{-2}[e]^t=s^2 P_y .
$$
By (10), (14) and (16),
$$
 \limsup_{s\downarrow0}\int\Lambda:\mathcal J(h)\,dy
       \le \frac{108}{35}\frac7{18}\mathbb E[P_Y:h''(Y)]
       =\frac95\,\varphi'(1)                                             \tag{17}
$$
along the full-measure set of good slices. Equations (13), (15) and (17) imply
$$
              \theta h(m)\le \mathbb E h(Y)-\tfrac12\varphi'(1).          \tag{18}
$$

Approximate $`h(y)=3\min_i y_i`$ by the smooth positive concave functions
$`-a^{-1}\log(\sum_i\exp(-3a y_i)/3)`$ with $`a\to\infty`$. Gradients are bounded and converge away from ties, so $`\varphi'(1)`$ tends to $`\mathbb E h(Y)-1`$. For completeness sort the absolute coordinates on the two-sphere and use the smallest one $`z\ge0`$, with angle $`\psi\in[0,\pi/4]`$ between the larger pair and the first axis in their plane. Area is $`dz\,d\psi`$ up to $`z=\sin\psi/\sqrt{1+\sin^2\psi}`$, and the chamber area is $`\pi/12`$. Hence
$$
  \mathbb E h(Y)=\frac{12}{\pi}\int_0^{\pi/4}
            \frac{\sin^3\psi}{(1+\sin^2\psi)^{3/2}}\,d\psi
            =1-\frac6\pi(1-1/\sqrt3)
$$
by substituting $`\cos\psi`$. This proves (4).

## 6. General quadratic coefficients

Assume the hypotheses of F3. Use tests supported compactly inside the simplex. By Fatou on $`e^{k\epsilon j}(J(x,\epsilon D)-\Delta_x(\epsilon D))/\epsilon^2\ge0`$, (7) and (3) give
$$
  \int\rho\{H_x[D,D]+k j R:D+\tfrac12 k^2 j^2\}\,du\le-\theta P_2(f).       \tag{19}
$$
Indeed the linear term in (7) vanishes by (8) and the smooth determinant terms for each fixed test have integrable second-order expansions. Here and in F2 the condition on $`J`$ can equivalently be imposed on a fixed Borel set of full measure in the base variable. The form $`H_x`$ is bounded below by the quadratic Taylor form of $`\Delta_x`$, a smooth field inside. On a ball compact in an open chamber of strictly ordered coordinates with disjoint permuted copies, (19) implies integrability of the coefficients on smaller balls. To see it realize a basis of symmetric Hessians by cut-off quadratic polynomials on the ball and their copies. The nonnegative difference of the quadratic forms is integrable on these basis elements, which bounds all its entries by polarization and positivity.

In such a ball take $`f=\chi(x)\sin(N z\cdot x)/N^2`$ and its copies for a smooth compact cutoff. Passing to the limit in (19) and using the rank-one sign yields $`H_x[zz^t,zz^t]=0`$ a.e. Take countably many balls and a dense set of $`z`$. The discarded mirrors have measure zero. A quadratic form in the six symmetric entries vanishing on all $`zz^t`$ is a linear combination of the six cofactor entries. Indeed restriction onto homogeneous quartics in three variables is surjective by pairing factors in each monomial, so the kernel has dimension $`21-15=6`$. The six cofactor entries belong to it and are independent by testing rank-two matrices with arbitrary kernel direction. This proves (5). The local smooth lower bound for $`H_x`$ and the two rank-two patterns of §4 bound $`\Lambda`$ essentially on every compact subset of the interior, now also across the mirrors.

Take a tube over $`I`$ with the coordinates of F3. Fix a nonzero smooth $`\chi`$ compactly supported in $`I`$. Use
$$
     f=\chi(r)\frac{\sin(Nr)}N g_\epsilon(y),\qquad
     g_\epsilon(y)=\psi\left(\frac{\log(|y|/\epsilon^2)}{\log(1/\epsilon)}\right),
$$
with smooth nonincreasing $`\psi`$ equal to one up to zero and zero from one onwards. Extend by constancy at $`y=0`$. The tube test respects the stabilizer of the ray. Copy to the other three disjoint tubes by permutations. With $`\epsilon`$ fixed let $`N\to\infty`$. By the same cofactor calculation as in §4, the first term in (19) per tube tends to
$$
      -\tfrac14\int\chi(r)^2\, (J_2^t\Lambda_\perp J_2):D_y^2(g_\epsilon^2)\,dy\,dr
$$
where $`J_2`$ is a quarter turn on $`n^\perp`$. The other two terms are $`O(\int(f^2+|df|^2)\,du)`$ after integration, since coefficients are smooth on these compact tubes. For the gradient times Hessian use
$`2f_l f_{ij}=(f_l f_i)_j+(f_l f_j)_i-(f_i f_j)_l`$.
Thus the limsup of their absolute contributions is $`O(\int g_\epsilon^2\,dy)`$, tending to zero. On the right $`P_2`$ per ray tends to $`kb|v_4|\int\chi^2 dr/4`$. It follows that
$$
    \theta kb|v_4|\int\chi^2dr
      \le\liminf_{\epsilon\downarrow0}\int\chi^2
                      (J_2^t\Lambda_\perp J_2):D_y^2(g_\epsilon^2)\,dy\,dr . \tag{20}
$$
With $`a=\log(1/\epsilon)`$, the two radial and tangential eigenvalues of the Hessian on the annulus are
$`-(\psi^2)'/(a|y|^2)`$ and its opposite, up to $`O(1/(a^2|y|^2))`$. The first leading eigenvalue is nonnegative with integral $`2\pi`$, and the error has integral norm $`O(1/a)`$. Bounding the difference of the two directional coefficients by the spectral diameter proves (6) since $`|v_4|=\sqrt3/4`$. An equivariant continuous value on the ray is scalar in compression by permutations of the first three coordinates. Shrinking $`I`$ gives the final assertion.

## 7. Inputs and scope

* Note [J1](J1-Stationary.md), J1–2 and (4). Global maximizers are among the stationary bodies.
* Note [J2](J2-Critical.md), §§5–6. Stationary coverage on the fixed wall.
* Note [Lat-L1](Lat-L1-LogBlocks.md), §§1–2 (66)–(68). Log supports, Jacobians and radial inversion method. We do not assume rank restriction (64).
* Note [Q3](Q3-PlaneProjections.md), §§2–3. Signed reciprocal square roots and density at a pole.
* Note [Q4](Q4-SimplexEntropy.md), §§2–4 (2). Area ratio, spectrum bounds and pressure.

All computations use $`du`$, including (6). In particular (4) uses pointwise domination on the entire admissible matrix interval, even though its integrated premise is tested only on small changes. Neither obstruction asserts an area increase by a feasible competitor.

# Note K1. Contact expansions and finite tests in one projection for cubes and simplices

## 1. Statements

Let $`K`$ be a cube or a regular simplex centered at zero with inradius one, $`d=m+1\ge4`$, and $`\mathcal M`$ the entire family maximizing generalized affine surface area among compact convex subsets of $`K`$. Fix a facet normal $`n`$, and write $`h_M`$ for the degree-one support of $`M`$, $`u_M`$ for its inward graph height at that contact, so $`(1-u_M(x))n+x`$ is on the boundary for small $`x\in n^\perp`$. Define
$$
 a=m^2/2,\quad p=a/2,\quad b=a-1,\quad
 R_j=p^2+bj(j-2),\quad \delta_j=\sqrt{R_j}-p,\quad \lambda_j=a+\delta_j .
$$
Use $`j\ge3`$ for positive increments. Set $`j_*=4`$ for a cube with $`m\ge4`$, $`j_*=3`$ otherwise. Let $`\mathcal D`$ consist of all nonempty finite sums of $`\delta_j`$ with $`j\ge j_*`$, allowing repetitions. This set is locally finite. The group fixing $`n`$ acts by signed permutations on $`n^\perp`$ for the cube and by the standard $`S_{m+1}`$ action on the sum-zero space of dimension $`m`$ for the simplex.

Let $`V\subset n^\perp`$ be a coordinate mirror for the cube, or a transposition mirror for the simplex, so $`\dim V=m-1`$. Measuring support in $`\mathbb R n+V`$ uses only one hyperplane projection. All constants may depend on the fixed wall and choices. Write $`D=d_H(M,N)`$, and let $`C,K_0>0`$ be the common graph and support coefficients in Note [H1](H1-ContactAll.md).

**K1.** There are expansions to every order, for $`\theta\in\mathbb S^{m-1}`$, $`T>0`$ outside $`\mathcal D`$,
$$
\begin{split}
 r^{-a}u_M(r\theta)&=C+
 \sum_{\delta\in\mathcal D,\ \delta<T} r^\delta U_{\delta,M}(\theta,\log r)
                      +O_*(r^T),\\
 r^{-a}(h_M(n+r^b\theta)-1)&=K_0+
 \sum_{\delta\in\mathcal D,\ \delta<T} r^\delta V_{\delta,M}(\theta,\log r)
                      +O_*(r^T).                                      \tag{1}
\end{split}
$$
The coefficients are polynomials in the log variable and spherical polynomials in $`\theta`$, invariant under the stabilizer, with degree bounds for each $`T`$. The error bound holds with any fixed number of $`r\partial_r`$ and angular derivatives. All coefficients are uniformly bounded and Lipschitz in the body in any fixed norms. The remainders for $`M,N`$ differ by $`O_*(D r^T)`$.

**K2.** For $`M\ne N`$ a first graph disagreement at this contact always exists. It has the form
$$
    u_M(r\theta)-u_N(r\theta)
       =r^{\lambda_j}Y(\theta)+O_*(r^{\lambda_j+\epsilon}),\qquad
                  Y=Y_j+Y_{j-m}\ne0,                                 \tag{2}
$$
where $`j\ge j_*`$, $`\epsilon>0`$, and each $`Y_l`$ is an invariant spherical harmonic of degree $`l`$, taken to be zero for negative $`l`$. The support difference at $`n+s\theta`$ has first term
$$
                       -(s/(a C))^{\lambda_j/b}Y(\theta)               \tag{3}
$$
with a strictly larger power in the remainder. The restriction of $`Y`$ to $`V`$ is nonzero. Unless $`j=m`$ the full $`Y`$ has mean zero and both signs. The index $`j`$ ranges over a finite set for this wall.

**K3.** For some finite $`T`$, either list of coefficients through order $`T`$ in (1), restricted to the unit sphere of $`V`$, embeds $`\mathcal M`$ bi-Lipschitzly in a finite-dimensional real vector space. For any nonempty relatively open $`W\subset V\setminus\{0\}`$ there are a finite nonempty list $`w_i\in W`$ and $`c,c',B>0`$ such that at every sufficiently small $`s>0`$
$$
     c s^B D\ \le\ \max_i |h_M(n+s w_i)-h_N(n+s w_i)|
                        \ \le\ c' s^{\lambda_{j_*}/b} D .              \tag{4}
$$
The list can be taken from any given dense subset of $`W`$. On the full punctured chart,
$$
      |\partial_y^k(h_M-h_N)(n+y)|\le C_k D |y|^{\lambda_{j_*}/b-k}
                              \qquad(k=0,1,\ldots).                   \tag{5}
$$

**K4.** Choose any orthonormal basis $`e_1,\ldots,e_{m-1}`$ of $`V`$ and any positive reals $`\gamma_2,\ldots,\gamma_{m-1}`$ linearly independent over the rationals. Put
$$
 \theta_k=\frac{e_1+\sum_{i=2}^{m-1} k^{-\gamma_i} e_i}
                {|e_1+\sum_{i=2}^{m-1} k^{-\gamma_i} e_i|},
 \qquad z_k=n+e^{-k}\theta_k .
$$
Each distinct pair has eventually constant nonzero sign of $`h_M(z_k)-h_N(z_k)`$. Every infinite subsequence contains a finite list on which the support vector embeds $`\mathcal M`$ bi-Lipschitzly. There is no uniform starting index asserted for the sign.

These results do not give uniqueness or an effective cutoff. The proof extends the calculations of Note [D1](D1-Difference.md) and F1 beyond their four-dimensional cube scope. Two issues are a possible mixture of two harmonic degrees at the first discrepancy and the dependence of all higher coefficients on the body across the diagonal $`M=N`$.

## 2. Input and limiting polynomial

Note [C1](C1-Contacts.md), G1a (G2 by the direct route) and H1 give compactness, symmetry of every maximizer, positive curvature and analyticity off the facet contacts, uniform smooth convergence on normalized contact annuli to $`C|x|^a`$, and the common nonzero graph pressure H1 (3). On compact free patches the graphs converge smoothly when bodies converge in $`\mathcal M`$. In fact on fixed smaller graph domains near a point of the smooth positively curved limit, convexity gives convergence of endpoints and gradients. Slopes and values are bounded on buffered interior domains. For each fixed separation, positive tangent-plane gaps have a common lower bound there by the positive bound of the limit and the finitely many initial cases. Thus the interior estimate of Trudinger–Wang, The affine Plateau problem, Theorem 4.2, for smooth locally uniformly convex solutions with this common modulus, gives bounded interior $`C^{4,\alpha}`$ norms. The smooth positive limiting Hessian gives uniform ellipticity on smaller sets and bootstrapping gives all orders, as in D1 §2. Here and below a fixed graph comparison is made on a smaller patch with a bounded outer collar.

Write $`\beta=1/(m+2)`$, $`A=D^2u`$, $`F=(\det A)^\beta`$. The graph satisfies $`\partial_i\partial_j(F A^{-1})^{ij}=0`$ away from zero. The model $`u_0=C r^a`$ solves this equation and has the same pressure, by the annular limit and scaling. Its pressure varies as $`C^{m\beta-1}`$, with nonzero derivative. For $`\phi=u-v`$ between any such graphs or the model, D1 (6)–(7) hold with this $`\beta`$. More explicitly the weak form on $`\phi`$ and a test $`\psi`$ uses the average along the segment of Hessians of the matrix pairing
$$
  F\{\operatorname{tr}(A^{-1}D^2\phi A^{-1}D^2\psi)
       -\beta\operatorname{tr}(A^{-1}D^2\phi)
                    \operatorname{tr}(A^{-1}D^2\psi)\}.              \tag{6}
$$
Its integral vanishes for compactly supported free tests and for radial cutoffs equal to one near zero. The pairing is positive definite on equal Hessians since $`m\beta<1`$. On fixed smooth patches and normalized annuli with common positive Hessian bounds it gives a uniformly strongly elliptic fourth-order equation, with coefficients bounded in every order.

Set $`t=-\log r`$, $`\phi=r^p z`$ and use this substitution also for the test. The pairing at the model now has constant radial weight in $`dt\,d\theta`$, since $`m+(a-2)(m\beta-2)+2(p-2)=0`$. Set $`c=1/b`$. The Hessian of $`r^\lambda Y_l`$ after removing $`r^{\lambda-2}`$ has entries $`\lambda(\lambda-1)Y_l,(\lambda-1)\nabla Y_l,\nabla^2 Y_l+\lambda Y_l I`$ in radial, mixed and angular blocks. The inverse of the model Hessian in (6) after a scalar factor is $`\operatorname{diag}(c,I)`$. For $`L=l(l+m-2),\ \nu=a-\lambda,\ T_x=cx(x-1)+(m-1)x-L`$, the integrated symbol at a unit harmonic, after a positive factor is removed, is therefore
$$
\begin{split}
 &[c^2\lambda(\lambda-1)\nu(\nu-1)+2c(\lambda-1)(\nu-1)L\\
 &\qquad +L(L-m+2)-(\lambda+\nu)L+(m-1)\lambda\nu
                 -\beta T_\lambda T_\nu]/[c^2(1-\beta)]\\
 &=((\lambda-p)^2-R_l)((\lambda-p)^2-R_{l+m})\\
 &=((\lambda-p)^2-A_L)^2-B_L,\qquad
 A_L=b L+p^2+bm(m-2)/2,\quad B_L=(bm/2)^2(4L+(m-2)^2).               \tag{7}
\end{split}
$$
The angular Hessian pairing uses $`\operatorname{Ric}=(m-2)I`$ on the unit sphere, and the adjoint pairs $`\lambda`$ with $`\nu`$ because the cylinder exponents sum to zero. The factorization follows by expansion. Hence the normalized model operator on $`z`$ is
$$
             P_0=(\partial_t^2-A_{-\Delta})^2-B_{-\Delta}.
$$
In each degree all four roots $`\pm\sqrt{R_l},\pm\sqrt{R_{l+m}}`$ for the cylinder rates are distinct and nonzero. Indeed $`R_1=(p-1)^2>0`$ is the smallest, and $`R_{l+m}-R_l=bm(2l+m-2)>0`$. The invariant sector excludes $`l=1,2`$, since each stabilizer has no fixed vectors and only scalar invariant quadratic forms. For the simplex, extend an invariant form by zero on the constant vector and use the equal diagonal and equal off-diagonal entries under permutations. Cube invariance also excludes odd degrees. Thus among invariant physical powers $`\lambda\ge a`$ the sole neutral mode $`\lambda=a`$ is radial, and all larger powers lie in $`\{\lambda_j:j\ge j_*\}`$. In particular $`\delta_3>1`$ since $`R_3-(p+1)^2=m^2-4>0`$.

## 3. Uniform start and extraction with remainders

In $`t=-\log r`$, set $`q_M(t,\theta)=r^{-a}u_M(r\theta)-C`$. We write $`O_{\mathrm{Lip},*}`$ for bounds in all fixed cylinder derivative orders both uniformly and for the pair difference divided by $`D`$. We first prove
$$
                            q_M=O_{\mathrm{Lip},*}(e^{-t}).           \tag{8}
$$
By H1, $`q_M=o_*(1)`$ uniformly. For $`0<\gamma<\delta_3`$ the bound $`O_*(e^{-\gamma t})`$ holds uniformly for the individual functions. Otherwise choose bodies and record times $`t_i`$ on a fixed tail for which $`e^{\gamma t_i}\|q_{M_i}(t_i)\|_\infty\to\infty`$, taking each record as the maximum up to that time. Advance each to a point of maximum of the remaining unweighted norm. This preserves the record since the unweighted norm there dominates all intervening values and is at least the previous value. The times tend to infinity. Translating each such point to zero and dividing by its unweighted norm gives a bound $`e^{-\gamma s}`$ at negative translated times $`s`$ and 1 at positive times. On each fixed strip the equations (6) for the differences from the model, normalized now by $`r^a`$, have smoothly convergent coefficients and uniform ellipticity. Ordinary interior elliptic estimates and extraction give a nonzero entire limit with these bounds. In each harmonic, only $`a\le\lambda\le a+\gamma`$ in (7) survives both ends. This leaves only the constant multiple of the model in graph variables. Testing (6) on a fixed annular transition of a radial cutoff equal to one near zero passes to this limit by the common pressure, rescaling the cutoff in the original equation. It excludes that multiple by the nonzero derivative of the model pressure. This proves the claimed bound in value, hence in all derivatives by the same estimates.

The graph differences on a fixed smaller domain are bounded by a constant times $`D`$ by the Hausdorff comparison and common Lipschitz bounds on a buffered domain. Indeed move a point on one lower graph to within $`D`$ on the other body, then use the horizontal Lipschitz bound, and reverse the roles. Large $`D`$ requires only bounded graphs. If (8) failed for differences in value, maximize $`e^t\|q_M-q_N\|_\infty/D`$ on the tail for a sequence with unbounded maxima. Each maximum is attained by the preceding estimate with $`\gamma>1`$, and its time tends to infinity by the fixed-domain bound. Translation and division by the unweighted difference norm gives a nonzero model limit bounded by $`e^{-s}`$ on the entire cylinder. This requires $`\lambda=a+1`$, excluded by (7) in the invariant sector. Interior estimates again give derivative bounds. This proves (8).

For a general graph, the equation in the $`q`$ variables near zero takes the form
$$
 \mathcal P q=\mathcal N(q),\qquad
 \mathcal P=e^{pt}P_0e^{-pt},                                          \tag{9}
$$
where the right side is a smooth analytic function of the finite jet of $`q`$ through order four, vanishing to order at least two at the zero jet. More explicitly $`r^{2-a}D^2u`$ is the model matrix plus the operator of radial and angular Hessian blocks of §2 on $`q`$, replacing $`\lambda`$ by $`a-\partial_t`$. The matrix inverse and determinant power are analytic near the model, uniformly on the sphere. The two outer derivatives on $`r^{2-m}F(\widehat A)\widehat A^{-1}`$, $`\widehat A=r^{2-a}D^2u`$, remove a further factor $`r^2`$. Multiplying by $`r^m`$ and dividing by the nonzero constant normalizing the linearization gives (9). All Taylor terms take spherical polynomials with polynomial dependence in $`t`$ to such polynomials after their exponential factors are removed. Indeed the unit radial vector, tangential projection and the inverse of the model matrix are polynomial in the ambient unit vector, and spherical differentiation of ambient polynomial tensor fields followed by projection has the same property.

We prove the first expansion in (1) by increasing the remainder order $`\sigma`$, starting with $`\sigma=1`$. Suppose the expansion has remainder $`w_M=O_{\mathrm{Lip},*}(e^{-\sigma t})`$, $`\sigma\notin\mathcal D`$. Take $`\sigma<\tau<\sigma+1`$ also outside $`\mathcal D`$. Subtracting the previous terms from (9) gives
$$
              \mathcal P w_M=
       \sum_{\sigma<\delta<\tau} e^{-\delta t}P_{\delta,M}(\theta,t)
                         +O_{\mathrm{Lip},*}(e^{-\tau t}),            \tag{10}
$$
where the sum uses $`\mathcal D`$. The right side in fact has a remainder of strictly better order than $`\tau`$. To see this, replacing $`q`$ in $`\mathcal N`$ by the previous finite expansion costs $`O_{\mathrm{Lip},*}(e^{-(\sigma+1)t})`$ by (8), the quadratic vanishing and the product rule for differences. Taylor expansion to sufficiently high finite degree has smaller error, also in all derivative and difference estimates on the tail. Group terms by exponential rate. Every forced rate is a sum, every earlier term from $`\mathcal P`$ keeps its rate, and the terms of order below $`\sigma`$ must cancel exactly by the bound on $`\mathcal P w_M`$. The finite coefficients in (10) are Lipschitz with common fixed degree bounds. These arguments can use a smaller tail for each $`\tau`$.

For each finite harmonic on the right, solve the polynomial equation at that exponential by a polynomial times the same exponential. In fact (7) gives four first-order factors. On polynomials an operator $`\partial_t+c'`$ is invertible when $`c'\ne0`$, and for $`c'=0`$ choose integration with zero constant. This works also at resonance. Subtract these particular terms, leaving an $`O_{\mathrm{Lip},*}(e^{-\sigma t})`$ function with forcing of order better than $`\tau`$. Multiply it by a fixed cutoff to zero at the left end. On the full cylinder invert $`\mathcal P`$ on the new forcing with weight $`e^{\tau t}`$. In each harmonic its factors are $`\partial_t+\rho`$ with $`\rho=\pm\sqrt{R_l}-p,\pm\sqrt{R_{l+m}}-p`$. The inverse on that weighted space integrates from the left for $`\rho>\tau`$, from the right for $`\rho<\tau`$, with bound $`1/|\rho-\tau|`$. Only invariant harmonics are needed. All positive rates there lie in $`\mathcal D`$, and the rates tend to infinity in absolute value, so these bounds are uniform at the chosen weight. Weighted angular and time derivatives of the data are bounded, also for differences divided by $`D`$. Applying powers of the spherical Laplacian gives rapid decay of the harmonic coefficients including each fixed number of time derivatives. The inverses preserve these estimates and summation by sphere Sobolev embedding gives an $`O_{\mathrm{Lip},*}(e^{-\tau t})`$ solution.

The cutoff function times the unknown minus this inverse is homogeneous for $`\mathcal P`$ on the full cylinder. The two end bounds leave only pure exponentials with $`\sigma<\rho<\tau`$, hence finitely many harmonics. Their coefficients are Lipschitz by extracting them in this fixed finite-dimensional space on a compact strip. This proves the step. One can advance without bound avoiding the locally finite set, and truncate for any smaller requested order. Coefficients are consistent by independence of powers and polynomials. In particular at the smallest possible rate $`\delta_{j_*}`$ there are no logs, since there is no forcing there.

For the support, maximize $`\theta\cdot y-r^{-a}u_M(ry)`$ in $`y`$. By H1 and strict convexity the maximizer lies on a fixed annulus for small $`r`$, tends smoothly in $`\theta`$ to $`y_0=(aC)^{-1/b}\theta`$, and is unique. The original support is obtained by this local maximization by the singleton contact and compactness. Substitution of $`y`$ on the annulus into the graph expansion is valid with the same derivative and difference bounds, using $`r|y|`$ and $`\log r+\log|y|`$. Solve the gradient equation at $`y_0`$ successively in the finitely many rates below $`T`$. The coefficient multiplying each new unknown is the model Hessian at $`y_0`$, with inverse a constant times $`I+(b^{-1}-1)\theta\otimes\theta`$. Taylor expansions therefore give spherical polynomial and log-polynomial coefficients with the stated Lipschitz bounds, and a residual $`O_{\mathrm{Lip},*}(r^T)`$. To justify comparison with the actual solution, it is uniformly Lipschitz in the body in all scaled derivatives. For values this follows by uniform invertibility near $`y_0`$ and the difference estimate for the gradient equation, and for derivatives by implicit differentiation. The residual equals the averaged Hessian times the displacement from the exact solution, up to sign. This averaged Hessian and its inverse have uniformly bounded Lipschitz norms in each derivative order, giving the remainder estimate for the displacement itself. Substitution into the maximum proves the second expansion and finishes K1. It also proves (5) with no log at the smallest possible rate, by passing from annular derivatives to unscaled derivatives with $`s=r^b`$.

## 4. Limits of normalized differences and exclusion of infinite order

Consider any sequence of distinct pairs, allowing a fixed pair. Extract convergent underlying bodies in $`\mathcal M`$. By (5) with $`\lambda_{j_*}/b>1`$ and interior estimates on free patches, the functions $`f=(h_M-h_N)/D`$ have a uniformly convergent subsequence on the sphere and smooth convergence on the free part. For the latter assertion, if the limiting bodies are distinct use the separate bounds. If the limiting body is common, work on a fixed buffered graph patch of that body. Use the fixed-domain bound on the normalized graph differences followed by (6) and interior estimates, then pass to supports by inverse gradients. Specifically the normalized support difference is minus the integral of the normalized graph difference at the inverse gradients of the segment of graphs over the segment parameter. This follows by differentiation of the Legendre maximum. At a common limit it is minus the limiting graph difference evaluated at the single limiting inverse gradient.

In both cases the limiting $`f`$ has sup norm one by the support formula for Hausdorff distance. It is analytic off the finitely many contacts. For a common limit the graph difference in the limit solves the exact elliptic linearization at the analytic base graph by (6), so this follows from analytic elliptic regularity as in Note [F1](F1-Finite.md) §4. Thus $`f`$ cannot vanish on any open free patch by connectedness. At the chosen contact, the limit of $`v=(u_M-u_N)/D`$ cannot vanish on a tail. For distinct limiting bodies this would force local agreement of their supports. For a common limit use the Legendre formula just given.

By a diagonal subsequence the normalized coefficient differences in (1) converge in every fixed finite list. They are bounded by K1. The limiting functions have the resulting expansions with the same remainder bounds by passage on each fixed strip. We show the limiting graph expansion has a first nonzero term. Otherwise $`z=r^{-p}v`$ for the limit decays faster than every exponential with all cylinder derivatives. This is impossible by the D1 §§5–6 energy argument. We give its dimension-dependent details and estimates here.

In the distinct case (6) gives an equation with an averaged Hessian pairing, and in the common case the exact linearized pairing. In cylinder variables their coefficients approach those of $`P_0`$ at rate $`O_*(e^{-t})`$ by (8). Replace the matrix map in (6) by that at the midpoint. The omitted map is a smooth coefficient times two factors of the difference of the dimensionless Hessians. Before the two outer derivatives it is applied to the cylinder Hessian block of $`z`$, so the error is cubic in this block up to scalar powers of $`r`$ and the constant $`D`$ of the fixed distinct limiting pair. After at most two outer derivatives one block is undifferentiated. Keep it as an operator of order two on $`z`$. The other two carry the factors $`r^{-p}`$ restoring dimensionless Hessian differences and are $`O_*(e^{-t})`$, also when differentiated. The argument for the exact linearization has no midpoint error. Thus $`Pz=E_2 z`$, with $`P`$ the normalized self-adjoint midpoint operator and $`E_k`$ denoting any operator of order at most $`k`$ with coefficients $`O_*(e^{-t})`$. The limits of the pairs used here are already taken, so constants need not be uniform in a distinct pair.

The leading symbol of $`P`$ is a square of a positive definite quadratic with coefficients $`c^{ij}`$ approaching $`\operatorname{diag}(1,bI)`$ in orthonormal cylinder frames. Indeed (6) on a rank-one Hessian gives a positive scalar times the square of the inverse-Hessian quadratic form. Write
$$
  L_*=\operatorname{div}(c\,d\,\cdot)-A_0,\qquad A_0=p^2+bm(m-2)/2 .
$$
Then $`P-L_*^2`$ has order at most two by self-adjointness, and limit $`-B_{-\Delta}`$ by (7). Change angular coordinates following the flow of $`c^{t\alpha}/c^{tt}`$ with identity terminal condition at infinity as in D1 §5. The vector field is $`O_*(e^{-t})`$, so the tail integral equation and its derivatives give a diffeomorphism differing from identity by $`O_*(e^{-t})`$. Its inverse coordinates satisfy the transport equation killing the mixed leading terms. Dividing the transformed $`L_*`$ by its time coefficient $`1+O_*(e^{-t})`$ gives
$$
   L=\partial_t^2-\mathcal A(t)+E_1,\qquad
   \mathcal A(t)=\nabla^*(b_t\nabla)+A_0,\qquad b_t=bI+O_*(e^{-t}),
$$
with $`b_t`$ symmetric, where the round connection and measure are used. With $`Z=Lz`$ we have
$$
                    LZ=B_{-\Delta}z+E_2 z+E_1 Z .
$$
Indeed the commutator with the time coefficient has order one and decays. Set
$$
   \mathcal D_1 z=(bm\,d_\theta z,\ bm(m-2)z/2),\qquad Y=(\mathcal D_1z,Z).
$$
Here $`\mathcal D_1^*\mathcal D_1=B_{-\Delta}`$. Let $`\mathcal A_U(t)`$ be the same as $`\mathcal A(t)`$ on a one-form and a scalar, with $`b(m-2)I`$ added on the one-form. At the limit the resulting operator intertwines $`\mathcal D_1`$ and $`\mathcal A(\infty)`$ by the Ricci identity. Hence
$$
 Y''=\mathcal C(t)Y+E,\quad
 \mathcal C(t)=
 \begin{pmatrix}\mathcal A_U(t)&\mathcal D_1\\
                 \mathcal D_1^*&\mathcal A(t)\end{pmatrix},
 \qquad \|E\|_2\le C_1e^{-t}(\|Y'\|_2+\|Y\|_{H^1}).                    \tag{11}
$$
The commutation error in the first row is of order at most two on $`z`$, since the top derivatives commute. The scalar component $`bm(m-2)z/2`$ is nonzero as an operator. Thus $`Y,Y',\nabla Y`$ control all required derivatives of $`z`$ through order two, using $`Lz=Z`$ for $`z_{tt}`$.

On each harmonic of eigenvalue $`L'`$, the diagonal entries at infinity on the paired scalar mode and its normalized image under $`\mathcal D_1`$ are $`A_{L'}`$ and the coupling is $`\sqrt{B_{L'}}`$. Their ratio is strictly below one by (7), since $`A_{L'}-\sqrt{B_{L'}}=R_l>0`$. Its supremum on the discrete spectrum is below one by decay at infinity. The orthogonal complement in the first block has no coupling. Therefore $`\langle\mathcal C(t)Y,Y\rangle\asymp\|Y\|_{H^1}^2`$ for large $`t`$, and $`|\langle\mathcal C'(t)Y,Y\rangle|\le C_2 e^{-t}\|Y\|_{H^1}^2`$.

For completeness put $`H=\|Y\|_2^2,\ J=-\langle Y,Y'\rangle,\ K=\|Y'\|_2^2-\langle\mathcal C Y,Y\rangle`$ and $`I=\int_t^\infty(\|Y'\|_2^2+\langle\mathcal C Y,Y\rangle)\,ds`$. Integration of (11) gives $`J=(1+O(e^{-t}))I,\ |K|\le C_3 e^{-t}I`$, by differentiating $`J,K`$ and using the hypothesized decay. Any $`H=0`$ on this tail implies $`I=0`$, already impossible. Thus $`N=J/H\ge0`$, and
$$
      N'=-2\|Y'+NY\|_2^2/H+(K-\langle Y,E\rangle)/H
                      \le C_4 e^{-t}(1+N).
$$
For the bound use $`\|Y\|_{H^1}\le C_5(\|Y'\|_2+\sqrt{e^{-t}J})`$ and absorb $`e^{-t}\|Y'+NY\|_2/\sqrt H`$ by the negative square. It follows that $`N`$ is bounded above, contradicting superexponential decay by $`H'/H=-2N`$. This proves existence of a first discrepancy for every limit.

At this first order the graph coefficient solves the homogeneous limiting equation (7). Indeed the coefficient perturbations for (6) are $`O_*(r)`$, so applying the model operator to the first exponential times its polynomial must give zero at that order. Distinct roots within each harmonic exclude logs. From (7), with $`R_j`$ strictly increasing for $`j\ge2`$ and $`R_0=R_2`$, the only possible degrees are $`j,j-m`$ at the positive increment $`\delta_j`$. The gap to the next rate gives the power saving even in the presence of higher log terms. The Legendre interpolation formula evaluates the leading coefficient at $`(aC)^{-1/b}\theta`$ in the scaled variables, with a minus sign. Indeed inverse gradients of every interpolant differ from this point by $`O_*(r)`$ at slopes $`r^b\theta`$ by (8). The same holds at a common limit. This proves (2)–(3) for fixed pairs and their normalized versions for all the limits. If $`j\ne m`$, all nonzero degrees are positive, proving the mean and sign assertion.

## 5. Restriction to one mirror

Suppose $`Y`$ in (2) vanished identically on the unit sphere of $`V`$. Choose another orthogonal mirror $`V'`$ in the same stabilizer orbit. This is possible for the cube by another coordinate reflection and for the simplex by a disjoint transposition since $`m+1\ge4`$. Then $`Y`$ vanishes there too. It is even in each of the two perpendicular coordinates by invariance. Also $`Y`$ is annihilated by a product of two shifted spherical Laplacians, one shift for each of the two possible degrees. If one harmonic is absent, repeat the other shift.

Use coordinates on the sphere of the form
$$
             (x,y,\sqrt{1-x^2-y^2}\,\eta),\qquad \eta\in\mathbb S^{m-3},
$$
with mirrors $`x=0,\ y=0`$. For $`m=3`$ take just one of the two components of $`\mathbb S^0`$ locally. The Taylor expansion in $`x,y`$ has finite first nonzero homogeneous degree $`k`$ with coefficient polynomial depending analytically on $`\eta`$, since vanishing to all orders along an open patch of the intersection would imply vanishing on an open set and then everywhere. Take the least such degree on the patch, so all lower coefficients vanish identically there. Each monomial is divisible by $`x^2 y^2`$, so $`k\ge4`$ is even. At an $`\eta`$ where this leading polynomial $`P_k`$ is nonzero, the equation in transverse degree $`k-4`$ gives
$$
                         (\partial_x^2+\partial_y^2)^2P_k=0 .
$$
Indeed only four transverse derivatives can contribute and their coefficient at zero is the Euclidean biharmonic symbol. In planar polar coordinates any even-in-each-variable homogeneous biharmonic polynomial of this degree is
$$
       R^k\{A\cos(k\varphi)+B\cos((k-2)\varphi)\}.
$$
This follows from the two polar Laplacians and evenness. Vanishing at angles $`0`$ and $`\pi/2`$ now forces both $`A+B=0`$ and $`A-B=0`$. This contradiction proves the restriction assertion even for mixed degrees.

## 6. Finite coefficients, sampling and the sequence

If no finite list of restricted graph coefficients had a lower Lipschitz bound, choose pairs for which the first $`i`$ normalized restricted coefficient differences in any exhaustion tend jointly to zero. A subsequence as in §4 would have all its limiting coefficients zero on the mirror, contradicting §5 at the first discrepancy. Exactly the same argument works in support coordinates by (3). The upper bound is K1. Taking a common finite cutoff $`T\notin\mathcal D`$ gives K3 for coefficients. The graph version bounds $`\delta_j<T`$ for the first discrepancy of every pair, finishing K2. In the case of no distinct pairs the metric assertions are immediate.

To prove (4), fix this $`T`$ and consider the restricted support coefficients up to $`T`$ in (1). For each rate $`\delta`$ let $`E_\delta`$ be a finite-dimensional space of spherical polynomials on the unit sphere of $`V`$ containing all the coefficients at all log powers for that rate. Use the full polynomial space in the log variable up to the corresponding degree, with coefficients in $`E_\delta`$. On $`W`$ the functions
$$
             |w|^{(a+\delta)/b}(\log |w|)^j e(w/|w|),
          \qquad e\text{ in a basis of }E_\delta ,
$$
over these finite lists are linearly independent. Indeed on a product of a radial interval and an open angular patch inside $`W`$, exponential polynomials in $`\log|w|`$ separate the rates and log powers, then analyticity and connectedness of the angular sphere give independence. Consequently evaluations at finitely many points of any dense subset of $`W`$ bound the norm of the coefficients below, by finite-dimensional linear algebra. Fix these points. At $`n+s w`$, formula (1) uses $`r=(s|w|)^{1/b}`$ and $`\log r=(\log s+\log|w|)/b`$. The coefficients of the normalized difference at each rate are multiplied by $`s^{(a+\delta)/b}`$ and acted on by this affine change of log variable. Its inverse has norm at most a fixed polynomial in $`1+|\log s|`$. Thus for $`\delta_{\max}<T`$ the largest included rate, the leading finite sum for the normalized difference has maximum at the selected sites at least
$$
                  c_0 s^{(a+\delta_{\max})/b}(1+|\log s|)^{-k_0}
$$
for fixed $`c_0>0,\ k_0\ge0`$. The remainder is $`O(s^{(a+T)/b})`$ by the Lipschitz estimate. Any strictly intermediate power $`B`$ between these two exponents gives the lower bound in (4) for small $`s`$. The upper bound follows from (5).

Finally the nonzero restricted $`Y`$ at each first discrepancy gives a nonzero analytic function near $`0`$ in the coordinates $`(v_i)\mapsto (e_1+\sum_{i\ge2}v_i e_i)/|e_1+\sum_{i\ge2}v_i e_i|`$. Its power series evaluated at $`v_i=k^{-\gamma_i}`$ has a unique first term $`c_1 k^{-\gamma}`$, $`c_1\ne0,\ \gamma\ge0`$, by rational independence and positivity. This follows also by taking a finite Taylor polynomial whose remainder order times $`\min\gamma_i`$ exceeds that first weight. The power saving in (3) at $`s=e^{-k}`$ dominates any such polynomial loss. Thus every normalized support difference and every uniform limit from §4 is nonzero with fixed sign eventually along the sequence. Their closure in the uniform topology is compact by §4, and the open conditions of nonvanishing at each prescribed index of an infinite subsequence cover it. A finite subcover therefore gives a positive uniform lower bound for the maximum absolute evaluation, proving K4.

## 7. Inputs and cross-checks

The inputs from these notes are as follows.

* Note [C1](C1-Contacts.md), common patches, compactness and symmetry for all global maximizers.
* Note [G1](G1-FreeRegularity.md), G2 via §2A using Note [Lat-R2](Lat-R2-Gauges.md) R7, with no use of the alternative Plateau theorem of 2026.
* Note [H1](H1-ContactAll.md), H1 uniform smooth annular limit and (3) pressure. Its attribution for the level method to the OpenAI affine Bernstein preprint via Note [T1](T1-Tangent.md) applies here.
* Note [D1](D1-Difference.md), §§2–7, and Note [F1](F1-Finite.md), §§2–6. Four-dimensional cube antecedents for the record, extraction, coupled energy and compactness arguments, whose required higher-dimensional forms are given above.

The external interior estimates are [Trudinger and Wang, The affine Plateau problem, Theorem 4.2](https://arxiv.org/pdf/math/0405541#page=17), with common convexity moduli on buffered domains as above, and [Morrey §6.7 Theorem 6.7.6](https://www.math.sci.hokudai.ac.jp/~jimbo/morrey.pdf#page=141), scan for analyticity of the smooth elliptic linearization. All other estimates used on fixed strips are ordinary interior bounds for smooth strongly elliptic operators.

At $`m=3`$ the two branches in (7) recover Note [D1](D1-Difference.md). In a tetrahedral tangent action, unlike the signed cube action, both harmonic degrees 0 and 3 can occur at the first allowed rate. At $`m=4`$ in the cube, the analogous possible degrees are 0 and 4. They illustrate the need to check sums on the mirror. With a single reflection and no second mirror, a mixture of degrees can vanish there, for instance $`1`$ and an even zonal harmonic with nonzero equatorial value after adjusting its multiplier. The proof uses the second orthogonal mirror.

Explicit mode checks at these two thresholds use the cubic power sum on the sum-zero space in four coordinates and the quartic power sum minus half the fourth power of the radius in four unrestricted coordinates. The former is harmonic on the hyperplane because its ambient Laplacian and its second normal derivative are both multiples of the coordinate sum. It vanishes at the normalization of (0,0,1,−1) and is nonzero at that of (1,1,1,−3) in the same transposition mirror. The latter is harmonic since the two Laplacians before subtraction are both twelve times the squared radius. It vanishes at the normalization of (1,1,0,0) and is nonzero at (1,0,0,0) in the same coordinate mirror. These examples test the limiting equation only.

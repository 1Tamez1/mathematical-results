# Note F11. Comparing stationary bodies by shifting the logarithmic support before duality

## 1. Statements

Use $`K=[-1,1]^4`$, $`A_*`$ the maximum of generalized affine area over all nonempty compact convex subsets, zero on thin sets. There is no volume term. Let $`\mathcal S`$ consist of bodies with interior satisfying first-order stationarity in Note [J1](J1-Stationary.md) (1). In particular all global maximizers are included. Put
$$
  \alpha=4/5,\quad \beta=1/5,\quad b=3/5,\quad k=4b,\qquad
                  1/8\le a\le3/20,\quad \delta=\beta-ba .
$$
Here $`a`$ is the parameter of a coordinate change, independent of the contact exponent $`9/2`$.

Use $`u=(w_1,w_2,w_3)`$ in the open probability simplex of four weights $`w`$, $`w_4=1-\sum_{i\le3}w_i`$, and $`x=u-c,\ c=(1,1,1)^t/4`$. For $`M\in\mathcal S`$ take
$$
 \begin{split}
 F&=\max_{X\in M,\ X_i>0}\sum_i w_i\log X_i,\quad H=\sum_i w_i\log w_i,\qquad
 U=F'',\quad G=H'',\quad P=G^{-1}=\operatorname{diag}(u)-uu^t,\\
 p&=d(F+aH),\qquad \psi(p)=\sup_x\{p\cdot x-F(x)-aH(x)\},\qquad v=e^{-k\psi},\\
 x&=d\psi=-dv/(kv),\qquad L=\psi''=(U+aG)^{-1},\qquad h=L-kxx^t=-v''/(kv).
 \end{split}                                                            \tag{1}
$$
The dual coordinate $`p`$ ranges over $`\mathbb R^3`$. Our comparison function of independent $`x,h`$ is
$$
 \Phi(x,h)=(\det P)^{-\alpha-ba}
       \det(P-aL)^\alpha\det((1+a)L-P)^\beta,\qquad L=h+kxx^t .            \tag{2}
$$
The domain has positive weights and both matrix factors positive definite.

**F1.** One has $`\Omega(M)=16\int v\Phi\,dp`$. For arbitrary $`M,N\in\mathcal S`$, using the same $`p`$ on the two bodies and $`z=(x,h)`$, one has
$$
 \boxed{\quad\Omega(N)-\Omega(M)
     =16\int_{\mathbb R^3}v_N\{
        \Phi(z_N)-\Phi(z_M)-d\Phi(z_M)[z_N-z_M]\}\,dp .\quad}              \tag{3}
$$
For different global maximizers the brace is strictly **positive** somewhere and strictly **negative** somewhere. The positive value must occur with $`\max_i w_{M,i}\le1-\epsilon`$ for a fixed $`\epsilon>0`$. Thus a pointwise upper tangent test on the remaining region, even in just one orientation of each pair, suffices for uniqueness. No smallness of the difference is needed. The auto-excluded region is uniform in $`a`$.

**F2.** Here is an explicit matrix test requiring only second derivatives of the logarithmic support. It also works on the nonmaximal stationary level forced by a global tie. Normalize by congruence with $`P^{-1/2}`$ and take an orthonormal basis diagonalizing $`P^{-1/2} L P^{-1/2}`$, with diagonal $`1/(a+t_i)`$ for $`i=1,2,3`$. At (1) the $`t_i`$ are the corresponding eigenvalues of $`G^{-1/2} U G^{-1/2}`$. For a velocity $`dx`$ put $`Z=P^{-1/2}dx,\ D=P^{-1/2}(dP)P^{-1/2}`$ in that basis. Form
$$
 \begin{split}
  r_i&=\frac{a(1-t_i)}{(1+a)t_i},\quad
  \kappa_{ij}=\beta\frac{(1-4r_i)(1-4r_j)}{1+4r_i r_j},\qquad
  B_{ij}=\delta-\kappa_{ij},\quad \gamma=1-\sum_i\kappa_{ii},\\
  S_i&=\frac{\beta(1+a)}{1-t_i}-\frac{\alpha a}{t_i},\qquad
  m_i=\delta-(1+k(a+t_i))S_i .
 \end{split}
$$
When $`\gamma>0`$ the test is
$$
      \mathcal B(Z)=\sum_{ij} B_{ij}D_{ij}^2
             -\frac{(\sum_i B_{ii}D_{ii})^2}{\gamma}
             +2\sum_i m_i Z_i^2 \ \ge\ 0 \qquad\text{for every } Z .       \tag{4}
$$
Then $`-\Phi''`$ is positive semidefinite exactly when (4) holds, and positive definite exactly for strict (4) on nonzero $`Z`$.

If some $`a`$ gives $`\gamma>0`$ and (4) at all weights for $`M\in\mathcal S`$, its full fixed-wall Hessian has zero positive index and zero nullity. Therefore **any** tie of global maximizers requires a single stationary body $`M`$, not a local maximum, with
$$
                         2^{-7/5} A_*<\Omega(M)<A_*                      \tag{5}
$$
such that for **every** $`a`$ in the stated interval some weight has $`\gamma\le0`$ or violates (4). This gives a second sufficient test for the fixed cube without choosing either maximizing endpoint.

The following explicit regions always have $`\gamma>0`$ and strict (4).
$$
 \begin{array}{ll}
   1-\max_i w_i\le1/128,\quad 11/50\le t_i\le51/100
                                     &\text{for all allowed }a,\\
   5/24\le t_i\le11/30               &\text{for }a=1/7\text{ at any weight}.
 \end{array}                                                            \tag{6}
$$
Every stationary body satisfies the first test sufficiently close to each vertex, uniformly in the body. The size of that neighborhood is existential.

**F3.** For every $`M\in\mathcal S`$ and every allowed $`a`$, the stronger pointwise upper tangent test against **all** smooth-interior log supports of feasible signed-permutation invariant bodies with unit intercepts and $`0<F_N''<G`$ fails. The tangent at $`z_M`$ can even be negative at $`z_N`$ on a nonempty open set, with the base weights arbitrarily close to a vertex. The target bodies in this obstruction are feasible. Stationarity is not claimed for them.

No sign in the full region needed by F1 or F2 is asserted here. No uniqueness or example of multiplicity is inferred.

## 2. Dual coordinates and first variations

By Note [J1](J1-Stationary.md) and Note [J2](J2-Critical.md) §§5–6 the stationary bodies are invariant under all signed permutations, touch the wall only at the axial poles, and are smooth, analytic and positively curved elsewhere. Use Note [Lat-L1](Lat-L1-LogBlocks.md) §1 and Note [Q4](Q4-SimplexEntropy.md) §§2–4. In particular $`U,G-U`$ are bounded below by a uniform positive multiple of $`G`$. For any fixed $`p`$ the supremum in (1) is interior, since moving from the boundary toward the center gives right derivative $`-\infty`$ for $`H`$ and a bounded upper difference quotient for $`F`$ by convexity. The Hessian bounds give the smooth diffeomorphism and (1). Analyticity on the open simplex follows also from Note [Q3](Q3-PlaneProjections.md) §2, since there $`X_i`$ is analytic in the square-root coordinates.

With $`j_F=F-x\cdot dF`$, the area element in $`du`$ is
$$
            16 e^{k j_F}(\det P)^\beta\det U^\alpha\det(G-U)^\beta\,du.
                                                                         \tag{7}
$$
Indeed this is the Q4 formula using $`\det P=\prod w_i`$. Since $`H-x\cdot dH=\tfrac14\log\det P`$, one has $`v=e^{k j_F}(\det P)^{ba}`$. Substituting $`du=\det L\,dp`$ in (7) gives (2) and the first assertion of F1.

Write $`\Omega(M)\rho\,du`$ for (7). The first variation in a log support direction $`g`$ vanishing at all vertices is zero,
$$
      \int \rho\{k(g-x\cdot dg)+R:g''\}\,du=0,\qquad
                   R=\alpha U^{-1}-\beta(G-U)^{-1}.                    \tag{8}
$$
We use this for smooth interior $`g`$ with bounded first derivatives and bounded $`P^{1/2}g''P^{1/2}`$. The proof of Note [F10](F10-RayPressure.md) (8) applies to stationary bodies. The uniform matrix bounds give feasibility for both signs of a small factor, the Hausdorff displacement is bounded by a constant times the factor in absolute value by Q4 (6), and bounded domination in (7) and stationarity give (8).

For a variation $`\dot F=g`$, at fixed $`p`$
$$
                     \dot v=k v g,\qquad \dot x=-L dg .
$$
Thus the derivative of the integral of the perspective $`16v\Phi(-dv/(kv),-v''/(kv))`$ in a direction $`\dot v=k v g`$ equals zero whenever (8) applies and the following flux vanishes. Pointwise the derivative density, changed back to $`du`$ and divided by $`\Omega(M)`$, is
$$
      \rho\{k(g-x\cdot dg)+R:g''\}-\operatorname{div}(\rho L dg).           \tag{9}
$$
This follows by differentiating (7) composed with the varying inverse coordinate map at fixed $`p`$, including its Jacobian. The formula is local and uses only the first two derivatives of $`g`$.

Here are boundary details for (9). Let $`s=1-w_4,\ y=u/s,\ S=\operatorname{diag}(\sqrt{u_i})_{i\le3}`$. We use Note [F10](F10-RayPressure.md) §2, which follows from Note [J1](J1-Stationary.md) (4) and Note [Q3](Q3-PlaneProjections.md) §§2–3 for every stationary body. In particular, as $`s\to0`$,
$$
 \begin{split}
 \partial_i F &=\tfrac12\log u_i-\tfrac5{18}\log s+c_M+O_*(s^{2/9}),\\
 SUS&=\tfrac12 I-\tfrac5{18}\sqrt y\,\sqrt y{}^t+O(s^{2/9}),\qquad
 SGS=I+O(s),\\
 \rho&\le C s^{-1/2}\prod_{i\le3}u_i^{-1/2}.
 \end{split}                                                            \tag{10}
$$
Here $`c_M=-(2/9)\log((9/2) C_M)`$ depends only on area, $`\sqrt y`$ means the componentwise root, and the error allows any fixed number of $`s\partial_s`$ and angular simplex derivatives even near the sides. Away from the vertices $`F-H/2`$ is smooth through the closed faces locally and $`\rho\le C\prod w_i^{-1/2}`$, by the same reciprocal coordinates. The bounds are uniform by the stationary compactness and expansions in the cited inputs.

For $`V=U+aG`$, near this vertex
$$
 V=(a+\tfrac12)S^{-2}-\tfrac5{18s}\,\mathbf1\mathbf1^t+O_*(s^{-1+2/9}),      \tag{11}
$$
where $`\mathbf1`$ is the three-vector of ones. It follows that $`(L dg)_i=O(u_i)`$ for bounded $`dg`$. Indeed $`L\le C P`$ gives $`|Ldg|=O(s)`$, then use the $`i`$-th equation of (11). Away from vertices use $`V=(a+1/2)G+O(1)`$, and permute weights so the eliminated one stays positive. Thus the same normal estimate holds at each face. On $`w_i=\epsilon`$ the flux tends to zero by the density bounds. Near a vertex the other two small coordinates at fixed sum integrate the product of their inverse square roots to $`\pi`$, and the remaining integral in $`s`$ is bounded by $`C\sqrt\epsilon\int_\epsilon^1 s^{-1/2}\,ds`$. Away from vertices the flux is $`O(\sqrt\epsilon)`$ too. One can therefore integrate (9) on $`w_i>\epsilon`$ for all $`i`$ and let $`\epsilon\downarrow0`$.

## 3. Comparing arbitrary pairs

In this section write $`w`$ for the weights of $`M`$ and $`\bar w`$ for those of $`N`$ at the same $`p`$. First, vanishing coordinates correspond under this pairing, including in limits of varying stationary bodies and parameters. In fact for the maximizing point $`X`$ one has $`w_i\le X_i\le1`$ by Q4 (6). The differences of dual entries, including $`p_4=0`$, satisfy
$$
             p_i-p_j=\log(X_i/X_j)+a\log(w_i/w_j).
$$
Thus at a limit with specified positive weights their dual entries differ by bounded amounts, while the other entries fall infinitely far below them. Passing to subsequences gives the assertion.

On closed regions away from vertices the ratios $`\bar w_i/w_i`$ are bounded above and below by positive constants by the smooth extension of $`F-H/2`$ and the displayed relation. Near the fourth vertex, write $`\bar s=1-\bar w_4`$ and compare (10) at the two weights. The three equations give
$$
     (a+\tfrac12)\log(\bar u_i/u_i)
       =\tfrac5{18}\log(\bar s/s)+c_M-c_N+O(s^{2/9}+\bar s^{2/9}).
                                                                         \tag{12}
$$
Exponentiate and sum with weights $`u_i/s`$. Since $`a+1/2>5/18`$, the ratios $`\bar s/s`$ and $`\bar u_i/u_i`$ are bounded above and below. For equal areas all are $`1+O(s^{2/9})`$. These estimates and the coverage at the other vertices are uniform.

Now apply (9) with
$$
            g=\frac{1}{k}\left(\frac{v_N(p)}{v_M(p)}-1\right),\qquad
                   p=d(F_M+aH)(x).                                       \tag{13}
$$
The ratio is bounded by the bounded difference of the log supports and duality. It tends to one at a vertex, since the difference of the dual values lies between the two evaluations of $`F_M-F_N`$ at the paired points, both tending to zero. Write $`d_*=x_N-x_M`$. Then $`d_x\log(v_N/v_M)=-k V d_*`$. Each component of $`d_*`$ in the four weights is $`O(w_i)`$ by the ratio bounds, so this derivative is bounded by (11) and the free-face estimates. The second derivative divided by $`-k`$ is
$$
                       V(L_N-L_M)V+(\partial V)d_*.                       \tag{14}
$$
The first term is bounded after congruence by $`P^{1/2}`$, since $`P_N,P_M`$ are comparable under the weight bounds. For the second, near a vertex (11) gives a diagonal term $`O(1/u_i)`$ and entries $`O(1/s)`$ for the remainder. On a free chart the same conclusion relative to $`G`$ follows by differentiating $`V=(a+1/2)G+`$ smooth. This proves the claimed regularity for (8).

At fixed $`p`$ the differential of $`v\Phi(z)`$ in direction $`v_N-v_M`$ is
$`(v_N-v_M)\Phi(z_M)+v_N\,d\Phi(z_M)[z_N-z_M]`$, since $`vz`$ is linear in derivatives of $`v`$. This is integrable. Indeed $`P_N,L_N`$ are comparable to $`P_M`$, and $`|P_M^{-1/2}d_*|`$ is bounded by the componentwise ratio bounds. In differentiating $`P`$ the linear increment is $`P_N-P_M+d_*d_*^t`$, and in differentiating $`L`$ it is $`L_N-L_M-k d_*d_*^t`$. Both are bounded in the $`P_M`$ normalization. Both determinant factors at $`M`$ have a uniform lower bound by a positive multiple of $`P_M`$. This bounds the absolute differential by a constant times $`v_M\Phi(z_M)`$. Its integral vanishes by (8)–(9). Subtraction gives (3).

## 4. Local curvature of the integrand

At any point of the domain (2), $`0<t_i<1`$. Use the normalized basis in F2. For a variation of $`z=(x,h)`$ put
$$
  E=P^{-1/2}(dL)P^{-1/2},\qquad
  q_i=\delta-S_i,\quad R_i=(a+t_i)S_i .
$$
The three $`R_i`$ here denote scalar coefficients of $`dL`$. The matrix $`E`$ ranges freely for prescribed $`Z`$. Put
$$
   p_{ij}=\alpha\frac{(a+t_i)(a+t_j)}{t_i t_j},\qquad
   q_{ij}=\beta\frac{(a+t_i)(a+t_j)}{(1-t_i)(1-t_j)},\qquad
   W_{ij}=a^2 p_{ij}+(1+a)^2 q_{ij}.
$$
Differentiate the log determinants. The first differential of $`\log\Phi`$ is
$`\sum_i(q_i D_{ii}+R_i E_{ii})`$. Along the affine line in $`x,h`$ one has $`P''=-2\,dx\,dx^t`$ and $`L''=2k\,dx\,dx^t`$. Hence the quadratic form $`-d^2\Phi/\Phi`$ is
$$
 \begin{split}
   &\sum_{ij}\{p_{ij}(D_{ij}-a E_{ij})^2+
             q_{ij}((1+a)E_{ij}-D_{ij})^2-(\alpha+ba)D_{ij}^2\}\\
   &\qquad-\left(\sum_i(q_i D_{ii}+R_i E_{ii})\right)^2
                  +2\sum_i m_i Z_i^2 .                                  \tag{15}
 \end{split}
$$
To minimize in $`E`$ first complete the entrywise squares. Set
$$
    E'_{ij}=E_{ij}-\frac{a p_{ij}+(1+a)q_{ij}}{W_{ij}}D_{ij}.
$$
The first line becomes $`\sum W_{ij}(E'_{ij})^2+\sum B_{ij}D_{ij}^2`$, since
$$
                 \frac{p_{ij}q_{ij}}{W_{ij}}-\alpha-ba=B_{ij}.
$$
The linear term inside the square on the second line becomes $`\sum_i (B_{ii} D_{ii}+R_i E'_{ii})`$, and $`R_i^2/W_{ii}=\kappa_{ii}`$. These follow by substitution. When $`\gamma>0`$ the remaining quadratic part in $`E'`$ is positive definite by Cauchy–Schwarz. Minimizing gives exactly (4), proving the equivalence in F2.

For the first line of (6), one has $`49/459\le r_i\le117/253`$. Thus $`\kappa_{ij}\le2/25`$, since for equal signs of $`1-4r_i,1-4r_j`$ the maximum on each side of $`1/4`$ is at the corresponding repeated outer endpoint, and the other sign case gives a nonpositive value. Consequently
$$
    \gamma>0,\quad B_{ij}\ge3/100,\quad
    \frac{(\sum_i B_{ii}D_{ii})^2}{\gamma}
      \le\left(1-\frac{1-3\delta}{\gamma}\right)\sum_i B_{ii}D_{ii}^2 .
$$
The remaining fraction $`(1-3\delta)/\gamma`$ is at least $`5/8`$. Also $`m_i\ge-1`$, since $`S_i\le (1/5)(23/20)/(49/100)-(4/5)(1/8)/(51/100)<3/10`$.

For a variation of the four weights set $`\zeta_l=dw_l/\sqrt{w_l}`$, so $`\zeta\perp\sqrt w`$ and $`|\zeta|=|Z|`$. Then
$$
                    |D|^2=\sum_l\zeta_l^2/w_l-2|\zeta|^2.                \tag{16}
$$
Indeed $`dP=-P(dG)P`$, and the quadratic form $`-dG`$ in the $`G`$-metric becomes the compression of $`\operatorname{diag}(dw_l/w_l)`$ to $`(\sqrt w)^\perp`$ by this isometry. Squaring the compression gives (16). At the largest weight the square of the corresponding $`\zeta_l`$ is at most $`s|\zeta|^2`$, where $`s=1-\max w_l`$. Hence $`|D|^2\ge(1/s-3)|Z|^2`$, giving strict (4) since $`(5/8)(3/100)(128-3)>2`$.

On the second line of (6) one has $`\delta=4/35,\ r_i=(1-t_i)/(8t_i)`$ and
$$
             S_i=\frac4{35}\frac{3t_i-1}{t_i(1-t_i)} .
$$
For $`5/24\le t_i\le11/30`$ the same endpoint test gives $`\kappa_{ij}<9/100`$. Also $`m_i>0`$. For $`t_i\le1/3`$ this follows by sign, and on $`[1/3,11/30]`$ the increasing quantity $`(1+k(1/7+t_i))(3t_i-1)/(t_i(1-t_i))`$ is less than one at the upper endpoint. The same Cauchy–Schwarz argument proves strict (4).

By (10) the limiting spectrum at a vertex is $`2/9,1/2,1/2`$, uniformly. This proves the asserted stationary coverage in (6). For **two** stationary bodies of equal area take the line segment in $`z`$. At parameter $`t`$, $`P_t`$ is the linear interpolation of $`P_M,P_N`$ plus $`t(1-t)d_*d_*^t`$, while $`L_t`$ is that of $`L_M,L_N`$ minus $`kt(1-t)d_*d_*^t`$. In the $`S^{-1}`$ normalization of (10) both endpoint pairs have the same limits up to $`o(1)`$, by (12), and the extra terms are $`o(1)`$. More precisely $`P`$ is $`I+o(1)`$ there and $`L`$ is
$$
       ((a+1/2)I-(5/18)\sqrt y\,\sqrt y{}^t)^{-1}+o(1)
$$
throughout the segment. Thus the whole segment lies in the domain and satisfies the first line of (6) for sufficiently small $`s`$. The brace in (3) is nonpositive there and is strictly negative wherever the two $`z`$'s differ. If they agree on an open set, analyticity gives $`d\psi_N=d\psi_M`$ everywhere. The log supports then differ by a constant, fixed to zero at the vertices, so $`M=N`$. This proves the sign and uniform exclusion assertions of F1 by (3).

## 5. From the pointwise Hessian to the full energy

Take a smooth invariant gauge variation $`p_M+t q`$ compactly supported away from the contact rays in its varying part. Here $`p_M`$ denotes the gauge and $`p`$ still denotes the dual coordinate of (1). Both signs of small $`t`$ are feasible by strict free curvature and slack, with the old gauge unchanged near the poles. Write $`F_t`$ for the corresponding log supports. They agree with $`F`$ near the vertices. Indeed the supporting positions and normalized covectors there remain unchanged. The reciprocal maps of Note [Q3](Q3-PlaneProjections.md) §2, using signed square roots and parity as in [F10](F10-RayPressure.md) (9), give smooth free dependence including all mirror faces. More explicitly $`X_i/\sqrt{w_i}`$ extends positively there with smooth dependence on $`t`$, by the invertible signed root differential and division of odd coordinates. Consequently $`F_t-H/2`$ is smooth on the remaining closed region, with all the derivatives in $`t`$ needed below.

Write $`f=\dot F`$. The derivative with respect to the gauge at the maximizing point gives
$$
            f(w)=-q(X(w))=-(q/p_M)(X(w)),\qquad
            \ddot v/(k v)=\ddot F-df^t L df+k f^2,                       \tag{17}
$$
where the second identity uses $`p`$ fixed. For the first, the supporting multiplier for the constraint $`p_M(X)=1`$ is one by homogeneity. For the second, $`\dot\psi=-f,\ \dot x=-Ldf`$ at zero. The right side in the second identity is smooth through all free faces, since there $`L`$ extends smoothly by inverting $`(a+1/2)G+`$ a smooth matrix, using smooth $`P`$ and the uniform spectrum bounds. It vanishes near each vertex.

The second derivative of the integral of the perspective has a term linear in $`\ddot v`$, whose integral is zero by (8)–(9) and (17). Its remaining part is
$$
                   Q(q,q)=16\int v\,d^2\Phi(z)[\dot z,\dot z]\,dp,        \tag{18}
$$
where $`Q`$ is the gauge Hessian of Note [J2](J2-Critical.md). The cancellation follows also by twice differentiating $`v\Phi(z)`$ and using linearity of $`v z`$ in the derivatives of $`v`$.

To justify differentiation, the family is unchanged in the vertex tails of the dual chart. On the other region the derivatives of $`w_i(t)`$ at fixed $`p`$ through order two are $`O(w_i(t))`$, since $`\dot x=-L d\dot F_t`$ and the corresponding vector field is smooth up to free faces with normal component zero. Its time derivative and derivative along the field have the same normal vanishing. Hence the weights stay comparable and derivatives of $`P_t`$ through second order are bounded in the $`P_t`$ normalization. For $`L_t`$, differentiate its inverse $`(a+1/2)G+`$ smooth. The inverse derivatives before inversion are bounded relative to $`G`$ by the same weight estimates, so those of $`L_t`$ are bounded relative to $`P_t`$. The determinant factors have a uniform positive lower bound relative to $`P_t`$, and $`\dot v_t/v_t,\ddot v_t/v_t`$ are bounded. These bounds give a common integrable majorant by a constant times $`v\Phi`$ for the first two derivatives. They justify the separated linear term as well, using (17) for the induced first variation.

Suppose the condition of F2 holds. Then (18) is nonpositive on these tests. Use Note [J2](J2-Critical.md) §§1–2 and the compact free approximation in Note [F3](F3-Frame.md) §5. Invariant compact free tests are dense in the invariant energy space, with local $`H^2`$ convergence off the poles and continuous $`Q`$. If an invariant vector has $`Q=0`$, on each compact subset of finite dual coordinates the approximating $`f`$'s converge in $`H^2`$ by the first formula of (17). Thus the nonpositive integrand in (18) vanishes a.e. there for the limit. The determinant of $`\Phi''(z_M(p))`$ is real analytic in $`p`$ and is nonzero on the vertex tails by §4, hence nonzero almost everywhere. For example cover its zeros by the countably many regular zero loci of derivatives one order below a first nonzero derivative. It follows that $`\dot x=0`$ a.e., so $`f`$ is constant. By (17), symmetry and the energy condition $`r^{-9/4}q(n+\xi)\in L^2(dr/r\,d\theta)`$ at a pole, with $`\xi=r\theta`$, only zero is possible. The nonnegative spectral space on the full energy lies in the invariant space by Note [J2](J2-Critical.md). This proves zero positive index and zero nullity. Now apply Note [J6](J6-IndexSupport.md) J2 (3) at the original wall to obtain (5) with the quantifiers in F2.

## 6. A feasible test of the global tangent

Fix $`M,a`$. Let $`u=s\mathbf1/3`$, $`s\downarrow0`$, and use $`p=d(F+aH)`$ there. The Euclidean unit ball has log support $`H/2`$. At the same $`p`$ its weight has $`u'=\sigma\mathbf1/3`$ by symmetry. From (10),
$$
      (a+1/2)\log \sigma=(a+2/9)\log s+O(1),\qquad
                  \sigma\to0,\quad d=\sigma/s\to\infty .
$$
At this new point change the log support of the ball without changing the value or gradient there. Prescribe its normalized Hessian $`T'`$ to have eigenvalue $`\eta`$ in the $`\mathbf1`$ direction and $`1-\eta`$ on the perpendicular plane, where $`0<\eta<1/2`$ is fixed small.

Here is a realization with only small neighborhoods of the four permuted points changed. Use centered local variable $`y=G(u')^{1/2}(u-u')`$ with $`G(u')`$ evaluated at the target. Add $`\tfrac12 y^t(T'-I/2)y`$ times a smooth radial cutoff equal to one for very small $`|y|`$ and zero outside a small ball. Take the ball compactly interior, with disjoint permuted copies, and small enough that the normalized $`G`$ there is arbitrarily close to $`I`$ in these fixed coordinates. Let the cutoff decrease from one to zero over a sufficiently long interval in $`\log|y|`$ below the outer radius. Its first two logarithmic derivatives can be made arbitrarily small. The normalized Hessian of the addition thus differs by an arbitrarily small error from the cutoff times $`T'-I/2`$. The stabilizer preserves the addition, so copy by permutations. Both $`F_N''`$ and $`G-F_N''`$ are positive definite everywhere inside. By Note [Lat-L1](Lat-L1-LogBlocks.md) §1 the resulting support with unchanged vertex values gives a feasible body $`N`$ invariant under all signed permutations. Its dual weight at $`p`$ is still $`u'`$.

Use the normalized basis at $`M`$, with one radial and two perpendicular directions. The three eigenvalues there satisfy $`t_r\to2/9,\ t_\perp\to1/2`$. By symmetry the matrices split into these blocks. The normalized $`P_N/d`$ tends to $`I`$, and $`L_N/d`$ in the same normalization differs by $`o(1)`$ from the diagonal with entries $`1/(a+\eta)`$ radially and $`1/(a+1-\eta)`$ perpendicularly. The normalized square $`d_*d_*^t`$ of the change in $`x`$ is $`O(\sigma^2/s)=o(d)`$. By the first-differential formula before (15) the tangent
$$
           \frac{\Phi(z_M)+d\Phi(z_M)[z_N-z_M]}{d\,\Phi(z_M)}
$$
therefore tends to the sum of $`q_i+R_i/(a+t'_i)`$ evaluated at the limiting base spectrum. As $`\eta\downarrow0`$ this sum tends to
$$
        3\delta-\alpha+\frac{2(1+a)}{35a}
                            -\frac{2\delta}{1+a}<0 .                      \tag{19}
$$
Indeed $`S_\perp=2\delta`$, and an upper bound is $`3/8-4/5+18/35-(22/100)/(23/20)<0`$. Fix $`\eta`$ sufficiently small first, then take $`s`$ small. The tangent is negative while (2) is positive, and this persists on an open set for the constructed target. This proves F3. The example changes the target with the chosen base weight. In particular it does not contradict the stationary pair control (12).

## 7. Inputs and scope

* Note [J1](J1-Stationary.md), J1–2 and (4). Fixed cube stationary regularity and contact constants.
* Note [J2](J2-Critical.md), J1 and §§2,5–6. Spectral restriction, energy, compactness and stationary coverage.
* Note [J6](J6-IndexSupport.md), J2 (3). Necessary lower stationary level for any tie.
* Note [F3](F3-Frame.md), §5. Invariant energy approximation and localization.
* Note [Lat-L1](Lat-L1-LogBlocks.md), §1. Paired log coordinates and converse for F3.
* Note [Q3](Q3-PlaneProjections.md), §§2–3. Signed reciprocal variables and free invertibility.
* Note [Q4](Q4-SimplexEntropy.md), §§2–4. Area formula and two-sided normalized spectrum bounds.
* Note [F10](F10-RayPressure.md), §2 (7)–(10). Vertex estimates from stationary inputs, with (8) here justified for stationary bodies.

The endpoint argument tests an ordered pair in the same fixed cube. The stationary level argument is separate and uses (4) only at the given body. Neither requires that interpolations of the dual data represent feasible convex bodies.

# Note J2. Stationary bodies, finitely many critical values and a local increasing path

## 1. Statements

Put $`m=d-1\ge3,\ \beta=1/(m+2),\ b=m\beta,\ a=m^2/2,\ h=a/2`$. Let $`K`$ be a cube or regular simplex centered at zero with inradius one, symmetry group $`G`$, and set $`E`$ of $`N`$ unit facet normals. Vary only the original planes, by small arbitrary reciprocal normal changes
$$
           K(z)=\{X:\lambda_n\cdot X\le1,\ n\in E\},
                   \qquad \lambda_n=n+z_n.
$$
Write $`\mathcal S(z)`$ for all compact convex subsets $`M\subseteq K(z)`$ with interior satisfying the first-order condition Note [J1](J1-Stationary.md) (1) relative to $`K(z)`$. For degree-one gauges $`q`$ about zero put
$$
   A_q=\nabla^2_S q+q I,\quad F(B)=(\det B)^\beta,\quad f_q=F((A_q)_{\rm ac}),
          \qquad J(q)=\int_{\mathbb S^m}q^{-m} f_q\,d\omega .
$$
Regularity of a gauge is understood on the sphere or equivalently on the punctured ambient space. This is the generalized affine area $`\Omega`$. Use $`\Phi(t)=t^2`$ for $`m=3`$, $`t^2/(1+\log^+(1/t))`$ for $`m=4`$, $`t^{m/2}`$ for $`m>4`$, and $`\Phi(0)=0`$.

**J1.** At any $`M\in\mathcal S(0)`$ let $`p=p_M`$ and use the full energy space $`\mathcal E`$ of Note [B1](B1-AnalyticAll.md). The Hessian $`Q=J''(p)`$ on compact free tests extends to this space and has finite positive index $`i`$ and finite nullity $`j`$. Here positive index means the largest dimension of a positive definite subspace, and nullity is the dimension of the kernel of the associated bilinear form. For a $`G`$-invariant Hilbert norm as in §2 the nonnegative spectral space consists of $`G`$-invariant vectors. There are $`i+j`$ invariant moment functionals $`\ell`$, given by smooth densities supported on the free core, and a family of gauges $`P(k,z)`$ feasible in $`K(z)`$, defined for $`k\in\mathbb R^{i+j},z`$ near zero, such that
$$
    P(0,0)=p,\quad \ell(P(k,z)-p)=k,\quad
          V(k,z)=J(P(k,z))\ \text{ is real analytic}.
$$
It has the moving contact expansion and multiplier identities of Note [M1](M1-Moving.md) (1)–(2), with $`\Lambda=\nabla_k V`$. The dependence of gauges is analytic in moving coordinates, continuously differentiable into $`C^2`$ in fixed coordinates. At $`(0,0)`$, $`\nabla_k V=0`$ and $`D^2_k V`$ has $`i`$ positive and $`j`$ zero eigenvalues. At $`z=0`$ every chart member is $`G`$-invariant.

**J2.** All sufficiently close feasible gauges $`q`$ of arbitrary compact convex competitors in $`K(z)`$ have the following path to their matched member. Take $`k=\ell(q-p),\ P=P(k,z),\ w=q-P`$, and $`q_t=(1-t)q+tP`$. The path stays feasible at the same moments. Uniformly for $`0\le s<t\le1`$,
$$
 J(q_t)-J(q_s)\ge c\,(t-s)\left(
 \Phi((1-t)\|w\|_\infty)+(1-t)\|w\|_{H^1}^2+\sum_{n\in E}w(Z_n)\right),       \tag{1}
$$
where $`Z_n`$ are the contact rays normalized by $`n\cdot Z_n=1`$ as in Note [M1](M1-Moving.md). In particular
$$
 J(P)-J(q)\ge c'\left(\Phi(\|w\|_\infty)+\|w\|_{H^1}^2+\sum_{n\in E}w(Z_n)\right).
                                                                            \tag{2}
$$
The area is strictly increasing on every nonconstant such path. Locally the stationary bodies are exactly the members with $`\nabla_k V=0`$. Local maxima, including strict ones, correspond precisely to local maxima of $`V(\cdot,z)`$ of the same kind.

**J3.** For all sufficiently small $`z`$, every member of $`\mathcal S(z)`$ occurs in a fixed finite collection of these local charts. In particular every stationary body at these walls has a $`C^2`$ gauge with one contact per facet and positive curvature off those contacts. There is a uniform finite bound both on the number of connected components of $`\mathcal S(z)`$ and on the number of distinct areas there. Each connected component has constant area. Write
$$
         \mathcal A_0=\{\Omega(M):M\in\mathcal S(0)\},\qquad
                  T(z)=N^{-1}\sum_{n\in E}n\cdot z_n .
$$
For each $`M_z\in\mathcal S(z)`$ there is $`A_*\in\mathcal A_0`$ such that uniformly
$$
                     \Omega(M_z)=(1-db\,T(z))A_*+O(|z|^2).               \tag{3}
$$
Locally near $`M`$ one takes $`A_*=\Omega(M)`$. In particular all stationary values of the original wall are isolated as values, and any local maximum is separated in area from all lower stationary levels. No finiteness of the set of bodies, continuation of each original stationary point, or uniqueness is inferred.

## 2. A finite-dimensional choice with strictly negative complement

We use Note [J1](J1-Stationary.md) for the fixed stationary $`M`$, so the gauge has the expansion $`p(n+x)=1+C_M|x|^a+O_*(|x|^{a+1})`$, is analytic with positive $`A_p`$ on the core, and has free stationarity. Write $`v_c=v(n+x)`$, $`r=|x|`$, $`\tau=-\log r`$, $`\theta=x/r`$. The Hilbert norm on $`\mathcal E`$ consists of the $`H^2`$ norm on a compact core off $`E`$ and the $`H^2(d\tau\,d\theta)`$ norms of $`r^{-h}v_c`$ on overlapping ends. Make it invariant by averaging the squared norm over $`G`$. For $`A=A_p`$ the quadratic form is
$$
 Q(v,v)=\int\left\{p^{-m}D^2F(A)[A_v,A_v]
       -2m p^{-m-1}v DF(A)[A_v]+m(m+1)p^{-m-2}f_p v^2\right\}.            \tag{4}
$$
All unspecified integrals are over the sphere with round measure. The estimates in Note [B1](B1-AnalyticAll.md) §2 before imposing the global sign show continuity and
$$
             Q(v,v)\le-c_0\|v\|_{\mathcal E}^2+C_0\|v\|_{H^1(B)}^2
$$
for a fixed enlarged compact core $`B`$. Indeed the cylindrical Hessian has radial entry $`(h-\partial_\tau)(h-1-\partial_\tau)`$ on $`r^{-h}v_c`$, controlling its first two radial derivatives and its value since $`h>1`$. Together with the mixed and angular blocks it controls the whole $`H^2`$ norm on the full cylinder. The leading negative determinant term is coercive on these blocks with bounded comparable weights. The two lower terms carry the decaying powers $`r^a,r^{2a}`$. Cutoff errors on the core are absorbed up to its lower norm. By compactness of restriction to $`H^1(B)`$ and the spectral theorem for the bounded self-adjoint operator of $`Q`$, the spectral space on $`[-c_0/2,\infty)`$ is finite-dimensional. Indeed an infinite orthonormal sequence in it would have vanishing lower norms. Thus the nonnegative spectral space $`U`$ has dimension $`i+j<\infty`$, and $`Q`$ is strictly negative with a uniform gap on $`U^\perp`$.

We verify that $`U`$ is pointwise invariant under $`G`$. For a generating reflection with line direction $`e`$, any smooth compact free variation $`v`$ odd under the reflection satisfies the inequality of Note [B1](B1-AnalyticAll.md) §3 on every compact subdomain $`B'`$ of the open projection avoiding the projected contacts,
$$
           -Q(v,v)\ge c_{B'}\int_{B'} \left|D^2
                       \left(\frac{-v(X(y))}{\partial_e p(X(y))}\right)\right|^2dy .
$$
Here $`X(y)`$ is the upper fiber endpoint. Only free stationarity is needed. The quotient has the same value at the lower endpoint, is zero near affected contact fibers and extends smoothly at free edges by odd division in the vertical coordinate as in B1. Shifting both endpoints by that common value times a small parameter has first gauge derivative $`v`$, and its second gauge derivative is supported on the free part. Hence the area second derivative equals $`Q(v,v)`$. The graph determinant is concave, with a strictly negative Hessian on the compact subdomain, giving the inequality.

Approximation by odd smooth compact free tests extends it to every odd $`v\in\mathcal E`$, since on the indicated subdomains the quotients converge in $`H^2`$ by smooth coordinate changes and transversality. If $`Q(v,v)\ge0`$, the quotient agrees a.e. with a single affine function on the interior minus finitely many projected contacts. This is connected. At a contact $`n`$ with $`n\cdot e\ne0`$ the local projection is invertible and the denominator is bounded away from zero. A nonzero affine quotient would give a nonzero constant or linear leading term of the homogeneous $`v_c`$ there, excluded by $`r^{-h}v_c\in L^2(d\tau\,d\theta)`$. Thus $`v=0`$. Since the reflection commutes with the spectral projection onto $`U`$, the odd part of each vector of $`U`$ belongs to $`U`$ and vanishes. This proves the assertion.

Approximate the orthonormal coordinate functionals on $`U`$, extended by zero on $`U^\perp`$, by smooth compact free densities in $`\mathcal E^*`$. These densities have dense linear span since their annihilator is zero and $`\mathcal E`$ is reflexive. Average over $`G`$. Choose the resulting list $`\ell`$ close enough that it is invertible on $`U`$ and $`-Q\ge c_1\|\cdot\|_{\mathcal E}^2`$ on $`W=\ker\ell`$. Indeed for $`v\in W`$ its projection to $`U`$ is bounded by the approximation error times a fixed constant times $`\|v\|_{\mathcal E}`$. With $`T_Q`$ the operator to the dual, the map
$$
             (v,\xi)\mapsto (T_Q v-\ell^*\xi,\ell(v))                      \tag{5}
$$
is an isomorphism from $`\mathcal E\times\mathbb R^{i+j}`$ to $`\mathcal E^*\times\mathbb R^{i+j}`$. Solve first on $`W`$ after prescribing the moments via any bounded right inverse, then recover the multipliers by the annihilator of $`W`$. In particular $`H=W^{\perp_Q}`$ is a complement on which $`\ell`$ is an isomorphism. The $`Q`$-orthogonal decomposition into $`H,W`$ gives $`i`$ positive and $`j`$ zero directions on $`H`$, since $`W`$ is strictly negative and $`\dim H=i+j`$.

## 3. Analytic comparison family

With (5) in place of the weak inverse of Note [M1](M1-Moving.md), repeat its §§2–4. We specify the inputs so this does not use a maximum assumption. The strong space has contact representative
$$
         v_c=-Y_n\cdot\nabla_x p_c+r^a U_n(\theta)+r^{a+1/2} V_n ,
$$
where $`Y_n\perp n`$, $`U_n`$ consists of degrees zero and two, and $`V_n`$ is in cylinder $`H^s`$ with fixed integer $`s>m/2+6`$, using ordinary $`H^s`$ on the core. The first target space is the free Euler density with the same core order reduced by four, and density $`r^{1/2}H^{s-4}`$ against $`d\tau\,d\theta`$ at each end. The unrestricted improvement from the weak solution to these spaces in M1 §2 uses the base expansion in Note [J1](J1-Stationary.md), the indicial factorization of Note [K1](K1-Coefficients.md) §2 and compact free support of the moments. In particular the entire translation term solves the linearized equation on the tail, since the free equation in the chart is autonomous, and is removed on crossing rate $`h-1`$. Only degrees zero and two occur next at $`h`$ before $`h+1/2`$. The signs of the bounded part of the quadratic form play no role after the weak solution has been obtained.

Thus the same derivative (5) on the strong spaces is invertible, with the dimension of the multiplier and moment spaces now $`i+j`$. The implicit construction of M1 §3 solves the free equation with source $`\ell^*\xi`$ and moments $`k`$, using moving coordinates equal to translation near the contacts and the identity on the moment supports. It gives the stated analytic regularity and a family of feasible gauges, in the coordinates $`Z_n=n+y_n`$, $`y_n\perp n`$, of the form
$$
 P(Z_n+x)=\lambda_n\cdot(Z_n+x)+|R_nx|^a+r^{a+1/2}V_n(\tau,\theta)
$$
with $`R_n>0`$ symmetric. In particular $`A_P`$ is positive definite off those rays. All coefficients are close to those of the old gauge, and the leading perturbation above the wall is positive. Free slack on the rest of the sphere and this expansion give exactly one contact per facet. The construction is equivariant, since the moment densities are invariant and all coordinate cutoffs can be chosen equivariantly. At $`z=0`$ every member is invariant by local uniqueness in the implicit function theorem. The pressure calculation of M1 §4 uses just this expansion, the free equation with source and the differentiated moments and contacts. It gives
$$
 \begin{split}
 DJ(P)[v]&=\nabla_k V\cdot\ell(v)-\sum_n c_n v(Z_n),\\
 D_z V[\dot z]&=-\sum_n c_n Z_n\cdot\dot z_n,
 \end{split}                                                             \tag{6}
$$
for $`C^2`$ tests in the first identity. Here the functional uses the integrated first variation as in M1, and its $`c_n>0`$ are exactly the ones there. They are uniformly bounded below. At zero parameters $`\nabla_k V=0`$ by free stationarity and the independent moments. The derivative $`D_kP`$ at zero maps onto $`H`$ by (5), taking a coordinate vector to the unique solution with that moment and first component zero in (5). The corresponding multipliers are $`D_k^2V`$ by (6). Testing their weak equation against another such solution shows $`D_k^2V=(D_kP)^*Q(D_kP)`$. This proves J1.

## 4. A strict derivative towards the member with matching moments

All comparisons below are on sufficiently small fixed neighborhoods of $`p,0`$. The bodies and gauges are between fixed positive inner and outer bounds. First let $`q`$ be a $`C^2`$ feasible gauge with $`A_q>0`$. Write $`P=P(\ell(q-p),z)`$, $`w=q-P,\ s_0=\|w\|_2,\ \eta=\|w\|_\infty`$, and use $`u(x)=x^{-m}`$. Put
$$
 X=A_P^{-1/2}A_w A_P^{-1/2},\qquad
 \mathcal B=\int f_P\min(|X|^2,|X|),\qquad
 R(q)=DJ(q)[P-q].
$$
The moving contact estimates of M1 (13) give $`A_P\asymp r^{a-2} I`$, $`f_P\asymp r^{a-m}`$, $`w(Z_n)\ge0`$, $`w(Z_n+x)\ge-C|x|^a`$. Here $`r`$ on the sphere is distance to the finite set of current contact directions near them and comparable to one on the remaining core. The first-variation coefficients have integrable singularities of order at most $`r^{2-m}`$.

With $`D_A(B)=F(A)+DF(A)[B-A]-F(B)`$, (6) and $`\ell(w)=0`$ give the identity
$$
\begin{split}
 R(q)={}&\sum_n c_n w(Z_n)
     +\int u(q)\{D_{A_P}(A_q)+D_{A_q}(A_P)\}\\
   &-\int (u'(q)-u'(P))w f_P-\int u'(q) w(f_q-f_P)
             -\int(u(q)-u(P))DF(A_P)[A_w].                                \tag{7}
\end{split}
$$
Indeed the sum of the two tangent gaps equals $`(DF(A_P)-DF(A_q))[A_w]`$. Both gaps are nonnegative. The first controls $`\mathcal B`$ after integration, since $`D_I(B)\ge c\min(|B-I|^2,|B-I|)`$ for $`B\ge0`$ by strict tangent separation, Taylor expansion and linear growth. Also $`|f_q-f_P|+|DF(A_P)[A_w]|\le C f_P |X|`$, by Taylor expansion near zero relative change and sublinear growth elsewhere. Absorb the mixed terms by Young's inequality when $`|X|\le1`$ and smallness of $`\eta`$ otherwise. The result is
$$
                  R(q)\ge c_2\{\mathcal B+\sum_n w(Z_n)\}-C_2 s_0^2.        \tag{8}
$$

We claim $`R(q)\ge c_3 s_0^2`$. If this fails locally take a sequence $`q\to p,\ z\to0`$ with $`s_0>0,\ R(q)\le o(s_0^2)`$. By (8) the brace is $`O(s_0^2)`$. Then $`v=w/s_0`$ meets exactly the compactness estimates in M1 (16). Namely split $`A_v=B_2+B_1`$ on $`|X|\le1`$ and the complement, respectively, to have
$$
         \int r^{4-m-a}|B_2|^2\le C,\qquad
         \int r^{2-m}|B_1|\le C s_0,\qquad
                          w(Z_n)=O(s_0^2).
$$
Thus on a subsequence $`v\to v_*`$ strongly in $`L^2`$, with $`\|v_*\|_2=1,\ \ell(v_*)=0,\ v_*\in\mathcal E`$, and $`B_2\rightharpoonup A_{v_*}`$ weakly in $`L^2`$ on compact free patches. To specify why this step applies, integration by parts gives a uniform $`H^1`$ bound, since the large Hessian term costs $`O(\eta)`$ against $`v`$. In the moving charts the value at zero is $`O(s_0)`$, and $`v(Z_n+x)\ge-C|x|^a/s_0`$. In the dyadic affine approximation of M1 §5 and Note [U1](U1-StabilityAll.md) §3 these estimates bound the mean slope at scale $`R\asymp\sqrt{s_0}`$ by
$`C(R^{h-1}+s_0/R+R^{a-1}/s_0)=o(1)`$. They eliminate both the constant and linear traces of the limit. The resulting scaled $`L^2`$ Poincaré estimates on overlapping annuli give the full energy condition as there. This uses only the displayed bounds and the obstacle, without a sign assumption on the full $`Q`$.

Divide (7) by $`s_0^2`$. The first integral on the second line converges before its minus sign to $`\int u''(p)v_*^2 f_p`$ by strong convergence. In the next integral replace $`f_q-f_P`$ by $`DF(A_P)[A_w]`$, with normalized error $`O(\eta\mathcal B/s_0^2)=o(1)`$ since their difference is the first tangent gap up to sign and that gap is bounded above too by $`C f_P\min(|X|^2,|X|)`$. The last two integrals thus both tend before the minus sign to
$`\int u'(p)v_* DF(A_p)[A_{v_*}]`$.
Indeed the large Hessian part costs $`O(\eta\mathcal B/s_0^2)`$. For the small part use strong against weak convergence locally, and bound the tails on small caps $`U`$ about the original contacts by $`C(\int_U r^{a-m}v^2)^{1/2}`$ by the weighted Hessian bound. These tails are uniformly negligible in the iterated limit.

For the two nonnegative gaps together, retain compact free patches and $`|X|\le\epsilon`$ there. The excluded normalized Hessian is $`O_\epsilon(s_0)`$ in local $`L^1`$ and the retained one has the same weak $`L^2`$ limit. Taylor expansion at $`A_P`$ gives the same positive quadratic form $`-D^2F(A_P)/2`$ for each gap up to relative error $`O(\epsilon)`$. Weak lower semicontinuity, then $`\epsilon\downarrow0`$ and exhaustion give the lower bound
$`-\int u(p)D^2F(A_p)[A_{v_*},A_{v_*}]`$.
Discarding the nonnegative contact term, we have
$$
             0\ge\liminf R(q)/s_0^2\ge-Q(v_*,v_*)>0,
$$
by coercivity on $`W`$. This contradiction proves the claim. In particular it is essential to retain the reverse gap as well as the forward one in (7).

Together with (8) this gives $`s_0^2+\mathcal B+\sum_n w(Z_n)\le C R(q)`$. The last estimates of M1 §5 with $`R(q)`$ in place of its deficit give
$$
        R(q)\ge c_4\left(\Phi(\eta)+\|w\|_{H^1}^2+\sum_n w(Z_n)\right).      \tag{9}
$$
Indeed $`A_w`$ splits into terms of $`L^2`$ norm $`O(\sqrt{R(q)})`$ and $`L^1`$ norm $`O(R(q))`$, and integration by parts gives the gradient estimate. The uniform semiconvexity of $`w`$ gives Lipschitz bound $`C\sqrt\eta`$. At a point of maximum absolute value, average on a ball of radius $`c\sqrt\eta`$ and use the averaged spherical Green bound of U1 §6 for the split Laplacian. This gives the three indicated orders.

## 5. Rough paths and stationary points

The gauges $`q_t`$ in J2 have the same moments and satisfy the same linear lower obstacles. For $`t<1`$ and positive definite $`A_q`$, $`A_{q_t}>0`$. Shrink the starting neighborhood so the full segments lie within the scope of (9). Then
$$
          \frac{d}{dt}J(q_t)=\frac{R(q_t)}{1-t}.
$$
In (9) replace $`w`$ by $`(1-t)w`$. Integrate between the two times and use monotonicity of $`\Phi`$ and $`1/(1-t)\ge1`$. This gives (1), including the terminal time by continuity. Applying it up to time $`1/2`$ and then to time 1 gives (2) by $`\Phi(x/2)\ge c\Phi(x)`$ for small $`x`$.

For rough $`q`$ use the smooth rotation averages plus small Euclidean norm from above in U1 §5, giving uniformly converging $`q_j\ge q`$ with $`A_{q_j}>0`$ and a.e. convergence of Hessian densities. Each is feasible. Its matched $`P_j\to P`$ in $`C^2`$ by the chart. At every fixed time the mixed gauges converge uniformly and their a.e. Hessian densities converge almost everywhere to the density of the target mixed gauge. Fatou and upper semicontinuity of affine area give convergence of the areas. Pass (1)–(2) through these approximations by lower semicontinuity of the $`H^1`$ norm and convergence of the contact evaluations, including the moving centers.

If $`q\ne P`$, (1) from time zero to small $`t`$ gives a strictly positive linear gain with Hausdorff change $`O(t)`$. Thus stationarity forces $`q=P`$. A stationary member must be critical in $`k`$ by the feasible $`C^1`$ chart. Conversely, if $`k`$ is critical, every nearby feasible gauge $`q'`$ satisfies
$$
         J(q')-V(k,z)\le V(\ell(q'-p),z)-V(k,z)
                               \le C\|q'-P(k,z)\|_\infty^2
$$
by (2) and Taylor expansion. All nearby bodies have a common inner ball, so their Hausdorff and gauge distances are comparable. This proves stationarity. The same comparison, strict for unmatched gauges by (2), and injectivity in the moment coordinate give the local and strict local maximum statements. Each chart can be taken with a small open parameter ball all of whose members are within its comparison neighborhood.

## 6. Compact families and critical values

All stationary bodies for walls tending to $`K`$ approach $`\mathcal S(0)`$ and have areas converging along converging body subsequences. Indeed Note [MP1](MP1-MountainPass.md) §4's compactness argument applies unchanged to the varying walls. In its notation Note [AF4](AF4-RegularContacts.md) §2 gives $`c_\nu/(1-\beta)-K(z)/d\subseteq M_z`$, ensuring a uniform inradius. Along a converging subsequence use a common interior origin for the tail. The self-stationary class of Note [AF3](AF3-FlowStationarity.md) is closed at full-dimensional limits, its area is continuous and its support pressures converge weakly. Since $`h_{K(z)}\to h_K`$ uniformly, $`\int(h_{K(z)}-h_{M_z})\,d\lambda_{M_z}=0`$ passes to the limit. The limit is stationary in $`K`$ by AF3 F7. It contains zero in its interior by Note [J1](J1-Stationary.md), so our common gauge coordinates apply for all small $`z`$.

Take closed parameter balls with open enlargements within each chart, and body neighborhoods small enough to have moments inside the parameter balls. Finitely many such neighborhoods cover $`\mathcal S(0)`$ by compactness, hence all $`\mathcal S(z)`$ for small $`z`$. By J2 the critical parameters in these balls map onto the full stationary family. On the compact product with a closed small wall-parameter ball each critical set $`\nabla_k V=0`$ is semianalytic. By Bierstone–Milman Theorem 3.14 its fibers at fixed $`z`$ have uniformly bounded numbers of connected components. Their continuous images give the component bound for the stationary bodies. At fixed $`z`$, the area is locally constant on the critical set by the analytic gradient inequality of Bierstone–Milman Proposition 6.8 applied to $`V(\cdot,z)`$ minus its value at a critical point. Thus there are uniformly finitely many values. Continuity of area on the stationary family gives constancy on each of its components.

To check the first-order formula, work in a chart at $`M`$, put $`V_0(k)=V(k,0)`$, and let $`u_0=\ell(p)`$. For $`z=0`$, invariance gives $`Z_n=n`$ and a common coefficient $`c(k)>0`$ in (6). Test its first identity with $`P=P(k,0)`$ itself. The left side is $`-db\,V_0(k)`$ by scaling, and each $`P(n)=1`$. Hence
$$
           N c(k)=db\,V_0(k)+\nabla V_0(k)\cdot(u_0+k).
$$
Using the second identity of (6), Taylor expansion uniformly on the closed balls with an open buffer gives
$$
   V(k,z)=(1-db\,T(z))V_0(k')+O(|z|^2),\qquad
                   k'=k-T(z)(u_0+k),                                     \tag{10}
$$
also after one $`k`$-derivative. Thus at a critical parameter for the perturbed chart $`\|\nabla V_0(k')\|=O(|z|^2)`$, since the prefactor and the differential of $`k'`$ in $`k`$ are invertible close to the identity. Shrink the chart about its original center from the outset so the gradient inequality for $`V_0-V_0(0)`$ applies there. Then for some $`0<\rho<1`$
$$
       |V_0(k')-V_0(0)|\le C\|\nabla V_0(k')\|^{1/\rho}=O(|z|^{2/\rho}).
$$
For an empty parameter list or constant $`V_0`$ this difference is zero directly. Since $`V_0(0)=\Omega(M)`$, (10) proves (3). For example $`z_n=t n`$ gives the common area factor $`(1+t)^{-db}`$ exactly by dilation, agreeing to first order.

## 7. Versions and scope

* Note [J1](J1-Stationary.md), J1–2 on the original symmetric wall. Note [B1](B1-AnalyticAll.md), §§2–4 for the energy and reflection calculations. Note [K1](K1-Coefficients.md), §2 for the indicial factorization.
* Note [M1](M1-Moving.md), §§2–4 after replacing the weak isomorphism by (5), and the estimates in §5 under the bounds explicitly checked here. Note [U1](U1-StabilityAll.md), §§2–6 for the zero-trace, weak pairing, smoothing and Green estimates. Global optimality from those manuscripts is not assumed for the reference. In particular (4) has no asserted sign on the full space.
* Note [AF3](AF3-FlowStationarity.md), F7–8. Note [AF4](AF4-RegularContacts.md), §2. Note [MP1](MP1-MountainPass.md), §4 compactness. No use of its inactive-wall hypothesis in M3.
* [Bierstone and Milman, Semianalytic and subanalytic sets](https://www.numdam.org/item/10.1007/BF02699126.pdf), Theorem 3.14 and Proposition 6.8. The area formula with varying $`z`$ controls all critical values that occur, without predicting how many survive.

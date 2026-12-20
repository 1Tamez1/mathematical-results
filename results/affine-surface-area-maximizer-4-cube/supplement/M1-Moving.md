# Note M1. Moving the original facets of a cube or simplex

## 1. Statements

Put $`m=d-1\ge3,\ a=m^2/2,\ h=a/2,\ b=a+1/2,\ \beta=1/(m+2)`$. Let $`K`$ be a cube or regular simplex centered at the origin with inradius one. Denote by $`E`$ its unit facet normals, $`N=|E|`$, and by $`G`$ its orthogonal symmetry group. Move the original planes independently, using
$$
  \lambda_n=n+z_n,\qquad K(z)=\{X:\lambda_n\cdot X\le1,\ n\in E\},
           \qquad |z|=\max_n |z_n|.
$$
We take $`|z|`$ sufficiently small. A change of both normal and offset is allowed. No additional planes are present. Write $`A(z)`$ for maximum generalized affine surface area among nonempty compact convex subsets of $`K(z)`$, and $`\mathcal M(z)`$ for the full set of maximizers.

For a positive gauge $`q`$ use the degree-one extension, $`A_q=\nabla^2_S q+q I`$, $`F(B)=(\det B)^\beta`$, $`J(q)=\int_{\mathbb S^m}q^{-m}F(A_q)`$, with the absolutely continuous density of the Hessian for rough gauges. The constraint is $`q(X)\ge\lambda_n\cdot X`$ for all $`X,n`$. We write $`DJ(q)[v]`$ for the integral of the first variation in Note [B1](B1-AnalyticAll.md) (2), whether or not a two-sided variation is feasible.

**M1.** At every $`M\in\mathcal M(0)`$ with gauge $`p`$, use the full kernel and any invariant moment coordinates $`\ell`$ of Note [B1](B1-AnalyticAll.md). There is a family $`P(k,z)`$, for $`(k,z)`$ near zero, of gauges feasible in $`K(z)`$, with
$$
 P(0,0)=p,\qquad\ell(P(k,z)-p)=k,\qquad
                   D_kP(0,0)\mathbb R^l=\ker J''(p),\quad l=\dim\ker J''(p).
$$
Here the kernel is in the full energy space of Note [B1](B1-AnalyticAll.md). For each $`n`$, there is a moving point $`Z_n=n+y_n`$, $`y_n\in n^\perp`$, and a symmetric positive definite matrix $`R_n`$ on $`n^\perp`$ such that in the local chart centered there, $`x\perp n,\ r=|x|`$,
$$
   P(Z_n+x)=\lambda_n\cdot(Z_n+x)+|R_n x|^a+
                   r^b V_n(-\log r,x/r).                                 \tag{1}
$$
The gauge is $`C^2`$, with $`A_P>0`$ off the displayed rays. Each facet has a unique contact $`Z_n/\rho_n`$, $`\rho_n=\lambda_n\cdot Z_n>0`$. The $`y_n,R_n`$ and $`V_n`$ are analytic in $`(k,z)`$, the last in cylinder $`H^s`$ for any sufficiently large fixed integer $`s`$ chosen for the construction. On the core the gauge is analytic in the parameters in $`H^s`$ after pulling back by the moving coordinates of §3. In fixed coordinates it is continuously differentiable in the parameters into $`C^2`$. At $`z=0`$ it agrees with the invariant family of Note [B1](B1-AnalyticAll.md).

With $`\sigma=|\mathbb S^{m-1}|`$, put
$$
 c_*=\beta\sigma\{(m-1)(a-1)-1\}a^{-2\beta}(a-1)^{\beta-1},
 \qquad c_n=c_*\,\rho_n^{-m}(\det R_n)^{2\beta-1}.
$$
The function $`J(P(k,z))`$ is real analytic. There are analytic multipliers $`\Lambda=\nabla_k J(P(k,z))`$ with
$$
 \begin{split}
 DJ(P)[v]&=\Lambda\cdot\ell(v)-\sum_n c_n v(Z_n)
                                    &&(v\in C^2(\mathbb S^m)),\\
 D_z J(P)[\dot z]&=-\sum_n c_n Z_n\cdot\dot z_n.                          \tag{2}
 \end{split}
$$

**M2.** For every feasible $`q`$ in $`K(z)`$ sufficiently close to $`p`$ in sup norm, set $`k=\ell(q-p)`$, $`P=P(k,z)`$ and $`w=q-P`$. Then, uniformly in these $`q,z`$,
$$
   J(P)-J(q)\ge c\left\{\Phi_m(\|w\|_\infty)+\|w\|_{H^1}^2
                                                +\sum_n w(Z_n)\right\},   \tag{3}
$$
where $`\Phi_m(t)=t^2`$ for $`m=3`$, $`t^2/(1+\log^+(1/t))`$ for $`m=4`$, $`t^{m/2}`$ for $`m>4`$, and $`\Phi_m(0)=0`$. In particular all nearby global maximizers are in this family, with $`\Lambda=0`$.

**M3.** A finite list of these families on fixed small closed parameter balls in $`k`$ covers all global maximizers for all sufficiently small $`z`$. In particular
$$
                  A(z)=\max_{j,k} J(P_j(k,z)) .                          \tag{4}
$$
This is a finite collection of maxima over compact balls of real analytic functions of $`(k,z)`$. The right directional derivative in any direction $`\dot z`$ is the maximum of the second line of (2) over the global maximizers at $`z`$. Write $`C`$ for the original common gauge coefficient in Note [B1](B1-AnalyticAll.md) §2 and $`c_0=m(1-\beta)A(0)/N`$. For all the global maximizers in the moving walls, uniformly,
$$
 \begin{split}
 |y_n|+\|R_n-C^{1/a}I\|+|c_n-c_0|&=O(|z|),\\
 A(z)&=A(0)-c_0\sum_n n\cdot z_n+O(|z|^2).                               \tag{5}
 \end{split}
$$
The bound on contact data makes no uniqueness assumption. The chart at a global maximizer with zero kernel contains at most one maximizer for each nearby wall. If the original wall has a unique maximizer and that kernel vanishes, then all these nearby walls have a unique maximizer.

The principal issue is the unrestricted degree-one mode at rate $`h-1`$ and the additional degree-two modes at rate $`h`$. An exact infinitesimal chart translation accounts for the first, and an elliptic leading term accounts for the latter. The argument does not assume regularity or contact structure of optimizers of the perturbed walls.

## 2. Unrestricted weighted inverse

Fix $`p`$ as in M1. We recall the spaces to identify precisely the extension of Note [B1](B1-AnalyticAll.md). At each old pole $`n`$, write $`v_c(x)=v(n+x)`$, $`x\in n^\perp,\ t=-\log r,\ \theta=x/r`$. The Hilbert space $`\mathcal E`$ has $`H^2`$ on a compact core and $`r^{-h}v_c\in H^2(dt\,d\theta)`$ on each end. Use fixed cutoffs and overlapping charts. Note [B1](B1-AnalyticAll.md), using Note [K1](K1-Coefficients.md), gives
$$
           p_c(x)=1+C r^a+O_*(r^{a+1}),\qquad C>0,                      \tag{6}
$$
where the star permits arbitrary fixed cylinder derivatives. Its form $`Q=J''(p)`$ is nonpositive on $`\mathcal E`$ with finite kernel $`L`$ contained in the invariant subspace, and is coercive with negative sign on the orthogonal complement. We choose $`l`$ invariant linear functionals $`\ell`$ given by smooth densities supported off the poles and giving coordinates on $`L`$. For $`T:\mathcal E\to\mathcal E^*`$ the operator of $`Q`$, it follows that
$$
       (v,\xi)\longmapsto(Tv-\ell^*\xi,\ell(v))                           \tag{7}
$$
is an isomorphism on the full spaces $`\mathcal E\times\mathbb R^l`$ to $`\mathcal E^*\times\mathbb R^l`$. Test against a kernel basis to fix $`\xi`$, invert on its orthogonal complement, then use the moments to determine the kernel part.

Choose integer $`s>m/2+6`$. The strong range $`\mathcal Y`$ has $`H^{s-4}`$ densities on the core, and on each end a density $`R^\sharp=r^{1/2}R_1`$ against $`v_c\,dt\,d\theta`$, $`R_1\in H^{s-4}`$. It embeds in $`\mathcal E^*`$. Use the strong domain $`\mathcal X`$ with $`H^s`$ on the core and, independently on each end,
$$
           v_c=-Y_n\cdot\nabla_x p_c+
               r^a U_n(\theta)+r^b V,\qquad V\in H^s(dt\,d\theta),         \tag{8}
$$
where $`Y_n\in n^\perp`$ and $`U_n`$ is a sum of spherical harmonics of degrees zero and two. The coefficients are unique by (6) and the different leading powers, and are included in the norm. These terms lie in $`\mathcal E`$ since $`a-1>h`$. We claim (7) restricts to an isomorphism
$$
       \mathcal X\times\mathbb R^l\ \longrightarrow\ \mathcal Y\times\mathbb R^l .
$$

First, the translation term has **zero** linearized free equation on the tail. In the fixed chart the free equation is
$$
  \mathscr R(q)^\sharp
       =r^m\{\partial_i\partial_j(q_c^{-m}DF(D^2 q_c)^{ij})
                                 -m q_c^{-m-1}F(D^2 q_c)\}.              \tag{9}
$$
The braces contain no explicit $`x`$, and vanish for $`p_c`$ away from zero. Differentiate that equation locally. This gives the claim, including the factor $`r^m`$ after differentiation of the braces. Cutoff errors on the core are smooth. In particular removing this mode does not produce a forcing at the next rate.

For the other terms and surjectivity use Note [B1](B1-AnalyticAll.md) §4's cylinder representation. On an end write $`v_c=r^h V_0`$ and test with $`r^h`$ times a cylinder function. The operator on $`V_0`$ is $`-c P_0+\mathcal P_1`$, with $`c>0`$, $`P_0`$ as in B1 (7) and smooth coefficients of $`\mathcal P_1`$ of order $`O_*(r)`$ through the required derivatives, by (6). The calculation of the form and operator uses no symmetry. The right side in these coordinates has weight $`r^{h+1/2}`$ in $`H^{s-4}`$. In degree $`j`$ the homogeneous solutions of $`P_0`$ have rates
$$
            \pm\sqrt{S_j},\quad\pm\sqrt{S_{j+m}},\qquad
                   S_i=h^2+(a-1)i(i-2)
$$
for the convention $`e^{-\nu t}`$, by the factorization in K1 §2. Here the positive rates at most $`h+1/2`$ are exactly $`h-1`$ in degree one and $`h`$ in degrees zero and two. Indeed $`S_1=(h-1)^2`$ and $`S_3-(h+1)^2=m^2-4>0`$. Thus $`r^a U_n`$ is killed by the model after division by $`r^h`$, with the coefficient error gaining one power. The remainder in (8) maps directly to the target weight. These facts give boundedness on the strong spaces, with equality of weak functionals by density of smooth tests compactly supported off the poles.

Given data in the strong range, solve first by (7) in the weak spaces. Interior elliptic regularity on the core and on uniformly elliptic translated cylinder strips gives $`H^s`$ on the core and unweighted $`H^s`$ for $`V_0`$ on each tail, as in B1 §4. Square and sum the strip estimates using bounded overlap. Recall the weight improvement argument. For a full-cylinder cutoff of $`V_0`$ vanishing below a fixed starting time, membership at weight $`e^{-\nu t}`$ implies its $`P_0`$-image lies in $`H^{s-4}`$ at weight $`e^{-\min(\nu+1,h+1/2)t}`$. At any rate avoiding the listed roots the full cylinder inverse exists by the Fourier and spherical harmonic argument of B1 §4, since the four factors have absolute product comparable to $`(1+\tau^2+j(j+m-2))^2`$ for time frequency $`\tau`$. Comparing inverses at two such weights, the difference solves the homogeneous equation, and in each degree can include only rates strictly between the two by integrability at the respective ends.

Increase from zero in steps of at most one up to $`h-1-1/4>0`$, then to $`h-1+1/4`$. Only a degree-one term $`r^{h-1}`$ times a linear harmonic is crossed in the last step. In physical coordinates this is $`r^{a-1}`$ times a linear harmonic. Choose $`Y_n`$ so $`-Y_n\cdot\nabla p_c`$ has exactly this leading term by (6). Subtract that **entire** translation term with cutoff. Its difference from its leading term is $`O_*(r^a)`$, so the new unknown after division by $`r^h`$ retains the improved weight, and its equation on the tail has the very same right side by (9). Increase to $`h-1/4`$, then $`h+1/2`$. The last step extracts precisely the allowed $`r^a U_n`$ in physical coordinates. No powers of $`t`$ are needed since the roots in each degree are simple. This proves (8) and the asserted surjectivity. Injectivity follows from the weak problem and the bounded inverse theorem finishes the claim.

## 3. Analytic construction in moving coordinates

Use disjoint small old pole charts avoiding the moment supports, with a radial cutoff $`\chi`$ equal to one on each tail and zero outside the chart, chosen equivariantly. On the cone of rays for a chart use the homogeneous diffeomorphism
$$
      \Phi_y(n+x)=n+x+\chi(x)y_n ,
$$
extended by positive homogeneity and the identity elsewhere. For small $`y`$ this is invertible by the elementary chart derivative bound. Let the unknowns be $`y_n`$, positive symmetric $`R_n`$ near $`C^{1/a}I`$, and a remainder $`W`$ in the $`H^s`$ core and $`r^b H^s`$ tail space of (8) without its leading terms. Prescribe the pulled-back gauge by
$$
 \begin{split}
 \widetilde q(n+x)=q(\Phi_y(n+x))= p_c(x)+W_c(x)
    +\chi(x)\{\,\lambda_n\cdot(n+x+y_n)-1+|R_n x|^a-C r^a\,\}.             \tag{10}
 \end{split}
$$
Elsewhere set $`\widetilde q=p+W`$. For small unknowns and $`z`$, (1) follows on the tails by (6), and there $`q-\lambda_n\cdot X>0`$ off the center, with Hessian comparable to $`r^{a-2} I`$ in centered coordinates. The other constraints have uniform slack there. The compact remainder has positive curvature and uniform wall slack at the base, retained by $`C^2`$ closeness. Positivity and the nonnegative ambient Hessian off the origin give convexity, including across zero on lines through it. Thus this is a feasible gauge with the claimed contacts. Its pulled-back dependence is analytic in the indicated spaces. The physical gauge depends continuously differentiably into $`C^2`$ because the pulled-back functions are continuously differentiable in the parameters into $`C^3`$, using $`a>3`$, (6), and the differentiated cylinder bounds. Composition with these smooth finite-parameter chart inverses loses at most one such derivative here.

Pull the free Euler density back by testing it against $`v\circ\Phi_y^{-1}`$ for compact free degree-one tests $`v`$ in fixed coordinates. The resulting density depends analytically on the unknowns and $`z`$ into $`\mathcal Y`$. On the core change variables first. All coefficients are formed using the fixed chart, the first two derivatives of $`\Phi_y`$, their Jacobian and inverse Jacobian matrices for the chain rule, and the derivatives of $`\widetilde q`$. More explicitly one may substitute $`x'=x+\chi(x)y_n`$ in the local gauge integral $`q_c^{-m}F(D^2_{x'}q_c)\,dx'`$, express $`D^2_{x'}`$ using $`(D_x x')^{-1}D_x`$ with the appropriate transpose, differentiate in $`\widetilde q`$, then integrate by parts in $`x`$. This avoids differentiating any parameter-dependent composition of a Sobolev unknown as an analytic map. Matrix inversions, determinant powers and scalar powers on compact patches near positive base fields, and these differential operations, are analytic to the required orders by Sobolev multiplication.

On a tail the chart change is pure translation. Write $`A_R=D^2|R_n x|^a`$. Then $`r^{2-a}D^2\widetilde q_c=r^{2-a} A_R+r^{1/2}H^{s-2}`$, with the model uniformly positive after scaling. The notation denotes a remainder in that space with analytic dependence. Since $`\widetilde q_c=\rho_n+O(r)`$, including cylinder derivatives to the needed order, one has
$$
 r^{m-2}\widetilde q_c^{-m}DF(D^2\widetilde q_c)
       =\rho_n^{-m}r^{m-2} DF(A_R)+ r^{1/2}H^{s-2}.                       \tag{11}
$$
This follows as in B1 §5 by the convergent power series on a sufficiently distant tail in the cylinder multiplication algebra after factoring out the leading matrix. The linear part of the affine wall beyond the constant contributes order $`r`$, which belongs to $`r^{1/2}H^{s-2}`$ on a tail. The model stress has zero double divergence off the origin. Indeed for $`A_0=D^2|x|^a`$ it does by K1 §2, and
$$
 DF(A_R)(x)=(\det R_n)^{2\beta}R_n^{-1}
                  DF(A_0)(R_n x)R_n^{-T}                                \tag{12}
$$
transports this identity. In the centered version of (9) the error in (11) gives $`r^{1/2}H^{s-4}`$, since $`r\partial_x`$ uses only smooth bounded cylinder operators of order one. The scalar term has overall power $`r^a`$. This proves the claimed range, and the same expansions with the integrable area factor $`r^a\,dt`$ prove analyticity of $`J(q)`$.

Use the analytic map whose components are the pulled-back free Euler density minus $`\ell^*\xi`$, and $`\ell(q-p)`$. Both moment operations are on the unchanged core. At zero parameters and base unknowns it vanishes by free stationarity. At fixed $`z=0`$ the physical gauge derivative on the tails is
$$
        -\dot y_n\cdot\nabla_x p_c
          +a(C^{1/a})^{a-1} r^a\,\theta^T\dot R_n\theta+\dot W_c .
$$
The matrix term gives exactly all degrees zero and two. Including the smooth cutoff terms on the core, differentiation therefore identifies the unknown space with $`\mathcal X`$ by a bounded linear isomorphism. The derivative of the first component is $`Tv-\ell^*\dot\xi`$ on compact free tests, since differentiating the test pullback contributes zero by free stationarity. The range is identified by its restriction to these tests. Thus (7) gives the full isomorphism required by the analytic implicit function theorem. Solving with target $`(0,k)`$ gives $`P(k,z)`$ and $`\xi(k,z)`$. At $`z=0`$ the invariant family of B1, with $`y_n=0`$, $`R_n=C(k)^{1/a}I`$, satisfies this same problem. Local uniqueness in the implicit construction gives agreement and the kernel derivative assertion.

## 4. Pressure and first derivatives

The free equation gives $`DJ(P)[v]=\xi\cdot\ell(v)`$ away from the contact rays. For a test localized near $`Z_n`$, use the translated affine chart, where the integral for the first variation is
$$
      \int\{P_c^{-m}DF(D^2P_c):D^2v_c
                  -m P_c^{-m-1}F(D^2P_c)v_c\}\,dx
$$
using $`P_c(x)=P(Z_n+x)`$, and similarly for $`v`$. This is the change-of-variables identity of B1 §2 and is absolutely convergent against $`C^2`$ tests. For the radial model $`DF(D^2|x|^a)`$ the central distributional double divergence is $`-c_*\delta_0`$ by B1 §5 with leading coefficient one. To see the coefficient directly, the stress equals
$$
     \beta a^{-2\beta}(a-1)^{\beta-1}r^{2-m}
              \{\theta\otimes\theta+(a-1)(I-\theta\otimes\theta)\}.
$$
Testing on cutoffs $`\chi_\epsilon(r)`$ equal to one near zero, zero beyond $`\epsilon`$, yields the radial integral
$`\int_0^\infty(r\chi_\epsilon''+(m-1)(a-1)\chi_\epsilon')\,dr=1-(m-1)(a-1)`$.
Any derivative on the test instead of the cutoff, or the difference from its central value, costs $`O(\epsilon)`$. By (12) the distribution for $`DF(A_R)`$ acquires the factor $`(\det R_n)^{2\beta-1}`$, including the Jacobian. The stress error in (11) contributes $`O(\epsilon^{1/2})`$ and the scalar term tends to zero. This proves the first line of (2) with $`\xi`$, including arbitrary $`C^2`$ tests by approximation.

The derivative of the area along the family is this same first variation applied to the physical gauge derivative. One direct justification uses fixed coordinates. Off the rays the chain rule is ordinary. On moving tail charts the differentiated physical Hessian is $`O(r^{a-3})`$ at distance $`r`$ to the current center, allowing one spatial derivative from translation. Thus the differentiated density is $`O(r^{a-m-1})`$ by (11) and bounded gauge values, which tends to zero since $`a-m>1`$. At the ray the density itself is zero and varies by $`O(|\Delta(k,z)|^{a-m})`$ from a parameter where that ray is a contact, by Lipschitz motion of the centers. Hence differentiation under the integral is justified by uniform bounds. Differentiating $`P(Z_n)=\lambda_n\cdot Z_n`$ cancels the location terms since $`\nabla P(Z_n)=\lambda_n`$ by equality and differentiability. Thus $`\dot P(Z_n)=\dot z_n\cdot Z_n`$. The moment derivative is $`\ell(\dot P)=\dot k`$, so $`\xi=\Lambda`$ and the second line of (2) follows.

## 5. Rough comparison with moving contact points

We supply details of the uniform version of Note [U1](U1-StabilityAll.md) §§2–6 that gives (3). All gauges close to $`p`$ correspond to bodies between fixed concentric inner and outer balls. Write $`r`$ for the spherical distance to the finite set of directions $`Z_n/|Z_n|`$ on small disjoint contact caps and comparable to one on the rest. In the respective centered chart this distance is uniformly comparable to $`|x|`$. By (1),
$$
 \begin{split}
 A_P&\asymp r^{a-2} I,\qquad f=F(A_P)\asymp r^{a-m},\\
 w(Z_n)&\ge0,\qquad w(Z_n+x)\ge -C'|x|^a.                                \tag{13}
 \end{split}
$$
The lower obstacle follows by subtracting the same affine wall term. Also $`P\to p`$ in $`C^2`$ as $`(k,z)\to0`$, and the $`c_n`$ stay bounded below.

First take $`q`$ smooth with $`A_q>0`$. Put
$$
 s_0=\|w\|_2,\quad \eta=\|w\|_\infty,\quad D=J(P)-J(q),\quad
 X=A_P^{-1/2}A_w A_P^{-1/2},\qquad H=\int f\min(|X|^2,|X|).
$$
Since $`\ell(w)=0`$, U1 (6) is unchanged except for the pressure term $`-\sum c_n w(Z_n)`$ in $`-D`$. In detail,
$$
 \begin{split}
 -D={}&-\sum c_n w(Z_n)
     +\int f(q^{-m}-P^{-m}+mP^{-m-1}w)\\
     &+\int(q^{-m}-P^{-m})DF(A_P)[A_w]
      -\int q^{-m}\{f+DF(A_P)[A_w]-F(A_q)\}.
 \end{split}                                                            \tag{14}
$$
The last gap controls $`H`$ by strict tangent separation at the identity, the scalar term costs $`O(s_0^2)`$, and the mixed term is bounded in absolute value by half the last integral's magnitude plus $`O(s_0^2)`$ using $`\eta=o(1)`$ on $`|X|>1`$. Therefore
$$
                   D\ge c_1\{\textstyle\sum w(Z_n)+H\}-C_1 s_0^2.         \tag{15}
$$

Suppose the uniform estimate $`D\ge c_2 s_0^2`$ fails near the base. Take a sequence $`q\to p,\ z\to0`$ with $`s_0>0,\ D\le o(s_0^2)`$. Then $`k\to0`$. For $`v=w/s_0`$, split $`A_v=B_2+B_1`$ according to $`|X|\le1`$ and its complement. Equations (13)–(15) give
$$
             \int r^{4-m-a}|B_2|^2\le C_2,\qquad
                  \int r^{2-m}|B_1|\le C_2 s_0,\qquad
             \sum w(Z_n)=O(s_0^2).                                      \tag{16}
$$
The weights are bounded below. Integration by parts with $`-\Delta_S v=m v-\operatorname{tr}A_v`$ yields $`\|\nabla v\|_2^2\le C_3(1+\eta)`$, so a subsequence tends strongly in $`L^2`$ and weakly in $`H^1`$ to $`v_*`$, of norm one in $`L^2`$ and with $`\ell(v_*)=0`$. On compact free patches the $`B_2`$ converge weakly along a subsequence in $`L^2`$ to $`A_{v_*}`$. Exhaustion and uniform convergence of the weights on these patches, using continuous choices away from contacts, give the weighted $`L^2`$ bound for the limit at the old poles.

For the additional energy conditions at a pole, work with the moving chart representatives $`v(Z_n+x)`$. Their Euclidean Hessian is a bounded invertible pullback of $`A_v`$ up to a scalar with bounded inverse by B1 §2. For each fixed annulus in $`x`$ they converge strongly in $`L^2`$ and weakly in $`H^1`$ to $`v_*(n+x)`$. This follows from the uniform chart bounds, the already proved strong $`L^2`$ convergence and continuity of translation on the fixed limit, identifying weak derivatives distributionally. The dyadic argument of U1 §3 now applies. To recall its needed estimates, let $`R_j=2^{-j}R_0`$, and $`a_j,b_j`$ be the means of value and gradient on $`R_j/4<|x|<R_j`$. With $`e_j`$ the weighted $`L^2`$ norm of the transformed small tensor there and $`s_0 d_j`$ the weighted $`L^1`$ norm of the large tensor, $`\sum(e_j^2+d_j)\le C_4`$. Two $`L^1`$ Poincaré bounds and comparison on overlaps give
$$
 |a_j-a_{j+1}|+R_j|b_j-b_{j+1}|
       \le C_5\{R_j^h(e_j+e_{j+1})+s_0(d_j+d_{j+1})\},
$$
and the mean absolute deviation from $`a_j+b_j\cdot x`$ is $`O(R_j^h e_j+s_0 d_j)`$. Since $`v(Z_n)=O(s_0)`$, telescoping bounds $`|a_j|\le C_6(R_j^h+s_0)`$. The obstacle $`v(Z_n+x)\ge-C'R_j^a/s_0`$ bounds
$$
             |b_j|\le C_7(R_j^{h-1}+s_0/R_j+R_j^{a-1}/s_0).
$$
At $`R_J\asymp\sqrt{s_0}`$ this goes to zero. Telescoping back to any fixed $`j`$ and passing to the limit gives $`O(R_j^h),O(R_j^{h-1})`$ for the limiting means, respectively. Both traces thus vanish. For the limit itself two $`L^2`$ Poincaré bounds, now with just the weighted $`L^2`$ Hessian, give the square summability of the means divided by $`R_j^h,R_j^{h-1}`$ via convolution with the two summable geometric sequences, as in U1 §3. Hence $`v_*\in\mathcal E`$.

Divide (14) by $`s_0^2`$. The scalar term tends to the corresponding term of $`Q(v_*,v_*)/2`$ by strong convergence. The mixed part on $`|X|>1`$ tends to zero by $`O(\eta H/s_0^2)`$. For $`|X|\le1`$ use the weak local pairing in U1 §4. Its tails near each old pole are uniformly negligible in the iterated limit, since by (16) and $`|DF(A_P)|\le C r^{2-m}`$ the bound on any such region $`U`$ is $`C_8(\int_U r^{a-m}v^2)^{1/2}`$, and $`v`$ converges strongly in $`L^2`$. For the nonnegative determinant gap, restrict to compact free patches, retain $`|X|\le\epsilon`$ there and take the weak quadratic lower bound by Taylor expansion and (16). The discarded normalized tensors have local $`L^1`$ norm $`O_\epsilon(s_0)`$ by (15). Then send $`\epsilon`$ to zero and exhaust the free part as in U1 §4. Dropping the nonpositive pressure in (14) gives
$$
          0\le\limsup(-D/s_0^2)\le Q(v_*,v_*)/2\le0 .
$$
This forces $`v_*\in L`$, impossible since $`\ell(v_*)=0,\ \|v_*\|_2=1`$.

Consequently $`s_0^2+\sum w(Z_n)+H\le C_9 D`$. In particular $`A_w`$ splits into terms of $`L^2`$ norm $`O(\sqrt D)`$ and $`L^1`$ norm $`O(D)`$. The same integration by parts gives $`\|\nabla w\|_2^2\le C_{10}D`$. Uniform semiconvexity gives $`\operatorname{Lip}(w)\le C_{11}\sqrt\eta`$. U1 §6's averaged Green estimate on the fixed sphere now gives $`D\ge c_3\Phi_m(\eta)`$ with uniform constants. For clarity, at radius $`\rho=c_4\sqrt\eta`$ about an absolute maximum the sign is constant and $`|w|\ge\eta/2`$. The averaged kernel for $`-\Delta_S`$ has sup norm $`O(\rho^{2-m})`$ and $`L^2`$ norm $`O(1)`$, $`O(\sqrt{1+|\log\rho|})`$, $`O(\rho^{2-m/2})`$ in the three dimension ranges. Pairing with the split Laplacian and adding the mean gives the asserted orders.

Finally approximate any rough feasible gauge from above by smooth rotation averages plus a small constant times the Euclidean norm as in U1 §5. This preserves all inequalities $`\lambda_n\cdot X\le q(X)`$, has almost everywhere convergence of the Hessian densities and uniform convergence of gauges. Thus Fatou gives the needed upper limit for the deficits in (3), since the comparison parameters converge as well. Uniform convergence, lower semicontinuity of the gradient norm and convergence of the contact evaluations, including the moving centers, give (3). This proves M2, since a global maximizer here must equal its matched feasible reference and be critical in the open $`k`$-family.

## 6. All global maximizers and the moving-wall value

The walls for small $`z`$ are between $`(1-C'|z|)K`$ and $`(1+C'|z|)K`$ by the facet inequalities and a uniform outer bound. Hence $`A(z)=A(0)+O(|z|)`$ by monotonicity and homogeneity of degree $`m(1-\beta)`$. Compactness and upper semicontinuity of affine area in a fixed containing ball show that every Hausdorff limit of maximizers along $`z\to0`$ is in $`\mathcal M(0)`$. The latter family is compact with a common inner ball centered at zero, by the original symmetry and compactness. Near this family gauge distance and Hausdorff distance are uniformly comparable.

At each base point take a small closed parameter ball in $`k`$ within M1 and a smaller neighborhood of that point in gauges within M2, so the measured moments in the neighborhood lie in the interior of the ball. A finite subcover of $`\mathcal M(0)`$ suffices for all sufficiently small $`z`$ by the preceding limit argument. Each represented body is feasible. This proves (4), including that all maximizing parameters represent global maximizers, and the zero-kernel assertions. Any such maximizing parameter, even on a chosen artificial ball boundary, has $`\Lambda=0`$ by feasibility on an open enlargement.

For right directional derivatives, test with a fixed maximizing parameter for a lower bound. For the upper bound take maximizing parameters at the displaced walls and pass to a convergent subsequence in the finite union of compact parameter balls. Its limit maximizes at the given wall by continuity. Uniform first-order Taylor expansion in $`z`$ gives the maximum of the derivatives as asserted, also when the directions tend to a fixed direction.

At $`z=0`$, for every $`k`$ in these balls one has $`y_n=0`$ and both $`c_n`$ and $`R_n`$ common over $`n`$, with $`R_n`$ scalar. Their analytic parameter bounds thus give $`y_n=O(|z|)`$, $`\rho_n=1+O(|z|)`$, differences of the $`c_n`$ of order $`O(|z|)`$ and traceless parts of $`R_n`$ of order $`O(|z|)`$. At a maximizing parameter, test (2) with $`P`$ and use $`\Lambda=0`$ and homogeneity. This gives
$$
                        \sum c_n\rho_n=m(1-\beta)A(z).
$$
Thus $`c_n=c_0+O(|z|)`$, and its formula determines $`\det R_n`$ to $`O(|z|)`$ of the common value at the old maximizers, since $`2\beta-1\ne0`$. The matrices are uniformly positive, and the traceless bounds therefore give (5)'s matrix estimate. For the value, a fixed maximizing parameter at zero gives the stated Taylor lower estimate. A maximizing parameter at $`z`$ gives the upper estimate by Taylor expansion back to zero, since its derivative there at the moving endpoint $`z`$ is $`-c_0\sum n\cdot\dot z_n+O(|z||\dot z|)`$ by (2). The second derivatives of the finite list of area functions are bounded on the chosen parameter sets. This proves M3.

## 7. Inputs and normalization tests

* Note [B1](B1-AnalyticAll.md), B1–3 and §§2–5. In particular full weak kernel invariance and coercivity at the original wall, cylinder coefficients, gauge chart integrals and radial stress. Note [K1](K1-Coefficients.md), §2 for the model and all angular degrees of the indicial polynomial. The common coefficient and free curvature at the base are as used in B1, from Note [H1](H1-ContactAll.md), H1, and Note [G1](G1-FreeRegularity.md), G2 via §2A.
* Note [U1](U1-StabilityAll.md), U2 proof §§2–6, including the small and large Hessian splitting, dyadic exclusion of affine traces, smooth approximation and Green estimate. Its fixed-wall conclusion is not assumed for the moving problem. Note [Compactness](Compactness.md), §1 upper semicontinuity and attainment in a fixed compact wall, weight one.
* To check the anisotropic normalization, take an invertible linear map $`B`$ close to the identity and $`K(z)=BK`$ with $`\lambda_n=B^{-T}n`$. The body $`BM`$ is optimal by affine scaling. Here $`\rho_n=1/(n\cdot Bn)`$, $`Z_n=\rho_n Bn`$. From $`p(B^{-1}X)`$, the leading term in (1) at $`Z_n`$ is $`C\rho_n^{1-a}|\pi_{n^\perp}B^{-1}x|^a`$. The determinant of the restricted projected map on $`n^\perp`$ is $`1/(\rho_n\det B)`$ by the cofactor formula. Inserting this into (2) gives $`c_n\rho_n=c_0(\det B)^{1-2\beta}`$, consistent with the area scaling. For a translation by $`t`$, $`\rho_n=1/(1+n\cdot t)`$, $`Z_n=\rho_n(n+t)`$. The gauge satisfies $`q(X)=p(X-q(X)t)`$. Expanding at $`Z_n+x`$ gives the leading term $`C\rho_n^{2-a}|x|^a`$, hence $`c_n=c_0\rho_n^{-2}`$ and $`\sum c_n\rho_n=Nc_0`$. These checks use the degree-one chart normalization rather than unit directions at the displaced contacts.

No uniqueness or vanishing of the kernel at the original wall is proved. In particular the finite-dimensional reduction (4) retains all global maximizers. Analyticity of the moving-coordinate gauges does not assert such analyticity across motion of a contact in fixed spatial coordinates.

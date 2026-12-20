# Note N1. No containment among four-dimensional cube maximizers

## 1. Statement

Let $`\mathcal M`$ be the family of all global maximizers of generalized affine surface area among nonempty compact convex subsets of $`[-1,1]^4`$. Write $`h_M`$ for the support function of $`M`$, $`E=\{\pm e_i\}_{i=1}^4`$ and $`D=\mathbb S^3\setminus E`$.

**N1.** There is a finite $`U\subset D`$ and $`c>0`$ such that, for every ordered pair $`M,N\in\mathcal M`$,
$$
                   \max_{u\in U}(h_N(u)-h_M(u))\ \ge\ c\, d_H(M,N).         \tag{1}
$$
In particular distinct maximizers are incomparable by inclusion. Both signs of support difference occur away from the contact normals, with a uniform lower bound on each magnitude relative to Hausdorff distance. $`U`$ may be taken from any prescribed dense subset of $`D`$.

This strengthens the local crossing in Note [O1](O1-Crossing.md) to all distances. The key step concerns the sign at **every zero** of a Dirichlet eigenvalue along the support segment. The intermediate bodies need not be stationary. No uniqueness or effective size of $`U`$ follows.

## 2. Forms on a fixed space

Set $`Hq=\nabla_S^2q+q I`$ in the round metric. Write $`h=h_M,\ k=h_N,\ \delta=k-h`$ and put
$$
           h_t=h+t\delta,\qquad A_t=Hh_t,\qquad C_t=\operatorname{cof} A_t,
                        \qquad 0\le t\le1 .
$$
Write $`r`$ for distance to the nearest pole on disjoint small caps and replace it by a function comparable to one on the remaining core. Use round area in all integrals over $`D`$.

The inputs from Note [O1](O1-Crossing.md) §2 are real analyticity and positive definite $`Hh,Hk`$ on $`D`$, and
$$
 A_t\asymp r^{-5/7}I,\qquad C_t\asymp \rho I,\qquad
                  \rho=r^{-10/7},\qquad \delta=O(r^{9/7}).                 \tag{2}
$$
The bounds follow along the segment by positivity and linearity of $`A_t`$. The coefficients of the polynomial $`C_t`$ in $`t`$ are $`O(\rho)`$. For $`t=0,1`$ the functions $`a_t=(\det A_t)^{-1/5}>0`$ satisfy
$$
          C_t:Ha_t=0,\qquad a_t=O(r^{3/7}),\quad
                                  |\nabla a_t|=O(r^{-4/7}).                 \tag{3}
$$
The cofactor $`C_t`$ is divergence free, by the spherical Codazzi calculation in that same input.

Let $`V`$ be the completion of $`C_c^\infty(D)`$ for the norm given by
$$
             \|v\|_V^2=\int \rho (|\nabla v|^2+v^2),\qquad
             \|v\|_0^2=\int\rho v^2 .
$$
Then $`\int\rho r^{-2}v^2\le C\|v\|_V^2`$. Indeed in polar coordinates on one cap use a fixed outer cutoff. For a smooth function $`w`$ vanishing near both ends of a radius the one-dimensional estimate is
$$
           \int r^{-10/7} w^2\,dr
                   \le(14/3)^2\int r^{4/7}|w'|^2\,dr .
$$
Integrate the derivative of $`r^{-3/7}`$ and use Cauchy–Schwarz. The polar Jacobian is comparable to $`r^2`$. Density gives the assertion on $`V`$, and the embedding into $`L^2(\rho)`$ is compact by ordinary interior Rellich compactness and the resulting $`O(\epsilon^2)`$ bound for squared mass in $`r<\epsilon`$ on bounded sets. Elements of $`V`$ can be multiplied by cutoffs $`\chi_\epsilon`$ which are zero for $`r\le\epsilon`$, one for $`r\ge 2\epsilon`$, with derivative costs $`O(\epsilon^{-1}),O(\epsilon^{-2})`$. These cutoffs approach the identity strongly on $`V`$ by the same weighted estimate and absolute continuity of the integrals.

Define
$$
      B_t(v)=\int\{(\operatorname{tr}C_t)v^2-C_t[\nabla v,\nabla v]\},
      \qquad \lambda(t)=\sup_{\|v\|_0=1,\ v\in V} B_t(v).
$$
The supremum is achieved. Indeed $`B_t(v)\le C\|v\|_0^2-c\|v\|_V^2`$ by (2), and a fixed normalized compact test gives a uniform lower bound for $`\lambda`$. Weak convergence in $`V`$ of a subsequence of a maximizing sequence gives strong convergence in $`L^2(\rho)`$ and upper semicontinuity of $`B_t`$. The same argument gives the following stability. If $`t_j\to t`$, normalized maximizers $`v_j`$ for these parameters have a subsequence converging strongly in $`V`$ to a normalized maximizer at $`t`$, and $`\lambda(t_j)\to\lambda(t)`$. In fact $`B_{t_j}-B_t`$ tends to zero uniformly on bounded sets of $`V`$. Testing with a maximizer at $`t`$ gives the lower limit, hence equality in the upper limit and convergence of the $`C_t`$-weighted gradient norms. Uniform ellipticity relative to $`\rho`$ then yields strong convergence.

At both endpoints $`\lambda(t)=0`$. For (3) gives $`a_t\in V`$ by cutting it off near the poles, with gradient and cutoff costs in the squared norm $`O(\epsilon^{3/7})`$. Integration by parts in (3) first with compact tests and then by density yields $`B_t(a_t)=0`$. For compactly supported $`v`$, subtraction of the equation tested with $`v^2/a_t`$ gives
$$
                  B_t(v)=-\int a_t^2 C_t[\nabla(v/a_t),\nabla(v/a_t)]
                           \le0 .
$$
The upper bound extends to all of $`V`$.

## 3. Every zero would cross in the same direction

Suppose $`M\subsetneq N`$. Then $`\delta\ge0`$, and $`\delta>0`$ on a dense open subset of $`D`$ by real analyticity and connectedness. Fix any $`t`$ with $`\lambda(t)=0`$. Every normalized maximizer $`v`$ at $`t`$ satisfies $`C_t:Hv=0`$ weakly on $`D`$ by the variational equation and divergence freedom. It is smooth there by interior elliptic regularity.

For a **fixed** compactly supported smooth $`w`$, put $`A=A_t,\ R_w=A^{-1/2}(Hw)A^{-1/2}`$. Then
$$
 \dot B_t(w)=
       6\int w[Hw,H\delta,A]
       =6\int\delta[Hw,Hw,A]
       =\int \delta\det A\big\{(\operatorname{tr}R_w)^2-|R_w|^2\big\}.       \tag{4}
$$
Here $`[\,\cdot,\cdot,\cdot\,]`$ is the trilinear polarization of determinant, normalized by $`[A,A,A]=\det A`$, and $`|\cdot|`$ is the Frobenius norm. The first equality differentiates $`3\int w[Hw,A_t,A_t]`$. The second uses the polarized divergence-free identity Note [O1](O1-Crossing.md) (7) with compact support provided by $`w`$. The last follows by taking the second derivative of $`\det(A+sHw)`$ at zero.

Apply (4) to $`w=\chi_\epsilon v`$. The left hand side tends to $`\dot B_t(v)`$ by continuity on $`V`$. Since $`\operatorname{tr}R_v=0`$, only cutoff errors appear in the positive trace-square term. By (2) its integral is at most
$$
     C\int_{\epsilon<r<2\epsilon}\!
          r^{4/7}\big(r^{-2}|\nabla v|^2+r^{-4}v^2\big)
        = C\int_{\epsilon<r<2\epsilon}\!
          \rho\big(|\nabla v|^2+r^{-2}v^2\big)\longrightarrow0 .
$$
In fact $`\delta\det A\,|A^{-1}|^2=O(r^{9/7-15/7+10/7})`$. The other term has the favorable sign everywhere, so by Fatou
$$
              \dot B_t(v)\le-\int \delta\det A\,|R_v|^2<0.                 \tag{5}
$$
For strictness, equality to zero of the integral would give $`Hv=0`$ throughout $`D`$ by density and continuity. The degree-one extension would then have zero Hessian on the connected open cone over $`D`$, so $`v`$ would be the restriction of a linear form. The weighted estimate $`\int\rho r^{-2}v^2<\infty`$ forces that form to vanish at each $`e_i`$, hence identically. This contradicts normalization.

Consequently, whenever $`s>0`$ is sufficiently small and the parameters are available,
$$
                     \lambda(t-s)>0,\qquad \lambda(t+s)<0.                \tag{6}
$$
For the left inequality use $`B_{t-s}(v)`$ as a lower bound and (5). If the right fails along $`s_j\downarrow0`$, use normalized maximizers $`v_j`$ at $`t+s_j`$. After extracting a subsequence they converge strongly in $`V`$ to a normalized maximizer $`v_*`$ at $`t`$. Then
$$
           0\le B_{t+s_j}(v_j)\le s_j \dot B_t(v_j)+O(s_j^2)
$$
since $`B_t(v_j)\le0`$, and division by $`s_j`$ contradicts (5) at $`v_*`$. No simplicity of an eigenvalue or differentiability of $`\lambda`$ is needed.

Now (6) at $`t=0`$ gives strict negativity immediately to the right. By continuity and the zero at 1 there is a first subsequent zero. It has negative values immediately on its left, contradicting (6). This rules out containment of distinct members of $`\mathcal M`$.

## 4. Finite tests, checks and limits

For distinct ordered pairs put $`f_{M,N}=(h_N-h_M)/d_H(M,N)`$. The closure of these functions in $`C(\mathbb S^3)`$ is compact and every member has both signs on $`D`$. Indeed the maximizing family is compact. When the limiting distance is positive this follows directly from support convergence and §3, using both orders. When it vanishes use Note [O1](O1-Crossing.md) §4, which gives uniform subsequential convergence of normalized differences and strict values of both signs off $`E`$. Each function in the closure is strictly positive somewhere on any prescribed dense subset of $`D`$. The resulting open sets of functions positive at one such fixed point cover the closure. A finite subcover and compactness give (1), with the empty case immediate.

As sign checks, $`R=\operatorname{diag}(-2,1,1)`$ gives the factor $`-6`$ in (4), while $`R=I`$ gives $`+6`$. The trace-zero condition at a zero of $`\lambda`$ is essential. The weighted space matters too. Without removing pole values, linear forms give invariant zero modes for the cofactor operator and cannot satisfy (5). Finally, supports with equal poles can cross, and nothing in (4) for a sign-changing difference gives this argument a strict sign.

The single input is Note [O1](O1-Crossing.md), §§2–4 and O1, within the 4D cube scope. The previous separated-pair tests O2 were only necessary conditions.

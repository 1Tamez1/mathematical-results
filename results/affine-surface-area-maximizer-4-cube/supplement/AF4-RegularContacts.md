# Note AF4. Regular pressure contacts and a quantitative comparison for feasible maps

## 1. Statements

Put $`m=d-1\ge2,\ \beta=1/(m+2),\ b=m\beta,\ k=db`$. Use generalized affine area $`d\nu=\kappa_M^\beta\,dS`$, $`\Omega=\Omega(M)=\int d\nu`$, and the affine-area centroid $`c_\nu=\int x\,d\nu/\Omega`$. Let $`M\subseteq K`$ be compact convex bodies with interior. Suppose $`M`$ is **first-order stationary** in $`K`$ as in [AF3, F7](AF3-FlowStationarity.md), i.e. (2) there. This includes every global maximizer. In particular $`\Omega>0`$. Use $`r\mathbb B\subseteq M\subseteq R\mathbb B`$ about an interior origin with $`0<r<R`$. Unless indicated, positive constants may depend only on $`m,r,R`$. Use Euclidean matrix norms. Write $`h=h_M,\ P=P_M`$ for the support and gauge, and $`\lambda=\lambda_M`$ for the nonnegative support pressure. It is carried by $`h=h_K`$. A regular point is one with a unique outer unit normal.

**F10.** Let $`\gamma`$ be **any** lift satisfying [AF3, (4)](AF3-FlowStationarity.md) at the given origin. Thus its first marginal is $`\lambda`$, and $`n\cdot x=h(n)`$ with $`x\in M`$. For all sufficiently small $`t>0`$,
$$
 \int \sup_{|y|\le t}
       \left[P(x+y)-1-\frac{n\cdot y}{h(n)}\right]\,d\gamma(n,x)\le C t^2.     \tag{1}
$$
In particular $`\gamma`$-almost every pair has $`x`$ regular for **both** $`M`$ and $`K`$. At an atom $`n`$ of mass $`a=\lambda(\{n\})>0`$, the conditional barycenter $`x_n`$ of $`x`$ is a contact point with an interior ball of $`M`$ tangent there of radius at least $`c a`$. Each such lift satisfies
$$
           \int x\otimes n\,d\gamma=b\Omega I,\qquad
           \int h(n)x\,d\gamma=m\Omega c_\nu .                                \tag{2}
$$
One can select at most $`d^2+2d`$ regular contacts with positive weights retaining (2), $`\int n\,d\gamma=0`$ and $`\int h\,d\gamma=k\Omega`$. The selected finite measure need not retain the marginal or AF3 (4).

**F11.** For any affine map $`x\mapsto Ax+u`$ sending $`M`$ into $`K`$,
$$
                   d-\operatorname{tr}A\ge c(\|A-I\|^2+|u|^2).               \tag{3}
$$
No invertibility or symmetry of $`A`$ is needed. The exponent two cannot be decreased in general.

More generally let
$$
 {\mathsf P}=\begin{pmatrix}A&u\\ \ell^t&1\end{pmatrix},\qquad
 R_{\mathsf P}(x)=\frac{Ax+u}{1+\ell\cdot x},\quad
 G=d-\operatorname{tr}A+(d+1)\ell\cdot c_\nu .
$$
Suppose the denominator is positive on $`M`$ and $`R_{\mathsf P}(M)\subseteq K`$. Write $`Z(n)=(n,-h(n))`$,
$$
 {\cal D}_M=\{B:\ B^t Z(n)\in\mathbb R Z(n)\ \text{for all }n\in\operatorname{supp}\lambda\}.
$$
Then $`G\ge0`$, and
$$
        \int |({\mathsf P}^t Z)\wedge Z|\,d\lambda\le C\sqrt G,\qquad
        G\ge c_M\operatorname{dist}({\mathsf P},{\cal D}_M)^2 .              \tag{4}
$$
The wedge norm is the area of the parallelogram, and $`c_M>0`$ in the second estimate may depend on $`M`$ and the chosen origin. Equality $`G=0`$ holds exactly when $`{\mathsf P}\in{\cal D}_M`$. This space contains nonscalar matrices exactly when the pressure vectors $`Z(n)`$ can be divided into two nonempty families spanning complementary subspaces. Invertible feasible matrices with $`G=0`$ act by projective automorphisms of
$$
            K_*=\{x:n\cdot x\le h(n)\ \text{for all }n\in\operatorname{supp}\lambda\}.
$$
This need not be the specified wall.

**F12.** The projective comparison (A1), its affine specialization (A2) and the gap (A5) of [AP1](AP1-Projection.md) hold for this $`M`$ against all the competitors there. If $`N\subseteq K`$ belongs to the class $`{\cal S}`$ of AF3 and $`\Omega(N)\ge\Omega(M)`$, then a relation $`\pi N=A_0\pi M+u_0`$ along any line, with all eigenvalues of $`A_0`$ real and positive, forces $`N=M`$ and $`A_0=I,\ u_0=0`$. In particular this applies to two stationary bodies in the same wall, exchanging their roles if needed. The strict projective centroid test (A3) extends to distinct $`M,N`$ under this same one-sided area hypothesis and the projective assumptions there.

These are restricted comparisons. No projection relation or affine relation between arbitrary maximizing bodies is presumed.

## 2. Translation test and the moments

For the gauge $`Q`$ of any sufficiently close body $`V`$ the first inequality of AF3 (5) gives
$$
   \Omega(V)-\Omega(M)\le
      -\int h(n)(Q(x)-1)\,d\gamma(n,x)+C d_H(M,V)^2.                         \tag{5}
$$
The bound uses $`|M\triangle V|\le C d_H(M,V)`$. The mass of $`\lambda`$ is uniformly bounded because $`\int h\,d\lambda=k\Omega`$. The area is bounded above by the ordinary area and total curvature bounds and below by the uniform lower bound on the ordinary area density in AF3 §3.

Take $`V=M-y`$. At $`x\in\partial M`$, $`Q(x)=P(x+Q(x)y)`$ and $`Q(x)=1+O(|y|)`$ uniformly. Thus $`Q(x)=P(x+y)+O(|y|^2)`$ by the gauge Lipschitz bound. Since the affine area is unchanged and $`\int n\,d\lambda=0`$, (5) shows that the integral of the bracket in (1) at fixed $`y`$, first weighted by $`h(n)`$, is $`O(|y|^2)`$. The bracket is nonnegative by the supporting linear form $`n/h(n)`$ of the gauge, so the weight can be removed. Bound the supremum by the sum of the values at the vertices of $`[-t,t]^d`$, by convexity and nonnegativity. This proves (1).

Divide by $`t`$ and take one-sided derivatives along the positive and negative coordinate vectors. Fatou shows that every subgradient of $`P`$ at $`x`$ has all coordinates equal to those of $`n/h(n)`$ for $`\gamma`$-almost every pair. This is precisely regularity of $`M`$ at $`x`$. Any normal of $`K`$ at that point is also a normal of $`M`$, and $`n`$ supports both.

At an atom of mass $`a`$, $`x_n`$ lies on the contact face by convexity. Jensen applied to (1) gives
$$
              P(x_n+y)\le 1+n\cdot y/h(n)+C|y|^2/a .
$$
For any unit $`v`$, put $`w=v/h(v)-n/h(n)`$. Test $`P(x_n+y)\ge v\cdot(x_n+y)/h(v)`$ at $`y=\delta a w`$ with small fixed $`\delta>0`$, possible uniformly by the mass bound. Then
$$
     h(v)-v\cdot x_n\ge c a|w|^2\ge c' a(1-v\cdot n).
$$
The last step uses the Lipschitz bound for radial normalization on this annulus. This is exactly the claimed tangent ball condition.

For a real matrix $`L`$ and vectors $`z,p`$ use the signed projective perturbations
$$
       T_t(x)=\frac{(I+tL)x+t z}{1-t p\cdot x},\qquad
       V(x)=Lx+z+(p\cdot x)x .
$$
For small signed $`t`$ let $`Q_t`$ be the gauge of $`T_t M`$, with $`Q_t(x)=1+O(|t|)`$ on $`\partial M`$. Since $`Q_t(x)T_t^{-1}(x/Q_t(x))=x-tV(x)+O(t^2)`$, applying $`P`$ gives
$$
          (Q_t(x)-1)/t\longrightarrow -n\cdot V(x)/h(n)
$$
at the regular contacts just proved. The derivative of $`\Omega(T_tM)`$ is
$$
              b\Omega\,\operatorname{tr}L+m\int p\cdot x\,d\nu .
$$
Indeed factor off the affine map with linear part $`I+tL+t^2 z\otimes p`$ and translation $`t z`$. The preceding radial map $`x\mapsto x/(1-t p\cdot x)`$ subtracts a linear form from the gauge, leaving its determinant density unchanged and multiplying the radial area integrand by $`(1-t p\cdot x)^{-m}`$. This is also the calculation in [RL1, §6](RL1-RollingRadius.md). Using (5) with both signs and dominated convergence equates this derivative to $`\int n\cdot V(x)\,d\gamma`$, proving (2).

Weight $`\gamma`$ by $`h/(k\Omega)`$ to obtain a probability and put $`X=x,\ Y=n/h(n)`$. Then
$$
           \mathbb EY=0,\quad\mathbb EX=c_\nu/\alpha,\quad
                       \mathbb E[X\otimes Y]=I/d,\qquad \alpha=(m+1)/(m+2).
$$
Its moment vector is a convex combination of at most $`d^2+2d`$ moment vectors of regular contacts. Indeed a bounded random vector has expectation in the convex hull of its values on any full-probability set. It lies in the closed convex hull, and if on a relative supporting hyperplane there the vector lies on that hyperplane almost surely, allowing dimension reduction. Otherwise use that a convex set contains the relative interior of its closure. Apply Carathéodory to the triples, whose matrix component has trace one, and undo the weighting. This gives the finite assertion, with the regularity and prescribed pressure lift refining the contact calculation of Contact (C1)–(C3).

The support of $`\lambda`$ positively spans $`\mathbb R^d`$, by the zero first normal moment and the full rank in (2). In particular $`K_*`$ is bounded. In fact for $`y\in K_*`$, the nonnegative weight $`1-Y\cdot y`$ has expectation one, and $`\mathbb E[(1-Y\cdot y)X]=c_\nu/\alpha-y/d\in M`$. This gives a uniform outer bound on $`K_*\supseteq K`$.

## 3. Quantitative affine and projective comparison

The coefficients of any matrix in F11 are uniformly bounded. Positivity on the inball gives $`|\ell|\le1/r`$, and $`|Ax+u|\le C(1+\ell\cdot x)`$ there by the bound on $`K`$. For the contact pairs define
$$
       B_n=A^t n-h(n)\ell,\qquad
       \delta=h(n)-n\cdot u-B_n\cdot x .
$$
Then $`\delta\ge0`$, since $`B_n\cdot z\le h(n)-n\cdot u`$ for every $`z\in M`$ at pressure normals. By (2),
$$
                       \int\delta\,d\gamma=b\Omega G .
$$
For $`y\perp n,\ |y|\le t`$, test that inequality at $`z=(x+y)/P(x+y)`$. This gives
$$
    B_n\cdot y\le \delta+(h(n)-n\cdot u)(P(x+y)-1).
$$
The coefficient is bounded and nonnegative by testing at zero. Take the supremum and integrate using (1). Thus
$$
         t\int |\Pi_{n^\perp}B_n|\,d\lambda\le C(G+t^2).
$$
Take $`t=\sqrt G`$ for $`G>0`$ small, let $`t\downarrow0`$ for $`G=0`$, and use uniform bounds otherwise. Writing $`a_n=B_n\cdot n`$, we have
$$
   \int \big(|\Pi_{n^\perp} B_n|+|h(n)(1-a_n)-n\cdot u|\big)\,d\lambda
                          \le C\sqrt G,                                     \tag{6}
$$
by the preceding bound, the formula for $`\delta`$ and boundedness of $`x,G`$. The integrand bounds a constant multiple of $`|{\mathsf P}^t Z\wedge Z|`$ since it controls the difference of $`{\mathsf P}^t Z`$ from $`a_nZ`$. This proves the integral estimate of (4). For fixed $`M`$, the integral of the wedge norm is a continuous seminorm of the matrix with kernel $`{\cal D}_M`$, so finite dimensionality gives the second assertion of (4). Conversely, membership of the matrix in $`{\cal D}_M`$ makes $`\delta=0`$ on pressure contacts, so gives $`G=0`$.

For affine maps the seminorm controls $`\|A-I\|+|u|`$ uniformly. Otherwise take a sequence of bodies with the prescribed bounds and pass to a Hausdorff limit $`M_0\in{\cal S}`$ by closedness. Their pressures converge weakly to the pressure at $`M_0`$ by AF3 F8 and the mass bound. Normalize the differences from the identity by $`\|A-I\|+|u|`$ and take a converging subsequence. By uniform support convergence there would be a nonzero matrix
$$
                  H=\begin{pmatrix}L&z\\0&0\end{pmatrix}
                       \quad\text{in }{\cal D}_{M_0}.
$$
Thus on the limiting pressure support $`L^t n=a_n n,\ n\cdot z=-a_n h_{M_0}(n)`$ for bounded real $`a_n`$. The affine maps $`x\mapsto x+t(Lx+z)`$ preserve the corresponding bounded $`K_*`$ onto itself for both signs of small $`t`$. Indeed the residual of each defining inequality is multiplied by $`1+t a_n>0`$, and the maps are invertible. Hence $`\det(I+tL)\equiv1`$ as a polynomial. Since the normals span and are eigenvectors of $`L^t`$, all eigenvalues vanish and $`L=0,z=0`$, a contradiction. This proves (3). Small plane rotations of a unit ball in itself have $`d-\operatorname{tr}A=\|A-I\|_{\rm F}^2/2`$ for the Frobenius norm, checking the order.

The lifted vectors $`Z`$ span $`\mathbb R^{d+1}`$ since $`\int Z\,d\lambda=(0,-k\Omega)`$ and the normals span. Therefore the transpose of any matrix in $`{\cal D}_M`$ has a real eigenbasis. A nonscalar such matrix partitions the lifted vectors by one eigenspace and the remaining eigenspaces, giving complementary spans. Conversely two such spans allow distinct scalar actions on them for the transpose. For an invertible feasible equality map, all eigenvalues on the lifts are positive. Indeed $`B_n=a_n n`$ and $`h-n\cdot u=a_n h\ge0`$, and zero is excluded by invertibility. The cone cut out by $`Z(n)\cdot(x,t)\le0`$ on the pressure support has every nonzero point at $`t>0`$, by integrating the inequalities and using positive spanning. Its section at $`t=1`$ is $`K_*`$. Since the matrix and its inverse preserve the cone, the projective map is defined on $`K_*`$ and maps it onto itself.

## 4. Projection comparisons

Use the notation of AP1 for this paragraph, where the matrix acts on the **base**. Its §2 constructs a feasible path with Hausdorff change $`O(t)`$ for each fixed parameter $`\gamma>0`$. Therefore the left side of (A5) is nonpositive by stationarity. Every other step of §2 uses just convexity and the graph area formula. This gives (A5), (A1) and (A2) in the stated scope.

If $`\Omega(N)\ge\Omega(M)`$ and the affine base map has real positive eigenvalues, (A2) and the arithmetic-geometric mean inequality in AP1 §5 force equal areas and all base eigenvalues equal to one. The gap (A5) with parameter one vanishes. Both bodies are in $`{\cal S}`$, so AF3 §4 gives positive definite graph Hessians a.e. and AF3 F9 gives local $`W^{2,1}`$ on graph interiors. Strict determinant concavity at a positive definite matrix now forces the two a.e. graph Hessians on each side to agree after pullback. Hence the two height differences are affine distributionally, thus affine functions on the interior by continuity. As in AP1 §5 they agree on the base boundary since the edge fibers are singletons for surface-almost every edge point, by positive curvature surface-a.e. and the cylinder formula. The common full-measure set is dense, and the affine functions extend continuously. Therefore the two differences are one affine function. By closure this realizes $`N`$ as an affine image of $`M`$ by a map of trace $`d`$ with the given base action. Equation (3) forces that map to be the identity.

Finally (A1) with $`\Omega(N)\ge\Omega(M)`$ gives the Jensen bound of AP1 §5 in the same direction. If the denominator of the inverse matrix is nonconstant, strictness follows since the projected affine measure of $`N`$ has full support. Otherwise the relation reduces to the affine case with real positive eigenvalues, already settled. This proves F12.

## 5. Scope

A stationary body may be compared with its enclosing wall using the contact sign, even if it is only known to satisfy the first-order test. The uniform constant in (3) uses fixed ball bounds. The kernel in (4) allows genuinely projective transformations, and preserving $`K_*`$ does not by itself make a transformation feasible in every smaller prescribed wall. Regularity of a point concerns the normal there, allowing more than one point with that normal. We do not infer general stationarity sufficiency or uniqueness.

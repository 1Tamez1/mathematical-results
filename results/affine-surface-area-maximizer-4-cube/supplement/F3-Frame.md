# Note F3. A three-dimensional matrix test on the free boundary of the four-cube problem

## 1. Statements

Use only $`K=[-1,1]^4`$. Let $`A`$ denote the maximum of generalized affine area $`\Omega=\int\kappa^{1/5}dS`$ over all compact convex subsets of $`K`$, assigning zero to thin sets. Write $`\mathcal S`$ for the stationary bodies with interior as in Note [J1](J1-Stationary.md) (1). Thus the limsup of the gain divided by Hausdorff displacement along distinct converging competitors in $`K`$ is nonpositive.

Here is a test of a stationary $`M`$, with no choice of variation required. On the smooth positively curved part of its boundary, use the outer unit normal $`n`$, the position $`x`$, the support $`h`$ and
$$
  H(w)=\nabla^2_{\mathbb S^3}w+wI,\quad B=H(h),\quad s=(\det B)^{-1/5},
  \quad \eta=n/s,\quad \xi=sn+\nabla_{\mathbb S^3}s,\quad g=B/s .
$$
This part corresponds to $`D=\mathbb S^3\setminus\{\pm e_i:1\le i\le4\}`$. Tensor operations below use $`g`$ on the tangent space. Put $`c_i=\eta_i\xi_i`$, so $`\sum_i c_i=1`$. For any $`b\in\mathbb R^4`$ with $`\sum_i b_i=0`$ form the tangent operator and scalar quadratic form
$$
 \begin{split}
 J_b &= \sum_{i=1}^4 b_i\,\operatorname{grad}_g x_i\otimes d\eta_i,\qquad
       L_b=\tfrac12(J_b-J_b^*),\\
 \mathcal D_M(n)[b]&=|b|^2+14\sum_i c_i b_i^2-10(c\cdot b)^2-3|L_b|_g^2 .
 \end{split}                                                            \tag{1}
$$
The endomorphism norm is Hilbert–Schmidt. No sign is imposed on the individual $`c_i`$. Formula (1) uses at most third derivatives of the support. Its domain in $`b`$ has dimension three.

**F1.** If $`\mathcal D_M(n)`$ is positive semidefinite for every $`n\in D`$, the full fixed-wall area Hessian has zero positive index and zero nullity on the energy space of Note [J2](J2-Critical.md). The body is a strict local maximum. Consequently it suffices for uniqueness of the **global** maximizer to prove this pointwise matrix test only at stationary bodies in the band
$$
                            2^{-7/5} A<\Omega(M)<A .                      \tag{2}
$$
It would also suffice to test only the members of (2) that are not local maxima.

**F2.** On a fixed neighborhood of the eight omitted normals, intersected with $`D`$, the form is at least $`\tfrac12|b|^2`$ for **every** $`M\in\mathcal S`$. It has this same bound on fixed neighborhoods of all normals with equally large nonzero components in absolute value and any number of zero components. Thus in F1 one can restrict to a compact part of a single closed chamber away from its vertices.

**F3.** There are a finite set of unit directions $`n_\ell`$ in the *open* chamber $`n_1>n_2>n_3>n_4>0`$, unit vectors $`b_\ell`$ of sum zero and numbers $`r,\delta>0`$ with the following property. At every $`M\in\mathcal S`$ with nonzero positive index or nonzero nullity, some $`\ell`$ has
$$
        \mathcal D_M(n)[b_\ell]\le-\delta
                 \qquad(n\in B_{\mathbb S^3}(n_\ell,r)).                  \tag{3}
$$
The balls can be kept inside the chamber. In particular two distinct global maximizers, with no small-distance assumption, would force (3) at a stationary body strictly below them in (2). The violating body need not be either maximizer.

The new step is a signed sum of squares for the full invariant Hessian, (9) below. It controls arbitrary sign changes of a velocity and uses the individual coordinate reflections. The remaining matrix bound in the interior is open. We do not give an effective list, exhibit a violation or infer uniqueness from a check at the maximizing bodies alone.

## 2. Tangent frames and divergence

We give details to distinguish Euclidean ambient products from the affine metric operations. Let $`d\rho=s\det B\,d\omega`$ be affine area, $`d\omega`$ round area. The Blaschke connections $`\nabla,\nabla^*`$ of Note [OS1](OS1-OneSided.md) §2 are conjugate for $`g`$, preserve $`\rho`$, and give
$$
 \begin{split}
 \partial_i x_{*j}&=x_*(\nabla_i\partial_j)-g_{ij}\xi,\qquad
                 \partial_i\xi=x_*(R\partial_i),\quad R=B^{-1}H(s),\\
 \partial_i\eta_{*j}&=\eta_*(\nabla_i^*\partial_j)-g(R\partial_i,\partial_j)\eta .
 \end{split}                                                             \tag{4}
$$
Here the subscripts on the partial derivatives are local manifold indices. Indeed $`d\eta\cdot dx=g`$, $`\eta\cdot dx=\xi\cdot d\eta=0`$ and $`\eta\cdot\xi=1`$ give the dual equation by differentiation. The pressure is supported on the eight omitted normals and $`\operatorname{tr}R=0`$ on $`D`$, by Note [J1](J1-Stationary.md) and the local support variation as in Note [X1](X1-Transverse.md) §2.

Let $`f`$ be smooth, compactly supported in $`D`$, invariant under all coordinate sign changes. Write
$$
 W=\operatorname{grad}_g f,\quad z=\Delta_g f,\quad
 U=(\nabla W)_0,\quad Y=(\nabla^*W)_0,\quad H_b=(\operatorname{sym}J_b)_0,
 \qquad P=\int g(RW,W)\,d\rho .
$$
A subscript zero means trace-free part. The endomorphisms $`\nabla W,\nabla^* W`$ are self-adjoint with trace $`z`$. Write $`\alpha=4/5,\ \beta=1/5,\ D_z=\int z^2d\rho`$. For the support Hessian $`\mathcal Q`$, use Note [OS1](OS1-OneSided.md) (4)–(5) and the intermediate divergence identity there. They are local calculations integrated with compact support here. They give
$$
 \begin{split}
 -\mathcal Q(sf)/\alpha &= \beta D_z-P+\int f^2 |R|^2 d\rho,\\
 \int |U|^2d\rho&=\tfrac23 D_z+P,\qquad
 \int |Y|^2d\rho=\tfrac23 D_z-2P,\qquad
 \int f R:U\,d\rho=-P .
 \end{split}                                                             \tag{5}
$$

From now on $`i,j`$ refer to the ambient coordinates. Off the coordinate mirrors put
$$
  D_i=d\log|\eta_i|,\quad E_i=\eta_i\operatorname{grad}_g x_i,\quad
  a_i=D_i(W),\quad y_i=D_i(Y E_i),\quad
  \bar a=\tfrac14\sum_i a_i,\qquad b_i=a_i-\bar a .
$$
The $`a_i`$ extend smoothly across the mirrors. The scalar $`d\eta_i(W)`$ is odd under the $`i`$-th reflection and the denominator $`\eta_i`$ has a simple zero there, in normal coordinates. The $`y_i=d\eta_i(Y\operatorname{grad}_g x_i)`$ are smooth as well. This division uses an idea familiar from coordinate reflection inequalities, for instance Cordero-Erausquin, Livshyts and Rotem, [Remarks on the Brascamp–Lieb inequality, v1, §6, p. 34](https://arxiv.org/pdf/2610.34289v1#page=34). No log-concavity or Brascamp–Lieb theorem is being assumed for $`\rho`$.

The dual frame relations give
$$
 \begin{gathered}
 D_i(E_j)=\delta_{ij}-c_j,\qquad \sum_i a_i E_i=W,\qquad
        \sum_i c_i a_i=0,\qquad \sum_i y_i=0,\\
 \operatorname{div}_g E_i=1-4c_i,\qquad
 da_i=(z/3-a_i)D_i+D_i\circ Y-g(RW,\cdot).
 \end{gathered}                                                           \tag{6}
$$
In fact the ambient matrix of pairings of $`d\eta_i,dx_j`$ is $`I-\eta\otimes\xi`$. Use $`\Delta_g x_i=-3\xi_i`$ for the divergence and (4) for $`da_i`$. Integrate the divergence of $`a_i^2E_i`$ and sum. There is no mirror measure because the vector fields extend smoothly. This proves
$$
   2P=\int \left[\frac{2z}{3}\sum_i a_i-\sum_i(1+2c_i)a_i^2
                         +2\sum_i a_i y_i\right]\,d\rho .                  \tag{7}
$$

## 3. Completing the squares

By (6), $`\bar a=-c\cdot b`$ and $`\sum_i a_i y_i=H_b:Y`$. Also
$$
 \operatorname{tr}J_b=-c\cdot b,\qquad
 \operatorname{tr}(J_b^2)=|b|^2-2\sum_i c_i b_i^2+(c\cdot b)^2 .
$$
Indeed $`J_b=\sum b_i E_i\otimes D_i`$, and in the trace of the square the ordered product uses $`D_i(E_j)D_j(E_i)`$. Thus $`|H_b|^2=\operatorname{tr}(J_b^2)-(\operatorname{tr}J_b)^2/3+|L_b|^2`$, so that
$$
          |b|^2+2\sum_i c_i a_i^2-\tfrac34 |H_b|^2
                         =\tfrac14\mathcal D_M(n)[b] .                      \tag{8}
$$
The right side of (7) can now be written as
$$
 \tfrac49 D_z+\tfrac43\int |Y|^2d\rho -
 \int\left[\tfrac43 |Y-\tfrac34 H_b|^2
          +4(\bar a-z/3)^2+\tfrac14\mathcal D_M(n)[b]\right]d\rho .
$$
Finally (5) gives
$$
 -\mathcal Q(sf)/\alpha
   = \int |fR+\tfrac3{10}U|^2d\rho+
       \tfrac{49}{200}\left[\int |Y|^2d\rho-\tfrac{2}{21}D_z\right].
$$
Replacing $`2P`$ in (7) by $`\tfrac23 D_z-\int |Y|^2d\rho`$ yields the promised formula
$$
 \boxed{
 -\frac{\mathcal Q(sf)}{\alpha}=
 \int \left\{
   |fR+\tfrac3{10}U|^2+
   \tfrac{21}{200}\left[
      \tfrac43|Y-\tfrac34 H_b|^2+4(\bar a-z/3)^2+
                          \tfrac14\mathcal D_M(n)[b]\right]
 \right\}\,d\rho .}                                                        \tag{9}
$$
In (9), $`b`$ is the function of $`W`$ defined above. The sufficient test (1) allows all $`b`$ of sum zero.

## 4. Checking the ends and the chamber vertices

At a normal with $`k\ge2`$ nonzero entries of common absolute value, $`\eta,\xi`$ are parallel to $`n`$ by symmetry. Thus $`c_i=n_i^2`$. The tangent space splits into the sum-zero space on those $`k`$ coordinates after changing signs to make them positive, and the space supported on the remaining coordinates. The matrix $`B`$ is scalar on each and has no cross term by the coordinate symmetries. On this tangent space $`d\eta=I/s`$. The compression of $`\operatorname{diag}b`$ preserves the splitting, so $`J_b`$ is self-adjoint. Hence $`\mathcal D_M(n)[b]\ge |b|^2`$, using $`(c\cdot b)^2\le\sum c_i b_i^2`$. The bound on fixed neighborhoods follows by compactness of $`\mathcal S`$ and smooth convergence on free compacta from Note [J1](J1-Stationary.md) §5 and Note [J2](J2-Critical.md) §§2–3. In the latter charts at zero wall change the moment parameters converge with the gauge, and the high Sobolev order on the core suffices for the three derivatives used in (1).

Near the fourth positive contact use $`x=(v,1-u(v))`$, $`r=|v|,\ \theta=v/r`$, $`T=\theta\otimes\theta`$. Write $`q=(\det D^2u)^{-1/5}`$, $`a=9/2`$, $`C=C_M`$ as in Note [J1](J1-Stationary.md) (4). In these coordinates
$$
 \eta=q(\nabla u,1),\quad g=qD^2u,\quad
 q=q_0 r^{-3/2}(1+O_*(r)),\qquad
 g=\gamma (I+\tfrac52 T+O(r)),\quad \gamma=q a C r^{a-2}.
$$
Here $`q_0>0`$ depends on $`C`$. The errors are uniform by that expansion, including the derivatives needed below. Direct differentiation gives
$$
 \frac{D(\eta_1,\eta_2,\eta_3)}{\gamma}=I+T+O(r),\qquad
 \frac{dx_4\otimes d\eta_4}{\gamma}=\tfrac32 T+O(r).
$$
The trace of $`\operatorname{grad}_g x_i\otimes d\eta_i`$ is $`1-c_i`$, so
$$
       c_i=\tfrac37\theta_i^2+O(r)\quad(i\le3),\qquad
       c_4=\tfrac47+O(r).
$$
Put $`B_0=\operatorname{diag}(b_1,b_2,b_3)`$, $`G=I+\tfrac52 T`$. In a $`g`$-orthonormal frame obtained from the positive inverse square root of the metric, $`J_b`$ equals
$$
             G^{-1/2}\big(B_0(I+T)+\tfrac32 b_4 T\big)G^{-1/2}+O(r)|b|.
$$
Its skew part comes from $`(B_0T-TB_0)/2`$ with the two factors $`G^{-1/2}`$. Consequently
$$
            |L_b|^2=\tfrac17 |(I-T)B_0\theta|^2+O(r)|b|^2 .                \tag{10}
$$
The limiting $`c_i`$ are nonnegative and sum to one. Using their variance inequality in (1) gives at least $`(1-3/7-O(r))|b|^2`$, proving F2. The normal charts cover uniform neighborhoods by Note [J1](J1-Stationary.md) (4) and the uniform positive upper and lower bounds on $`C`$.

## 5. Energy and global consequences

Suppose (1) is positive semidefinite on $`D`$. It is positive definite almost everywhere. Indeed its determinant in a fixed basis of the sum-zero space is real analytic on connected $`D`$, positive somewhere by §4, and thus has zero set of measure zero. One can see the null-set assertion by taking at each zero a nonzero derivative of least order, and covering by the countably many regular zero loci of the derivatives of one lower order.

For a compact free gauge variation $`u_0`$, use the support velocity
$$
       \psi(n)=-h(n)(u_0/p)(x(n)/|x(n)|),\qquad f=\psi/s,\quad p=p_M.
$$
By Note [X1](X1-Transverse.md) §2 its gauge Hessian $`Q(u_0,u_0)`$ equals $`\mathcal Q(sf)`$. Compactly supported smooth invariant variations are dense in the invariant energy space by cylindrical cutoffs, smoothing and averaging. By Note [J2](J2-Critical.md) §2 the gauge form is continuous there. Thus (9) gives $`Q\le0`$ on this subspace.

If equality holds at a general invariant vector $`u_0`$, take such an approximating sequence. On every compact subset of $`D`$ avoiding the coordinate mirrors, the corresponding $`f`$'s converge in $`H^2`$, so the integrals of all the nonnegative terms there converge, and all vanish in the limit. In particular $`b=0`$ a.e. by definiteness, $`\bar a=0`$ by (6), and $`W=\sum a_i E_i=0`$ a.e. The mirrors themselves have measure zero. As $`f\in H^2_{\mathrm{loc}}(D)`$, it is a single constant on $`D`$. A nonzero constant would make $`u_0`$ of order $`r^{3/2}`$ in the gauge contact coordinate of radius $`r`$, since $`s`$ at the corresponding graph point is comparable to $`r^{3/2}`$ by §4. This is excluded by the energy requirement $`r^{-9/4}u_0\in L^2(dr/r\,d\theta)`$ there. Thus equality forces $`u_0=0`$.

Note [J2](J2-Critical.md) J1 and §2 place the entire nonnegative spectral space in the invariant subspace. This proves zero positive index and zero nullity, and the gap and strict local maximum follow from Note [J2](J2-Critical.md) §§1–2. A global tie forces a stationary point as in Note [J6](J6-IndexSupport.md) J2 (3), with positive index plus nullity at least one, in (2). This proves F1.

Finally the subset of $`\mathcal S`$ on which the positive index plus nullity is nonzero is compact. Its complement consists of points with zero-dimensional Note [J2](J2-Critical.md) chart, isolated among stationary bodies. At each member of this compact subset, (1) has a negative value on some unit $`b`$ at an open chamber normal by F1, continuity and symmetry. The same strict inequality with a negative margin holds on a small closed ball there and for all stationary bodies in a neighborhood, by the core convergence above. Use a finite subcover, shrinking the radii and margins if needed. If the subset is empty any one open chamber test is vacuously sufficient. This proves F3.

## 6. Inputs and scope

* Note [J1](J1-Stationary.md), J1–2, (4) and free compactness in §5 for the original cube.
* Note [OS1](OS1-OneSided.md), §2 including (4)–(5) on compact free tests. We use both connection identities, without applying the one-sided sign test to sign-changing velocities.
* Note [X1](X1-Transverse.md), §2 for support transfer and comparison of the contact radial and graph variables.
* Note [J2](J2-Critical.md), J1–3 and §§2–3 for the full energy, reflection restriction and local charts.
* Note [J6](J6-IndexSupport.md), J2 (3) at the original wall for arbitrary global maximizing pairs.

The reference in §2 motivates a division and is not a theorem input. All results are under the inputs above.

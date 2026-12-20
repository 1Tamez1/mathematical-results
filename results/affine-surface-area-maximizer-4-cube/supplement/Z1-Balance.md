# Note Z1. Exact weighted balance for two cube or simplex maximizers

## 1. Statements

Put $`m=d-1\ge3`$ and let $`K`$ be a centered cube or regular simplex of inradius one. Let $`\mathcal M`$ be the entire maximizing family for generalized affine surface area among compact convex subsets of $`K`$, $`E`$ the set of unit facet normals and $`D=\mathbb S^m\setminus E`$. Use round measure $`d\omega`$. Write $`r`$ for a positive smooth function on $`D`$ equal to the spherical distance to the nearest pole on sufficiently small caps about $`E`$, $`q=m^2/(m^2-2)`$.

**Z1.** For every $`M,N\in\mathcal M`$ there is a weight $`W_{M,N}\ge0`$, positive almost everywhere on $`D`$, for which $`r^qW_{M,N}`$ is integrable and
$$
                       \int_D(h_N-h_M) W_{M,N}\,d\omega=0.               \tag{1}
$$
The weight has the explicit spectral formula (8) below. It depends only on the two bodies and the fixed choice of $`r`$. The map $`(M,N)\mapsto r^q W_{M,N}`$ is continuous into $`L^1`$, including on the diagonal. In particular distinct maximizing bodies are incomparable by inclusion. This part uses Note [C1](C1-Contacts.md), G1a and H1. The proof extends the cofactor method of Note [N1](N1-Noncontainment.md) and integrates an exact identity that also applies away from zeros of the eigenvalue.

**Z2.** There is a finite list $`F`$ from any prescribed dense subset of $`D`$, and a constant $`c>0`$, such that for every ordered pair in $`\mathcal M`$
$$
                     \max_{u\in F}(h_N(u)-h_M(u))\ \ge\ c\, d_H(M,N).     \tag{2}
$$
Both signs are therefore sampled at uniform relative size. At a fixed $`M`$, every limit of normalized support differences of pairs tending to $`(M,M)`$ annihilates the same diagonal weight. This statement concerns all distinct pairs including those arbitrarily close. No explicit cutoff or uniqueness is asserted.

## 2. Weighted Dirichlet forms

Write $`Hf=\nabla^2_S f+fI`$. Set
$$
 h=h_M,\quad k=h_N,\quad \delta=k-h,\qquad
 A_t=H(h+t\delta),\quad C_t=\operatorname{cof} A_t,\qquad 0\le t\le1 .
$$
Use the exponents
$$
 \tau=2-q,\quad \rho=r^{-(m-1)\tau},\quad
 \sigma=\frac{m\tau}{m+2}=\frac{m(m-2)}{m^2-2}>0,\qquad
 m-2-(m-1)\tau=-\sigma .
$$
By C1, G1a and H1 the supports have fixed values and gradients at each pole and are smooth with $`Hh,Hk>0`$ on $`D`$. We have
$$
 A_t\asymp r^{-\tau} I,\qquad C_t\asymp \rho I,\qquad
          |\delta|\le C r^q,\qquad |H\delta|\le C r^{-\tau}.              \tag{3}
$$
Indeed H1 gives smooth annular convergence of the rescaled support, in affine pole coordinates after subtraction of the supporting linear function, to $`K_0|y|^q`$ with $`K_0>0`$. Its Hessian is positive definite off zero. Pullback by the spherical chart and homogeneity give (3), with corresponding bounded scaled derivatives in all orders. In particular $`r^\tau A_t`$ extends in polar coordinates over each pole, uniformly over both bodies and the segment parameter, with the same limiting angular matrix for all of them. On compact free patches the bounds and smooth convergence follow as in Note [D1](D1-Difference.md) §2 from the interior estimate of Trudinger–Wang, The affine Plateau problem, Theorem 4.2. More explicitly, on buffered graph patches a converging sequence of maximizing bodies has a smooth strictly positively curved limit by G1a. Convexity yields uniform convergence of the graphs and their gradients after shrinking the patches, and for each fixed separation positive tangent-plane gaps have a common lower bound by those of the limit and the finitely many initial cases. This provides a common modulus of convexity. Interior $`C^{4,\alpha}`$ estimates and bootstrapping on smaller patches give smooth convergence, which passes to support coordinates by inverse gradients. Thus (3) is uniform by compactness, and $`A_t,C_t`$ depend continuously on $`(M,N,t)`$ in the respective sup norms after division by $`r^{-\tau},\rho`$.

The tensor $`C_t`$ is divergence free, since $`Hf`$ is Codazzi by the round curvature formula. In the alternating determinant expression, a derivative of a Hessian block cancels upon swapping its derivative index with that block's first index. This also holds for polarizations. At the two endpoints
$$
 a_t=(\det A_t)^{-1/(m+2)}>0,\qquad C_t:Ha_t=0,\qquad
             a_t\asymp r^\sigma,\quad |\nabla a_t|\le C r^{\sigma-1}.     \tag{4}
$$
Indeed the free equation follows by two integrations by parts in G1a (1) with tests supported in $`D`$. The growth follows from (3).

Let $`\mathcal V`$ be the completion of $`C_c^\infty(D)`$ in the norm $`\|v\|_{\mathcal V}^2=\int\rho(|\nabla v|^2+v^2)`$. Write $`\|v\|_0^2=\int\rho v^2`$. We have
$$
              \int\rho r^{-2}v^2\le C\|v\|_{\mathcal V}^2.                \tag{5}
$$
On each polar radius, after a fixed outer cutoff, integrate the derivative of $`r^{-\sigma}`$ and use Cauchy–Schwarz to bound $`\int r^{-1-\sigma}v^2\,dr`$ by $`4\sigma^{-2}\int r^{1-\sigma}|v'|^2\,dr`$ for functions vanishing near both ends. This gives (5) by the polar Jacobian and density. Smooth cutoffs $`\chi_\epsilon`$ zero for $`r\le\epsilon`$ and one for $`r\ge2\epsilon`$ with derivatives of orders one and two of costs $`O(\epsilon^{-1}),O(\epsilon^{-2})`$ approach the identity as multipliers on each fixed $`v\in\mathcal V`$, by absolute continuity in (5). The embedding into $`L^2(\rho)`$ is compact by Rellich compactness off the poles and (5) on their caps.

Define
$$
 B_t(v)=\int\{(\operatorname{tr}C_t)v^2-C_t[\nabla v,\nabla v]\},
       \qquad \lambda_t=\sup_{\|v\|_0=1,\ v\in\mathcal V} B_t(v) .
$$
The supremum is achieved, with a unique nonnegative normalized maximizer $`v_t`$. Indeed $`B_t(v)\le C\|v\|_0^2-c\|v\|_{\mathcal V}^2`$, and a fixed normalized compact test supplies a lower bound. Weak compactness in $`\mathcal V`$, strong compactness in $`L^2(\rho)`$ and upper semicontinuity give attainment. Taking absolute values preserves the form and norm. The absolute value belongs to the space, for instance by ordinary interior Sobolev truncation and the cutoffs justified by (5). A maximizer satisfies
$$
                              C_t:Hv_t=\lambda_t \rho v_t                 \tag{6}
$$
weakly, hence smoothly on $`D`$ by interior elliptic regularity. Any nonnegative maximizer is strictly positive by the strong maximum principle on connected $`D`$ applied locally with bounded coefficients. One can move the zero-order coefficient of an unfavorable sign to the inequality side using nonnegativity. Any maximizer has constant sign, since its absolute value is itself a strictly positive maximizer. Two independent maximizers would yield a nonzero combination vanishing at a chosen interior point, again a maximizer upon normalization by their common variational equation. This proves simplicity.

Both $`\lambda_t`$ and $`v_t`$ are continuous in $`(M,N,t)`$, the latter in $`\mathcal V`$ and smoothly on compact free patches. In fact (3) gives norm convergence of forms under parameter convergence. Testing against the limiting maximizer and applying the compactness argument to maximizing sequences gives convergence of eigenvalues. Equality of the limiting weighted gradient norms gives strong convergence in $`\mathcal V`$, using the relative ellipticity in (3) and uniqueness of the nonnegative choice. Interior estimates in (6) give the remaining convergence. As a function of $`t`$, $`\lambda_t`$ is continuously differentiable up to one-sided endpoints with
$$
                           \lambda_t'=\dot B_t(v_t).                       \tag{7}
$$
To see this sandwich the increment by testing the increment of forms against the old and new maximizers. Use strong continuity and polynomial dependence of $`C_t`$ on $`t`$. No derivative of $`v_t`$ is needed.

At both endpoints $`\lambda_t=0,\ v_t=a_t/\|a_t\|_0`$. Indeed the cutoff and gradient costs of $`a_t`$ in the squared norm at $`r<2\epsilon`$ are $`O(\epsilon^\sigma)`$, so (4) gives $`a_t\in\mathcal V`$ and $`B_t(a_t)=0`$ by density. For compactly supported $`v`$, test (4) with $`v^2/a_t`$ to obtain $`B_t(v)=-\int a_t^2 C_t[\nabla(v/a_t),\nabla(v/a_t)]\le0`$, then extend the bound by density.

## 3. Spectral balance at all parameters

For a smooth function $`v`$ on $`D`$ put $`R_t(v)=A_t^{-1/2}(Hv)A_t^{-1/2}`$, with superscript $`0`$ for the trace-free part. The norm on matrices is Frobenius. Define
$$
\begin{split}
 b_t&=\frac{m-1}{m}\int_D \frac{\delta\,\rho^2 v_t^2}{\det A_t}\,d\omega,
   \qquad e_t=\exp\left(-\int_0^t b_s\lambda_s\,ds\right),\\
 W_{M,N}&=\int_0^1 e_t \det A_t\,|R_t(v_t)^0|^2\,dt .                    \tag{8}
\end{split}
$$
The exponents in (3) give $`|\delta|\rho/\det A_t\le C r^2`$, so $`b_t`$ is bounded and jointly continuous in all parameters by the conclusions of §2. For continuity the contribution from caps of radius $`\epsilon`$ is $`O(\epsilon^2)`$, and away from them use smooth convergence.

We claim that $`r^q\det A_t\, |R_t(v_t)|^2`$ is integrable and continuous into $`L^1`$ jointly in the parameters, with the same conclusion for the trace-free part. The pointwise bound needed is
$$
       r^q\det A_t |R_t(v_t)|^2 \le C \rho r^2 |Hv_t|^2 .
$$
On a small dyadic annulus $`r\sim s`$, after spatial scaling by $`s`$ and dividing the leading coefficients by $`s^{-(m-1)\tau}`$, equation (6) has uniform ellipticity and bounded coefficients in all fixed orders, including the bounded zero-order term. The ordinary interior $`H^2`$ estimate on a slightly larger annulus gives
$$
   \int_{s<r<2s}\rho r^2 |Hv_t|^2
             \le C\int_{s/2<r<4s}\rho r^{-2}v_t^2 .
$$
The factor on the right follows from two derivatives costing $`s^{-2}`$ in norm. Sum with bounded overlap. The tail on the right tends uniformly to zero by compactness of the family in $`\mathcal V`$ and (5). Indeed a compact subset of a weighted $`L^2`$ space has uniformly vanishing squared mass on the shrinking caps, as follows by finite approximation. On compact subsets of $`D`$ the needed convergence is smooth. This proves the claim and the asserted $`L^1`$ continuity of $`r^qW_{M,N}`$.

For a fixed $`w\in C_c^\infty(D)`$,
$$
 \dot B_t(w)=\int_D\delta \det A_t
          \{(\operatorname{tr}R_t(w))^2-|R_t(w)|^2\}\,d\omega.             \tag{9}
$$
Indeed $`B_t(w)=\int w C_t:Hw`$. Differentiating gives the polarization $`m(m-1)\int w[Hw,H\delta,A_t,\ldots,A_t]`$, where the mixed discriminant is normalized to determinant on equal entries. Exchange $`w,\delta`$ in the exterior and second slots by integration by parts using the polarized divergence-free identity, with compact support supplied by $`w`$. The resulting integrand is $`\delta`$ times the second directional derivative of determinant in direction $`Hw`$, giving (9).

We may pass to $`w=v_t`$ in this identity. Use $`w=\chi_\epsilon v_t`$. The left hand side passes by strong convergence in $`\mathcal V`$. On the right, the squared norm of the omitted Hessian in $`L^2(\rho r^2)`$ is bounded by
$$
             C\int_{r<2\epsilon}\rho
                   \big(r^2 |Hv_t|^2+|\nabla v_t|^2+r^{-2}v_t^2\big)
                         \longrightarrow0 .
$$
Thus both quadratics pass even for a signed $`\delta`$ by (3). Since $`\operatorname{tr}R_t(v_t)=\lambda_t\rho v_t/\det A_t`$, equations (7) and (9) give
$$
       \lambda_t'= b_t\lambda_t^2-\int_D \delta\det A_t |R_t(v_t)^0|^2 .
$$
Multiplying by the integrating factor gives
$$
                      (e_t\lambda_t)'=-e_t\int_D\delta\det A_t
                                                   |R_t(v_t)^0|^2 .
$$
The two endpoint values are zero, so integration and Fubini prove (1).

At $`t=0`$ the trace vanishes by (4). The matrix $`Hv_0`$ is analytic and cannot vanish identically, since then the degree-one extension of $`v_0`$ would have zero Hessian on the connected cone over $`D`$, hence be a linear form. A linear form cannot be strictly positive on $`D`$. Therefore $`|Hv_0|`$ is positive almost everywhere by the zero-set property of real analytic functions. Continuity in $`t`$ at each such free point gives $`W_{M,N}>0`$ almost everywhere. In particular (1) precludes either sign globally for a nonzero continuous difference. On the diagonal (8) simplifies to
$$
  W_{M,M}=\frac{\det Hh}{\|a_0\|_0^2}
       \big|(Hh)^{-1/2}(Ha_0)(Hh)^{-1/2}\big|^2 .                        \tag{10}
$$

## 4. Uniform signed tests

For $`M\ne N`$ put $`f=(h_N-h_M)/d_H(M,N)`$. By Note [K1](K1-Coefficients.md) (5), used only on the small punctured contact charts in every tangential direction, one has
$$
          |f|\le C r^\alpha,\qquad |\nabla f|\le C r^{\alpha-1},
                          \qquad \alpha=\lambda_{j_*}^{\rm graph}/(m^2/2-1)>q .
$$
Here $`\lambda_{j_*}^{\rm graph}`$ means K1's first allowed graph power, unrelated to the spectral parameter in (6). In applying that estimate, smooth positive factors from homogeneous chart changes are harmless. On compact free patches the normalized supports are precompact in the smooth topology as in Note [K1](K1-Coefficients.md) §4. Hence along every sequence with $`M_i\to M,\ N_i\to N`$, a subsequence of $`f_i/r^q`$ converges uniformly on $`D`$, with extension by zero to the poles. Write $`f_*`$ for the corresponding uniform limit of $`f_i`$. It has sup norm one by the support formula for Hausdorff distance. By (1) and the $`L^1`$ convergence proved above,
$$
                              \int_D f_* W_{M,N}\,d\omega=0 .
$$
This covers $`M=N`$ as well, giving the diagonal statement by (10). Positivity almost everywhere and continuity of $`f_*`$ imply both strict signs on free patches. The closure of normalized differences in the uniform topology is compact by the same argument. The open sets defined by strict positivity at a fixed point of the prescribed dense set cover this closure. Take a finite subcover. The maximum over that list has a positive minimum on the closure, proving (2). The case of no distinct pairs is immediate.

## 5. Checks and scope

With $`m=3`$ the powers in (3)–(5) reduce to $`q=9/7,\tau=5/7,\sigma=3/7,\rho=r^{-10/7}`$, as in Note [N1](N1-Noncontainment.md). At a zero of the eigenvalue (9) applied to $`v_t`$ leaves only the nonpositive quadratic factor $`-|R_t(v_t)|^2`$. Away from zeros the trace term cannot be dropped. A scalar $`R`$ gives the opposite sign, and the term $`b_t\lambda_t^2`$ precisely cancels its contribution after multiplication by the integrating factor. The unweighted integral of $`W_{M,N}`$ is not required. The result gives pair-dependent weights, without a common global linear constraint on the family or a uniqueness claim.

Internal input record follows.

* Note [C1](C1-Contacts.md), for contact geometry and compactness.
* Note [G1](G1-FreeRegularity.md), G2 via §2A using Note [Lat-R2](Lat-R2-Gauges.md) R7 and G3 (1) on the free region.
* Note [H1](H1-ContactAll.md), H1 uniform smooth annular limit, with the prior level method attribution recorded there.
* Note [K1](K1-Coefficients.md), local (5) and §4 for normalized compactness in Z2 only.
* Note [N1](N1-Noncontainment.md), four-dimensional cube method of cofactor variation. Note [D1](D1-Difference.md), §2 for the buffered patch argument using [Trudinger and Wang, The affine Plateau problem, Theorem 4.2](https://arxiv.org/pdf/math/0405541#page=17). The common-modulus verification for the dimensions here appears in §2 above.

All walls are in the stated normalized coordinates.

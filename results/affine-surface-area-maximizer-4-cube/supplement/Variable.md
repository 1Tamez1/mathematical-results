# Note Variable. Stability and uniqueness for arbitrary walls near ellipsoids in every fixed dimension

Let $`d=m+1\ge3,\ \beta=1/(m+2),\ b=m\beta,\ k=db=m-b`$. For compact convex sets let $`\Omega=\int\kappa^\beta\,dS`$ be affine surface area using a.e. generalized curvature, zero on sets without interior, and $`A(K)=\max_{L\subseteq K}\Omega(L)`$ over compact convex subsets. Write B for the closed unit ball. There are constants $`\epsilon_d,c_d,C_d>0`$ such that if
$$
                            B\subseteq K\subseteq (1+\epsilon_d)B            \tag{V1}
$$
then K has a **unique** maximizer M. For every nonempty compact convex $`L\subseteq K`$ one has
$$
                  A(K)-\Omega(L)\ \ge\ c_d\,d_H(L,M)^{\,2+k}.                \tag{V2}
$$
All topologies and constants in these statements are in the normalized coordinates. Thus an invertible affine image of a wall satisfying (V1) need not itself be close to a Euclidean sphere. Affine area and the deficit scale by the absolute determinant to the power b. No regularity of K is required. The neighborhood and stability constants are existential.

Here is a stronger estimate in those coordinates. For a body about the origin with gauge P, write
$`p=P|_{\mathbb S^m},\ H(p)=\nabla^2_Sp+pI,\ f=F(H(p)),\ F(A)=(\det A)^\beta,\ U=\sqrt f`$
using the a.e. Hessian, and $`\Omega=\int p^{-m} f`$ with unnormalized spherical area. This is [Origins (O1)](Origins.md). For sufficiently small absolute deficit $`\delta=A(K)-\Omega(L)`$ both bodies contain $`\tfrac12B`$, and
$$
 \int (f_M+f_L)(p_M-p_L)^2
                  +\int |U_M-U_L|^2
                      \le C_d\delta .                                      \tag{V3}
$$
The densities are allowed to vanish or be unbounded. The two components will be derived in order. The proof tests arbitrary smooth variations of a mixing coefficient. A correction that is small in height keeps the test convex even where the Hessian is nearly singular. This bypasses the degree-three obstruction in [FourWall §5](FourWall.md).

## 1. Contradiction sequence and removal of a singular competitor

Existence and the limit as the wall tends to the ball are as in [Compactness §1](Compactness.md) and [FourWall §4](FourWall.md). More explicitly, compact upper semicontinuity and the affine isoperimetric inequality imply that every sequence of bodies in such shrinking wall neighborhoods, of deficit tending to zero, converges to the unit ball. Any subsequential limit lies in B, has area at least the area of B and hence has its full volume. The inner half-ball assertion follows for some fixed thresholds.

Suppose the first estimate in (V3) fails uniformly for every sufficiently small choice of neighborhood and deficit thresholds. We have maximizers $`M_+`$ and competitors $`M_-`$ inside common walls, the neighborhoods and deficits tending to zero, with
$$
 p=(p_++p_-)/2,\quad D=(p_+-p_-)/2,\quad
       \bar f=(f_++f_-)/2,\qquad
          t^2=\int\bar f D^2>0,\quad \delta=o(t^2).                           \tag{V4}
$$
Both gauges tend uniformly to one and their spherical gradients tend uniformly a.e. to zero by convexity. Also $`t\to0`$ by bounded masses. The plus body is an exact maximizer. It has a $`W^{2,1}`$ gauge locally off zero and $`H(p_+)>0`$ a.e. by [Hessian](Hessian.md) and [Rigidity](Rigidity.md). We can and do take the minus gauge smooth and strictly convex in the sense $`H(p_-)>0`$.

For this reduction average the minus gauge by a smooth nonnegative approximate identity on rotations supported at distance at most $`\eta`$ from the identity. Add $`C\eta|\cdot|`$ with C larger than the uniform Lipschitz constant so that the new gauge dominates the old one and stays inside the wall. The smooth gauge converges uniformly. For each fixed body the rotated Hessian averages on the sphere converge to its absolutely continuous density at a.e. point. For instance use smooth kernels of mass one, bounded by $`C\eta^{-\dim SO(d)}`$ and supported on balls of radius $`\eta`$. Their projections to the sphere are bounded by $`C'\eta^{-m}`$ on caps of radius $`O(\eta)`$ by smooth local product coordinates. Rotated tangent frames differ in a fixed local trivialization by $`O(\eta)`$. Apply differentiation of finite measures to the matrix Hessian including its singular part. The added term tends to zero as well. The densities converge in $`L^1`$, since their $`(m+2)`$-moments are uniformly bounded by the bounded gradient images in a finite chart cover as in (O3). Thus both $`\Omega`$ and the integral defining $`t^2`$ converge. Choose $`\eta`$ at each stage so these errors are $`o(t^2)`$ for that sequence. Renaming the smoothed pair preserves (V4). This step keeps the wall and the exact plus body fixed.

## 2. One-sided estimates with an exact plus body

Write $`A_i=H(p_i)`$. Both $`A_i\to I`$ in $`L^1`$ by (O3), since now neither has singular Hessian and both areas tend to the sphere area. We need the following version of [Origins](Origins.md) and [Lines](Lines.md). Along a subsequence
$$
 \begin{split}
 U_iD/t &\longrightarrow u\quad\text{strongly in }L^2,\qquad \int u^2=1,\\
 U_+\nabla_S D/t &\rightharpoonup\nabla_S u\quad\text{in }L^l,\quad l>1,\qquad
 (U_+-U_-)/t\rightharpoonup\beta\,\mathrm{tr}H(u)\quad\text{in }L^2,\qquad
                       u\in H^2(\mathbb S^m).                                \tag{V5}
 \end{split}
$$
The proof below specifies all changes for the inexact minus body. First the midpoint gauge is feasible. (O6) with its unchanged proof, allowing an extra $`C\delta`$ from unequal endpoint areas, gives
$$
       \int J(A_+,A_-)+\int (U_+-U_-)^2\le C(t^2+\delta)\le C' t^2 ,          \tag{V6}
$$
where $`J(A,B)=F((A+B)/2)-(F(A)+F(B))/2`$. The same estimate holds for every small common translation in Origins §4. Translation changes neither deficit nor optimality, and the translated threshold there is $`O(t^2)`$ by (O8).

For the first variation use only the exact plus body. Let $`r=p_-/p_+`$ and
$$
    {\cal B}=\beta f_+\,\mathrm{tr}(A_+^{-1}(A_--A_+))-(f_--f_+)\ \ge0 .
$$
The variation $`((1-\theta)P_+^2+\theta P_-^2)^{1/2}`$ from (O7) yields
$$
         \int\left({\cal B}+ f_+|\nabla_S r|^2_{A_+^{-1}}\right)
                           \le C(t^2+\delta).                               \tag{V7}
$$
Indeed the nonnegative terms inside its integral are $`p_+^{-m}(r{\cal B}+\beta p_+ f_+|\nabla_S r|^2_{A_+^{-1}})`$. The remaining integral is
$$
        \int p_+^{-m}
         \left[r(f_--f_+)-\tfrac12 b f_+(r-1)^2-\tfrac12 m f_+(r^2-1)\right]
         =\Omega(M_-)-\Omega(M_+)+O(t^2).
$$
Subtract $`p_+^{-m}(r^{-m}f_--f_+)`$ in the integrand and expand in $`r-1`$. The absolute error is at most $`C[|D||f_--f_+|+\bar f D^2]`$, integrable with cost $`O(t^2)`$ by (V6). Maximality, the same lower difference-quotient bound as at (O7), and uniform positive lower and upper gauge bounds prove (V7).

By (O5) for the plus body, (V7) gives the bound $`\|U_+\nabla_S D/t\|_l\le C`$ of (O7) with $`l=2q/(1+q)>1`$ for $`1<q<1+4\beta`$. More importantly, it gives the directional estimate (I1) of Lines with the plus Hessian. Thus (O8)–(O11) and (I2)–(I4) apply. They require (V6) for the two orders of the same pair under a common translation, the plus derivative bound, bounded slopes, and $`\|D\|_\infty+\|\nabla D\|_\infty\to0`$. No derivative of the minus density is needed. This proves the first line of (V5). In particular $`\int\bar fD^2/t^2=1`$ does not lose mass by concentration.

For the second line of (V5), use the whole-line deletions in Origins §6 for **the plus Hessian alone**. On the retained lines it converges uniformly a.e. to I in spherical coordinates. The same one-dimensional integration by parts proves the gradient convergence, using the $`L^l`$ bound above. For the second derivative, the tangent gap $`{\cal B}`$ on the retained sets satisfies
$$
                 {\cal B}\ \ge\ c\min\{|A_--A_+|^2,\ |A_--A_+|\}.             \tag{V8}
$$
This follows uniformly for $`A_+`$ near I by strict concavity and sublinearity at infinity, as in (O3). Fix a small constant $`\rho>0`$. On retained lines where $`|A_--A_+|>\rho`$, the $`L^1`$ norm of $`(A_+-A_-)/(2t)`$ is $`O_\rho(t)`$ by (V7). On the remaining part its $`L^2`$ norm is bounded. The full integration by parts in a chart uses the entire retained lines before the extra pointwise truncation. The first part contributes zero against smooth tests in the limit, and the second has the asserted weak Hessian limit by polarization. In particular $`u\in H^2`$. To identify the square-root limit, one may replace $`\rho`$ by a sequence decreasing to zero with $`t/\rho\to0`$. Then the discarded part of the normalized Hessian still costs $`O(t/\rho)`$ in $`L^1`$ by (V8), its discarded set on the retained lines has measure $`O(t^2/\rho^2)`$, and Taylor expansion of $`\sqrt F`$ on the remainder is uniform. (V6) takes care of the deleted sets for the weak $`L^2`$ limit. This proves (V5).

## 3. A feasible test for an arbitrary signed smooth function

Fix any real smooth function w on the unit sphere. The contradiction will hold with no bound on its size, keeping it fixed along the sequence. Use
$$
  c=\tfrac12,\quad s=p-c,\quad a=D/s,\quad
      \lambda=\max_{\mathbb S^m}p,\quad
      Z=\nabla_S D-a\nabla_S p .
$$
In particular $`s`$ is bounded away from zero, $`\lambda\to1`$, and $`|D|+|a|+|Z|\to0`$ uniformly a.e. For a sufficiently large **fixed** $`T=T(w)>0`$ take the homogeneous extension of
$$
                    q=p+t wD+\frac{D^2}{p-c}+Tt^2(\lambda-p).                \tag{V9}
$$
It dominates the wall gauge since $`p-|D|`$ does, $`|t w|\le1`$ eventually and the last two terms are nonnegative. The last term has height $`o_w(t^2)`$; its full Hessian must nevertheless be included.

Put $`A=H(p),\ A_D=H(D)`$. The Hessian is $`H(q)=K_0+R`$, where
$$
\begin{split}
 K_0&=\alpha A+\xi A_D,\qquad
          \alpha=1-Tt^2-a^2,\qquad \xi=t w+2a,\\
 R&=(Tt^2\lambda+c a^2)I+\tfrac2s Z\otimes Z
              +t D\nabla^2_S w+
             t\big(\nabla_S w\otimes\nabla_S D+\nabla_S D\otimes\nabla_S w\big).
                                                                            \tag{V10}
\end{split}
$$
For the quotient term the homogeneous Hessian rule gives
$`2aH(D)-a^2 H(s)+2Z\otimes Z/s`$ and $`H(s)=A-cI`$. It is important that $`p-c`$ occurs in the denominator. Without the positive $`c a^2 I`$, the variable-weight term $`tD\nabla^2 w`$ need not be controlled uniformly by a fixed multiple of $`t^2 I`$.

For every unit tangent vector e the last two terms in R have absolute quadratic value at most $`C_w t (|a|+|e\cdot Z|)`$ using $`\nabla_S D=Z+a\nabla_S p`$ and the uniform slope bound. Young's inequality absorbs this by $`c a^2+2|e\cdot Z|^2/s+Tt^2\lambda`$ for T fixed sufficiently large. Thus $`R\ge0`$. Also $`\alpha>|\xi|`$ eventually. Hence $`K_0=((\alpha+\xi)A_++(\alpha-\xi)A_-)/2`$ is positive definite a.e. The gauge in (V9) is locally $`W^{2,1}`$ off zero by the composition rules on a range of bounded first derivatives and positive denominator. Its Hessian is positive semidefinite distributionally off zero, proving local convexity there by convolution. It is positive and homogeneous so also convex through zero on every line. This proves feasibility **without** any pointwise lower bound on $`A_\pm`$.

## 4. Paying exactly for the convexity correction

Write $`\widehat f=(f_+-f_-)/2,\ S=|\mathbb S^m|`$. By concavity of F and homogeneity of degree b,
$$
       F(K_0)\ \ge\ \alpha^b \bar f + \alpha^{b-1}\xi\widehat f .            \tag{V11}
$$
The following bound has a constant $`C_0`$ independent of w and T. Let $`\overline\Omega`$ denote the mean of the two old areas. Then
$$
 \liminf\frac{\int q^{-m} F(K_0)-\overline\Omega}{t^2}
    \ \ge\ -C_0-m\int wu +\beta\int w\,\mathrm{tr}H(u)-bTS .                 \tag{V12}
$$
Here are the error estimates verifying this independence. First
$$
  \overline\Omega=\int p^{-m}\bar f+O(t^2),\quad
  \int |D\widehat f|\le C t^2,\quad
       \int|\widehat f|\le C t,\qquad
  \bar f D/t\to u\quad\text{in }L^1 .
$$
These follow from (V4)–(V6), by factoring the difference of squares and using $`U_\pm\to1`$ in $`L^2`$. The expansion of $`\alpha^b`$ has linear correction $`-bTt^2-ba^2`$ and remainder $`o_w(1)(t^2+a^2)`$. The term $`a^2\bar f`$ costs at most $`C t^2`$ independently of w. In $`\alpha^{b-1}\xi\widehat f`$, the $`2a\widehat f`$ term costs at most $`C t^2`$, and replacing $`\alpha^{b-1}`$ or $`q^{-m}`$ by one here costs $`o_w(t^2)`$ since $`\int|\xi\widehat f|=O_w(t^2)`$. The remaining term gives
$$
          \int w\,\widehat f/t\longrightarrow\beta\int w\,\mathrm{tr}H(u)
$$
by the last assertion of (V5). Finally expand $`q^{-m}-p^{-m}`$ to first order. Its $`t wD`$ contribution against $`\bar f`$, divided by $`t^2`$, tends to $`-m\int wu`$. The $`D^2/s`$ term costs at most $`C t^2`$ and the $`Tt^2(\lambda-p)`$ term costs $`o_w(t^2)`$. The remainder costs $`o_w(t^2)`$ since $`\|q-p\|_\infty=o_w(1)`$ and $`\int\bar f |q-p|=O_w(t^2)`$. These account for all terms of (V12).

The gain from R satisfies
$$
   \liminf \frac{\int q^{-m}[F(K_0+R)-F(K_0)]}{t^2}
          \ \ge\ \beta\int
             \left[Tm+u\Delta_S w+2\nabla_S w\cdot\nabla_S u\right].          \tag{V13}
$$
Take measurable sets $`E_n`$ of measure tending to S on which $`A_\pm\to I`$ uniformly a.e., possible by convergence in measure. Drop the nonnegative gain on the complement. On $`E_n`$, $`K_0\to I,\ R\to0`$ uniformly a.e. Since $`R\ge0`$, the integral derivative formula gives
$$
          q^{-m}[F(K_0+R)-F(K_0)]\ge(\beta-o_w(1))\mathrm{tr}R.
$$
Use the lower bound in (V10) for $`\mathrm{tr}R`$ obtained by omitting the two nonnegative terms with $`a^2`$ and $`Z\otimes Z`$. Keep the scalar factor $`\beta-o_w(1)>0`$ fixed on each set. On $`E_n`$, the restrictions of $`D/t`$ extended by zero tend strongly in $`L^2`$ to u and the restrictions of $`\nabla_S D/t`$ converge weakly in $`L^l`$ to $`\nabla_S u`$ by (V5), since $`U_+\to1`$ uniformly there and the exceptional measure vanishes. These facts give (V13). In particular no control of a potentially large *positive* quadratic contribution on the exceptional sets is needed.

Combining (V12) and (V13), the T terms cancel exactly because $`b=m\beta`$. The remaining derivative terms combine into $`\beta\int\mathrm{tr}H(wu)=b\int wu`$ by the product rule and integration of the spherical Laplacian. By feasibility and (V4),
$$
  0\ \ge\ \liminf\frac{\Omega(\{q_{\rm hom}\le1\})-\overline\Omega}{t^2}
                 \ \ge\ -C_0-(m-b)\int wu .                                 \tag{V14}
$$
Here $`q_{\rm hom}`$ is the degree-one extension. Indeed the numerator is at most $`\delta/2=o(t^2)`$. The subsequence in (V5) has been fixed independently of w. A smooth function pairing strictly negatively with u exists by density and $`\int u^2=1`$. Take a sufficiently large fixed positive multiple of that function. The right side in (V14) is then strictly positive, a contradiction. This proves the first part of (V3) for some uniform choice of thresholds and constant in each fixed dimension. The second follows from the midpoint comparison in (V6) with right side $`C(t^2+\delta)`$, valid also for the original nonsmooth competitor. For the latter the a.e. Hessian of a sum is the sum of the a.e. Hessians and the supporting gauge comparison needs no smoothing. At zero deficit, positivity a.e. of $`f_M`$ and continuity of the gauges force equality everywhere. This proves uniqueness.

## 5. From gauge loss to Hausdorff loss

In the small-deficit regime both bodies contain $`\tfrac12 B`$ and are contained in $`2B`$. If $`h=d_H(M,L)>0`$, choose a unit direction n realizing a support difference h. Call the body with larger support N and the other body O. The cap
$$
           C=\{x\in N:n\cdot x>h_N(n)-h/2\}
$$
has volume at least $`c'_d h^d`$, by contracting the inner half-ball by a fraction $`h/10`$ about a top point. By [Sections (S1)](Sections.md),
$`\nu_N(\partial N\cap C)+\delta\ge c''_d h^k`$. This estimate applies in **both** orders, with the absolute deficit retained for N when needed. For every $`x\in\partial N\cap C`$ the distance to O is at least $`h/2`$. Thus along $`z=x/|x|`$ the two radial distances differ by at least $`h/2`$, so $`|p_N(z)-p_O(z)|\ge h/8`$. The radial element of $`\nu_N`$ is $`p_N^{-m} f_N`$ by (O1), with the first factor bounded. (V3) now gives
$$
                     c'''_d h^{2+k}\le C_d\delta+h^2\delta.
$$
The bounded diameter proves (V2), increasing the constant for deficits above the fixed threshold. Lower-dimensional L are covered by this last case.

As a consequence the maximizing body depends locally Hölder continuously on the wall in the normalized neighborhood. If $`K,K'`$ both satisfy (V1) and $`d_H(K,K')=s`$, each lies in $`1+s`$ times the other about zero, since both contain B. Scaling a maximizer of $`K'`$ down by $`1+s`$ gives a feasible body in K of deficit $`O_d(s)`$ by homogeneity and the opposite inclusion. Applying (V2) and undoing the scaling gives
$`d_H(M(K),M(K'))\le C'_d s^{1/(2+k)}`$ for $`s\le1`$. There is no sharpness claim for these exponents.

## 6. Boundaries, checks and dependencies

The essential asymmetry is one exact extremizer supplying the one-sided tangent estimate (V7), uniform whole-line cutoffs and the shifted-origin estimates. No regularity of either wall or competitor was postulated. A direct arithmetic mean gives only (V6). A merely signed perturbation $`t wD`$ need not be convex. Paying $`Tt^2`$ by adding a constant gauge alone would leave an uncontrolled loss depending on the test. The compensating $`-Tt^2p`$ and the good-set gain (V13) are both necessary for the uniform constant in (V14).

For reproduction, check the sign of $`{\cal B}`$ from concavity, compare the nonpositive first variation at the plus body to the exact area difference before dividing by t, and retain entire lines until the integrations by parts in (V8). Check (V10) by twice differentiating the scalar perspective $`x^2/y`$; contract R with a unit vector before using Young's inequality. Track separately the height error $`o_w(t^2)`$ and determinant change of the final term of (V9). Finally use (S1) for the body protruding in the support direction, even if it is the competitor. These are analytic proofs.  The result gives no all-wall conclusion in $`d\ge4`$, and probability, counting and empirical convergence require their separate arguments.

Inputs: Note [Origins](Origins.md), Note [Lines](Lines.md), Note [FourWall](FourWall.md), Note [Compactness](Compactness.md), Note [Rigidity](Rigidity.md), Note [Hessian](Hessian.md), Note [Sections](Sections.md).

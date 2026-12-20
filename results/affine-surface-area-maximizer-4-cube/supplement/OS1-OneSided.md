# Note OS1. One-sided stability of affine area on the whole free region

## 1. Statements

Put $`m=d-1\ge2,\ \beta=1/(m+2),\ \alpha=1-\beta,\ H(h)=\nabla^2_S h+h I`$. Use $`\Omega(L)=\int_{\partial L}\kappa_L^\beta\,dS`$ with a.e. generalized curvature on compact convex bodies, zero on thin compact convex sets. Fix a smooth support $`h`$ with $`B=H(h)>0`$ on the sphere and body $`M_0`$. Write
$$
 D=\det B,\quad s=D^{-\beta},\quad T=\operatorname{tr}(B^{-1}H(s)),\quad
 d\rho=sD\,d\omega,\quad g=B/s,\qquad X=B^{-1}H(\psi),
$$
where $`d\omega`$ is ordinary spherical area. The support first variation is $`\alpha DT\,d\omega`$, and the quadratic extension of the second variation is
$$
  {\cal Q}(\psi)=\alpha\int [\alpha(\operatorname{tr}X)^2-\operatorname{tr}(X^2)]\,d\rho .
$$
These follow by differentiating $`\int D^\alpha d\omega`$ and moving $`H`$ by cofactor integration, as in [NR1, §1](NR1-Nonround.md) and [SC1, §2](SC1-Stationary.md).

**O1.** There is $`c>0`$ depending on the reference such that
$$
     -{\cal Q}(\psi)\ge c\|\psi\|_{H^2}^2
       \qquad(\psi\in H^2,\ T\psi=0\text{ a.e.},\ |\psi|\in H^2).
                                                                    \tag{1}
$$
In particular this holds on either one-signed cone in the pressure kernel. No condition on the sign of $`H(s)`$, the size of the zero set or its containment in a graph chart is required. The proof gives an exact nonnegative decomposition (6). A transverse change of sign can violate the absolute-value hypothesis.

**O2.** For a smooth strictly positively curved body, Hausdorff local maximality of affine area among its own convex subsets is equivalent to $`T\ge0`$. In this case the local maximum is strict, including against nonsmooth subsets. The estimates in O3 apply. No strict pressure margin is required.

**O3.** Suppose $`T\ge0`$ for the reference. Choose an interior origin. There are constants $`\epsilon,c,\eta>0`$ such that the following holds for any candidate body $`M`$ with $`C^2`$ gauge $`p`$ within $`\epsilon`$ in $`C^2`$ of the gauge $`p_0`$ of $`M_0`$. Let $`K\supseteq M`$ be any convex body. Assume the distribution
$$
 \lambda_p=-J'(p),\qquad
 J(p)=\int p^{-m}F(H(p))\,d\omega,\qquad F(A)=(\det A)^\beta
$$
is nonnegative and supported on $`p=p_K`$, where $`p_K`$ is the gauge of $`K`$. For any compact convex $`L\subseteq K`$ within $`\epsilon`$ of $`M`$ in Hausdorff distance, let $`q=p_L,\ w=q-p`$. We take $`\epsilon`$ small so all gauges here have the same interior origin and $`H(p)>0`$. If
$$
                \min(\|w_+\|_2,\|w_-\|_2)\le\eta\|w\|_2,                  \tag{2}
$$
then, with $`E=H(w)_{\rm ac}`$ and $`\perp`$ indicating the singular part,
$$
\begin{split}
 \Omega(M)-\Omega(L)\ \ge\ c\Big[&
  \Phi_m(d_H(L,M))+\int w\,d\lambda_p+\|w\|_{H^1}^2\\
   &+\int\min(|E|^2,|E|)\,d\omega+\|H(q)^\perp\|_{\rm TV}\Big],             \tag{3}
\end{split}
$$
where $`\Phi_m(r)`$ is $`r^2`$ for $`m<4`$, $`r^2/(1+\log^+(1/r))`$ for $`m=4`$, $`r^{m/2}`$ for $`m>4`$, with value zero at zero. Thus both orders of nesting are covered, and any distinct nearby rival with at least as much area must cross by a definite fraction in the two radial $`L^2`$ norms.

At a fixed smooth stationary candidate the order in (3) is attained from inside $`M`$ whenever $`T=0`$ on a nonempty open patch of its normals. This includes $`K=M`$. The conclusions are local. They assert neither uniqueness among separated competitors nor a sign for every sign-changing velocity in the free region.

## 2. Two connections in support coordinates

We derive the identities used below. The metric $`g`$ has volume $`d\rho`$. Write $`\widehat\nabla`$ for its Levi-Civita connection, $`\Delta=\operatorname{div}_g\operatorname{grad}_g`$, and use $`g`$ for contractions. Let $`x=hn+\nabla_S h`$ and $`\xi=sn+\nabla_S s`$, both maps on the unit sphere. The ambient derivative $`\partial`$ defines a torsion-free connection $`\nabla`$ and a self-adjoint endomorphism $`R`$ by
$$
 \partial_U x_*V=x_*\nabla_U V-g(U,V)\xi,\qquad
 \partial_U\xi=x_*RU,\qquad R=B^{-1}H(s),\quad\operatorname{tr} R=T .
$$
Indeed $`x_*=B,\ \xi_*=H(s)`$ on the tangent planes, and taking the normal component in the first equation gives the displayed metric. The determinant volume of $`(x_*,\xi)`$ is $`sD\,d\omega`$, preserved by $`\nabla`$ by these derivative formulas. Commuting ambient derivatives gives
$$
 \mathcal R^\nabla(U,V)W=g(V,W)RU-g(U,W)RV,\qquad
 (\nabla_U R)V=(\nabla_V R)U,
$$
and $`(\nabla_U g)(V,W)`$ as a covariant derivative is symmetric in all three indices. In particular $`\nabla=\widehat\nabla+C`$ with $`C`$ totally symmetric after lowering the output and trace free by preservation of volume. Indeed the metric derivative is minus the sum of the two orderings of the last indices of the lowered difference tensor, which is already symmetric in the first two. Thus $`\nabla^*=\widehat\nabla-C`$ is the conjugate connection, also preserving volume. By the conjugacy product rule its curvature endomorphisms are the negative adjoints of those of $`\nabla`$. Taking the Ricci contraction in the first input and output gives
$$
               {\rm Ric}^{\nabla}=Tg-R,\qquad {\rm Ric}^{\nabla^*}=(m-1)R ,
$$
using also $`R`$ for its lowered form.

For $`\psi=sv`$ put $`V=\operatorname{grad}_g v,\ f=\Delta v`$, and set
$$
         A_+=\nabla V,\qquad A_-=\nabla^* V,\qquad
         X=A_++vR,\qquad \operatorname{tr}A_\pm=f .
$$
Both $`A_\pm`$ are self-adjoint and their mean is the metric Hessian of $`v`$. The formula for $`X`$ follows by differentiating
$`\psi n+\nabla_S\psi=v\xi+x_* V`$. The curvature and divergence identities for the two connections give, with integration against $`d\rho`$,
$$
 \int |A_+|^2=\int(f^2-T|V|^2+R(V,V)),\qquad
 \int |A_-|^2=\int(f^2-(m-1)R(V,V)).                                     \tag{4}
$$
Indeed for either connection the integral of the divergence of $`(\operatorname{div} V)V-\nabla_V V`$, using that connection throughout, is zero and equals the integral of $`(\operatorname{div}V)^2-\operatorname{tr}((\nabla V)^2)-{\rm Ric}(V,V)`$. Codazzi gives $`\operatorname{div}_\nabla R=dT`$, so integrating $`\operatorname{div}(v R V)`$ yields
$$
             \int v R:A_+=-\int R(V,V)-\int v\,dT(V).
$$
These formulas extend from smooth $`v`$ to $`H^2`$ by density. If $`Tv=0`$ then $`V=0`$ a.e. on the open set $`T\ne0`$ and $`dT=0`$ a.e. on $`T=0`$, by locality. It follows that
$$
           -{\cal Q}(sv)/\alpha=\int[\beta f^2-R(V,V)+v^2|R|^2].          \tag{5}
$$

## 3. Nonnegative decomposition

First take $`v\ge0`$. Write $`C^0`$ for the trace-free part of a symmetric tensor $`C`$, and define
$$
    U=A_+^0,\quad Z=A_-^0,\quad
    F_*=|V|^2/v,\qquad W=(V\otimes V)^0/v,
$$
with both quotients zero where $`v=0`$. Then for $`v\in H^2,\ Tv=0`$,
$$
\boxed{\quad
-\frac{{\cal Q}(sv)}{\alpha}=
 \int \left[
   |vR+\beta U-\alpha\beta W|^2+
   \alpha\beta|Z-\beta W|^2+
   \frac{\beta}{m}(f-\alpha F_*)^2\right]\,d\rho .\quad}                  \tag{6}
$$

Here are the details concerning the divisions. For smooth nonnegative $`v`$, first use denominator $`v+\epsilon`$, writing $`F_\epsilon,W_\epsilon`$ for the two quotients with that denominator. Integration of $`\operatorname{div}(|V|^2 V/(v+\epsilon))`$ shows
$$
 \int F_\epsilon^2=\int\left[2\,\widehat\nabla^2v:
                      \frac{V\otimes V}{v+\epsilon}+ f F_\epsilon\right].
$$
In particular $`\|F_\epsilon\|_2\le2\|\widehat\nabla^2 v\|_2+\|f\|_2`$. Approximate any nonnegative $`H^2`$ function by smooth nonnegative functions in $`H^2`$, for instance by rotation convolution on the sphere. The quotients are bounded in $`L^2`$ and converge a.e. on a subsequence for fixed $`\epsilon>0`$. Weak lower semicontinuity gives the same uniform bound. To justify equality, rewrite the divergence rule as the weak chain and product rules for
$$
     \frac{\min(|V|^2,N)\,V}{v+\epsilon}.
$$
This vector field is $`W^{1,1}`$, using the Lipschitz truncated vector function of $`V`$ and bounded reciprocal with derivative bounded on $`v\ge0`$. Integration yields the same right side with $`V\otimes V`$ restricted to $`|V|^2<N`$ in the Hessian term and $`|V|^2`$ replaced by its truncation in the divergence term, while the left is $`\int |V|^2\min(|V|^2,N)/(v+\epsilon)^2`$. The derivative of $`|V|^2`$ vanishes a.e. on its level sets. Take $`N\to\infty`$ using the known quotient bound and Cauchy-Schwarz. Finally let $`\epsilon\downarrow0`$ by monotone convergence and the resulting $`L^2`$ domination, since $`V=0`$ a.e. on $`v=0`$. This proves $`F_*,W\in L^2`$ and
$$
       \int (U+Z):W=\int [F_*^2-(1+2/m) fF_*].                           \tag{7}
$$
The label $`F_*`$ throughout (6)–(7) denotes the unregularized quotient.

To check (6), let $`\gamma=(m-1)/m,\ P=\int R(V,V)`$. By (4) and the pressure kernel,
$$
 \int |U|^2=\gamma\int f^2+P,\qquad
 \int |Z|^2=\gamma\int f^2-(m-1)P,\qquad
 \int vR:U=-P,\qquad \int vR:W=P .
$$
Use $`|W|^2=\gamma F_*^2`$ and (7). In the expanded right side of (6), the coefficient of $`\int f^2`$ is $`\gamma\beta+\beta/m=\beta`$, and that of $`P`$ is $`\beta^2-\alpha\beta(m-1)-2\beta(1+\alpha)=-1`$. The $`f F_*`$ terms cancel since $`\beta(1+2/m)=1/m`$. The remaining $`F_*^2`$ terms have coefficient $`\alpha\beta(\gamma\beta-2\beta+\alpha/m)=0`$, giving exactly (5).

Since $`\int v(f-\alpha F_*)=-(1+\alpha)\int |V|^2`$, the last square controls $`\|V\|_2^4/\|v\|_2^2`$ for $`v\ne0`$. Also $`T`$ is nonzero on an open set by testing the support variation on $`h`$ and using the homogeneity degree $`m\alpha>0`$. Hence Poincaré gives $`\|v\|_2\le C\|V\|_2`$ on this kernel, by compactness against constants. Now (5) controls $`\|f\|_2^2`$ as well, since $`R`$ is bounded. The usual closed-manifold elliptic estimate for $`\Delta`$, or (4) and the mean of $`A_\pm`$, gives (1). For a real $`v`$ with $`|v|\in H^2`$, apply this proof to $`|v|`$. The quadratic forms and $`H^2`$ norms agree by locality on the sign sets, including the zero set by applying first-order Sobolev locality twice. Multiplication by the fixed smooth positive $`s`$ preserves the hypotheses and gives (1) with a changed constant.

## 4. Local comparison for nearly ordered competitors

Use the radial formulas of [SC1, §§2–3](SC1-Stationary.md) at the smooth reference. We recall the ingredients to separate the local argument from the global hypotheses in that result. For a rough gauge $`q`$, $`\Omega(L)=\int q^{-m}F(H(q)_{\rm ac})\,d\omega`$. At $`p_0`$ the normal to radial map $`z=(hn+\nabla_Sh)/|hn+\nabla_Sh|`$ gives
$$
 \lambda_0=z_\#\left(\frac{h}{p_0\circ z}\alpha D T\,d\omega\right).
$$
For $`u\in H^2`$, the continuous quadratic extension of the gauge second variation satisfies
$$
 J''(p_0)[u,u]={\cal Q}(-h(u/p_0)\circ z)
        +\int \left[\frac{2u^2}{p_0}+p_0^2|\nabla_S(u/p_0)|^2_{H(p_0)^{-1}}\right]d\lambda_0 .
$$
This is (S7) of SC1. In particular for $`u\ne0`$ of one sign, vanishing $`\lambda_0`$-a.e., the last integral vanishes since $`\lambda_0`$ has smooth density, and (1) gives $`J''(p_0)[u,u]<0`$.

For clarity we give the limiting argument. If no uniform $`\epsilon,\eta,c`$ give the lower bound $`c\|w\|_2^2`$ under (2), take $`\epsilon_j,\eta_j\to0`$ and rivals with $`t_j=\|w_j\|_2>0`$, $`\delta_j=\Omega(M_j)-\Omega(L_j)\le o(1)t_j^2`$. Both gauges tend uniformly to $`p_0`$ by Hausdorff convergence and uniform interior balls. With $`A=H(p),\ C=p^{-m}DF(A)`$ and suppressing $`j`$, expand as in SC1 (S11):
$$
\begin{split}
 \delta={}&\int w\,d\lambda_p+\int C:dH(q)^\perp
   +\int q^{-m}[F(A)+DF(A):E-F(A+E)]\,d\omega\\
   &-\int(q^{-m}-p^{-m})DF(A):E\,d\omega
      -\int(q^{-m}-p^{-m}+m p^{-m-1}w)F(A)\,d\omega .
\end{split}
$$
The continuous test with measure Hessian is justified by rotation smoothing. The pressure term is nonnegative by contact. The two other first-line terms bound $`cR_1`$ from below with
$`R_1=\int\min(|E|^2,|E|)\,d\omega+\|H(q)^\perp\|_{\rm TV}`$:
the determinant power has strictly negative Hessian on positive matrices, positive definite derivative and sublinear growth by $`m\beta<1`$. Thus Taylor expansion on the compact positive range, strict concavity and the large-$`|E|`$ bound apply uniformly. Absorb the mixed term by Young's inequality for $`|E|\le1`$ and by $`\|w\|_\infty=o(1)`$ elsewhere to obtain
$$
          \delta\ge\int w\,d\lambda_p+c'R_1-C't^2.                       \tag{8}
$$
Consequently $`R_1+\int w\,d\lambda_p=O(t^2)`$.

Let $`u_j=w_j/t_j`$. As in SC1 (S12), $`H(u_j)=G_j\,d\omega+B_j'`$, with $`G_j`$ bounded in $`L^2`$ by retaining $`E_j/t_j`$ on $`|E_j|\le1`$, and $`\|B_j'\|_{\rm TV}=O(t_j)`$. Pair the trace against $`u_j`$, allowed by Lipschitz regularity at each $`j`$ and smooth approximation. The measure error is $`O(\|w_j\|_\infty)`$, so the sequence is bounded in $`H^1`$. On a subsequence $`u_j\to u`$ strongly in $`L^2`$, $`G_j\rightharpoonup H(u)`$ in $`L^2`$, $`u\in H^2`$, $`\|u\|_2=1`$. Pairing the trace once more gives strong $`H^1`$ convergence. By (2) with $`\eta_j\to0`$ the limit has one sign. For any smooth $`\theta`$, contact gives $`|\int\theta u_j\,d\lambda_j|\le C_\theta t_j`$. Expanding $`-J'(p_j)`$ on $`\theta u_j`$ and using the uniform convergence of coefficients, the Hessian splitting and the strong $`H^1`$ convergence gives $`\int\theta u\,d\lambda_0=0`$. Thus $`u=0`$ almost everywhere for $`\lambda_0`$.

Divide the expanded deficit by $`t_j^2`$. The determinant remainder retained on $`|E_j|\le\sqrt{t_j}`$ gives the lower limit of its quadratic Taylor term by weak lower semicontinuity. In fact the further deletion from $`G_j`$ is on a set of vanishing measure and preserves the weak limit. The two weight terms converge by strong $`L^2`$ against weak $`L^2`$, the mixed error on $`|E_j|>1`$ costing at most $`C\|w_j\|_\infty`$ after division. The two other nonnegative terms can be discarded. This gives
$$
              0\ge\liminf_j\delta_j/t_j^2\ge-\tfrac12 J''(p_0)[u,u]>0
$$
as claimed. In this application the smooth reference has an absolutely continuous pressure, and no contact-flow improvement is needed.

Now (8) bounds $`R_1+\int w\,d\lambda_p`$ by $`C\delta`$. Pairing the trace of $`H(w)`$ with $`w`$ gives $`\|\nabla w\|_2^2\le C\delta`$. Apply SC1 §6 locally to obtain the Hausdorff term in (3). Explicitly, $`a=\|w\|_\infty`$ is comparable to the Hausdorff distance by the common ball bounds. Semiconvexity gives $`\operatorname{Lip}(w)\le C\sqrt a`$, so $`|w|\ge a/2`$ with one sign on a ball of radius $`c\sqrt a`$. Pairing the spherical Laplacian Green kernel averaged on this ball against the $`L^2`$ and measure pieces of $`\Delta_S w`$, of sizes $`O(\sqrt\delta)`$ and $`O(\delta)`$, gives the three orders of (3) by SC1 §6. This only uses small $`a`$, already imposed here.

For O2 take $`K=M=M_0`$. All rivals there are ordered. Conversely a strict negative value of $`T`$ on some open set permits a nonpositive smooth support variation there of positive area derivative, feasible by positive $`B`$. For sharpness inside a fixed smooth stationary body with a zero-pressure patch, take the gauge additions from SC1 §6 supported in the corresponding radial patch. They are nonnegative, so $`L\subset M`$, with zero pressure cost. They have supremum comparable to $`a`$, arbitrarily small fixed $`C^2`$ bound, and squared $`H^2`$ norm $`O(\Phi_m(a))`$, by a fixed bump for $`m<4`$, a cutoff logarithm at scale $`\sqrt a`$ for $`m=4`$, or a bump at that scale for $`m>4`$. Taylor's bound gives the other inequality in order.

## 5. Checks and limits

The salient condition in (6) is the square-integrability of the divided gradient tensor. It follows for nonnegative $`H^2`$ functions. For $`v(x)=x_1`$ in a coordinate box meeting $`x_1=0`$ the quotient is generally not square integrable and $`|v|\notin H^2`$. Using (6) separately on the sign sets in that example would discard a boundary term. The pressure restriction in (1) also matters, as the dilation velocity $`h`$ has strictly positive second variation for $`m\ge2`$.

For background see the questions about nonnegative affine mean curvature in [Sheng, Trudinger and Wang, §4](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf) and the distinction between graphs and the higher-dimensional second-variation issue in [arXiv:2601.10125v2, pp. 1, 6–7](https://arxiv.org/pdf/2601.10125v2). The latter concerns a different extremal functional in its main result. We do not use a general non-graph second-variation assertion. [Elliptic §2](Elliptic.md) addresses the strict-margin local case. The present local comparison includes zero pressure on arbitrary patches and uses only the radial formulas and estimates specified from NR1 and SC1.

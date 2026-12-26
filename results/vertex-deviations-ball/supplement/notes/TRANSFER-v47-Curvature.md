# TRANSFER T47 · Cancellation of curvature in a count and height equation

26 December 2026. A leading wall equation has a common scale after changing the volume charge. To retain this property for a projected count one must also account for angular curvature in the first variation. The count combination that occurs in the characteristic derivative of the volume pressure has exactly the required coefficient. Only a single count as multiplier of the height equation is needed.

## 1. Statement

Use the solid unit ball, \(v=4\pi/3,\ \rho=1/(4\pi),\ w=e/(v\,12\pi c_3)\) in the labelled convention, \(a_0=3\rho/8,\ b_0=3\rho,\ c=\rho/2\). Use the successful grand law with count factorials at intensity \(w t^2\,dy\) against ordinary volume, hull K and additional weight \(\exp(-aZ)\), \(Z=t(1-|K|/v)\). For X large take
\[
 q=1+a\in I,\qquad 1\le s\le\sqrt2,\quad
       t=q s^2 X,\quad L=s X^{1/3},\quad
       \lambda=L^3/t=s/q,\quad \varepsilon=1/L ,
\]
where I is a fixed compact interval inside the positive half-line. Hold q fixed as s runs. At a fixed pole and orthonormal horizontal frame with projection P use
\[
    o(u)=(Lu/\sqrt t,z),\qquad z=\sqrt{1-\lambda\varepsilon |u|^2},
       \qquad h(u)=Y(o(u))/L,\qquad Y=t(G_K-1)
\]
on directions, with \(G_K\) the hull gauge and Y zero off half-ball inclusion. In particular the angular chart is fixed as s runs. Use T46 §1 notation for \(\mathcal J,\nabla Y,\mathcal W,\mathcal Q\) in scaled units, \(d\sigma=\rho\,dA/t\) for area probability. For planar f write \(f^*(o(u))=f(u)\) extended by zero off the northern chart, and
\[
   J(f)=\mathcal J(f^*),\qquad H(f)=\int Y f^*\,d\sigma,\qquad
   C_q(f)=J(f)-\tfrac32(2q-1)H(f).
\]
Thus \(C_q(f)=\mathcal C_{t,a}(f^*)\) of T36.

Take smooth real planar \(f,\psi\) fixed across s and supported on \(D_A=\{|u|\le A\}\), \(1\le A,\ A+1\le A'\le X^{o(1)}\), with all fixed derivative orders through seven bounded by subpowers, including order zero. Use planar derivatives and area du in the following formulas. Put
\[
 \begin{split}
 d&=\nabla\psi,\qquad \phi=\Delta\psi,\qquad
 Z_\psi(h)=a_0\int h\Delta\phi+b_0s\int\psi,\\
 K^0_{f,\psi}(h)&=-\tfrac{\rho}{4}\int h\Delta(d\cdot\nabla f)
             +\tfrac{\rho}{4}\int f\nabla h\cdot\nabla\phi
             -\tfrac{\rho}{4}\int(\nabla h\cdot d)\Delta f
             -\tfrac{\rho}{8}\int h\Delta(f\phi) .
 \end{split}
\]
Interpret derivatives of h by integration by parts. Take a real or complex test \(F_s\) on \(C(D_{A'})\) with two continuous Fréchet derivatives satisfying
\[
 |F_s|\le X^{o(1)},\qquad
 |D^j F_s(u)[v_1,\ldots,v_j]|\le\prod_{i=1}^j\int |v_i|d\nu
                       \quad(j=1,2),                                  \tag{1}
\]
with a deterministic positive measure of subpower mass. The measure can depend on s. Require the varying test \(F_s(su)\) as a function of u and its s-derivative to satisfy (1) on each of a common partition into subpower many open intervals, with piecewise continuous differentiability in s on each fixed input and joint measurability. Assume also the following condition uniformly for any fixed logarithmic power bound. On nonnegative profiles u of supremum and Lipschitz bound at most that power of \(\log X\), with a zero in \(D_A\), \(F_s(u)\) is negligible, meaning smaller than every inverse polynomial. Only its value is restricted there.

Let \(F=F_s\) and \(\Sigma_\psi=Z_\psi(h)F(h)-DF(h)[\psi]\). Write \(\simeq\) for equality after signed integration against \(ds/s\) over arbitrary subintervals of \([1,\sqrt2]\), with an error \(O(X^{-\gamma})\) for some \(\gamma>0\) uniform without length division. Then
\[
 \boxed{
 \begin{split}
 2E[(J(f)+\tfrac32 H(f))\Sigma_\psi]
      &\simeq E[K^0_{f,\psi}(h)F(h)],\\
 2E[C_q(f)\Sigma_\psi]
      &\simeq E[(K^0_{f,\psi}(h)-6\rho s\int f\psi)F(h)] .
 \end{split}}                                                         \tag{2}
\]
In particular for \(X=T,\tau T\), \(1\le\tau\le2\), with possibly different \(q_i\in I\) and common planar tests and observations,
\[
 \boxed{\quad
     E_{T,q_1}[C_{q_1}(f)\Sigma_\psi]
                \simeq E_{\tau T,q_2}[C_{q_2}(f)\Sigma_\psi].
 \quad}                                                               \tag{3}
\]
In (3) the subscripts denote the base X and charge parameter q, not the running size. These results concern the scalar grand law and the indicated positive-height tests.

Use T5 (1)–(4) with §2, T6 (1)–(3), T16 (2)–(4), T17 (1) with §2, T35 (1)–(2) with §§2–4, T36 §1 for notation, T38 (1) with §5, T44 (2), T46 (1)–(3) with (4), and the arguments of CELL S567 §3 at (4), P664 (1),(3)–(4) with §§1–4, N666 §§2–3, W667 §§1–2 and §4. We verify the use of these calculations at geometric parameter \(\lambda=s/q\) and with the additional charge in the interior and at the boundary. All subpower costs permit each fixed positive power loss with corresponding onset along common ranges.
## 2. Motion and first correction

Use the T35 velocity V in \(x=\sqrt t Py,\ t(1-e\cdot y)\) at the pole e with potential \(L\psi(x/L)\), and let \(S_a\) be its score there. In the following expansions write \(O_{\rm p}(1)\) for a random error of every fixed finite moment norm \(O(X^{-\gamma})\) for some \(\gamma>0\) allowed to depend on the order. A deterministic subpower loss can be absorbed in it. Put
\[
 \begin{split}
 m&=|u|^2u/2,\qquad
 \mathcal T v=\operatorname{div}((|u|^2 I_2/2-uu^\top)\nabla v),\qquad
 p_1=m\cdot d-|u|^2\psi,\qquad C=\nabla^3\psi,\\
 g_0&=\nabla h+\lambda m,\qquad
 g_1=\lambda h u+\tfrac{\lambda}{2}|u|^2\nabla h
                                      +\tfrac{3\lambda^2}{8}|u|^4u .
 \end{split}
\]
For the tensors of T46 denote by \(W_2(B)\) and \(W_3(C)\) the respective \(\mathcal W,\mathcal Q\) divided by L and tested on the horizontal projections, using the planar tests B,C at the corresponding northern directions and zero elsewhere. Use fixed c for centering. Define two affine functionals of h,
\[
 \begin{split}
 A_\psi(h)={}&\tfrac{3\rho\lambda^2}{8}\int |u|^4\phi
       -\rho\lambda\int h u\cdot\nabla\phi
       +\tfrac{\rho\lambda}{4}\int h\mathcal T\phi
       -c\int g_1\cdot\nabla\phi+c\lambda\int C[u,u,g_0]\\
       &-3a\rho\lambda\int(h+\lambda |u|^4/8)\phi,\\
 D_{f,\psi}(h)={}&-\tfrac{\rho}{4}\int h\Delta(d\cdot\nabla f)
          -\tfrac{\rho\lambda}{2}\int |u|^2 d\cdot\nabla f
          +2\rho\lambda\int\psi u\cdot\nabla f+c\int f g_0\cdot\nabla\phi\\
         &-\tfrac{\rho}{4}\int(\nabla h\cdot d+\lambda p_1)\Delta f
                       -\tfrac{\rho\lambda}{2}\int\psi\mathcal T f .
 \end{split}
\]
Write \(\dot h\) for the radial gauge velocity in the chart. The corrected derivative \(\delta_V J(f)\) includes \(C_V(f^\sharp)\) of T35 once, where \(f^\sharp(y)=f^*(y/|y|)\) times a smooth radial cutoff zero through \(1/4\) and one from \(1/2\). The deterministic centering does not move. Then
\[
 \begin{split}
  -S_a&=2Z_\psi(h)+\varepsilon\{J(\phi)+W_3(C)
                 -\lambda W_2(C[m])+A_\psi(h)\}+\varepsilon O_{\rm p}(1),\\
  \delta_V J(f)&=\tfrac{\rho L}{2}\int f\phi
               -\varepsilon J(d\cdot\nabla f)+D_{f,\psi}(h)+O_{\rm p}(1),\\
  \dot h&=2\psi+\varepsilon(\nabla h\cdot d+\lambda p_1)
                                             +\varepsilon O_{\rm p}(1).
 \end{split}                                                          \tag{4}
\]
The last formula holds at each deterministic argument uniformly and with error integrated in first norm against any deterministic positive measure of subpower mass.

Here is the verification of P664 at these parameters. On the good geometry T5, T6, T16, T17 all offsets in scaled units, the supremum and Lipschitz bounds of h, and the scaled gauge gradient have logarithmic bounds. Use \(O_*(b)\) for bounds \(b X^{o(1)}\) there. The cutoff on active upper facets is one and that on the lower graph is zero. In P664 §2 only boundedness of \(L^3/t\) above and below is used, with constants now depending on I. Indeed \(r=(1+\lambda\varepsilon^2 h)^{-1}\) is the surface radius, \(x=rLu\), \(PD=(I_2-\lambda\varepsilon uu^\top)\nabla h\) for the scaled gradient D, and the exact projected facet slope is
\[
      a_F=z^{-1}\left(Lu+
           \frac{\nabla h}{1+\lambda\varepsilon^2(h-u\cdot\nabla h)}\right).
\]
Thus \(a_F-x=g_0+\varepsilon g_1+O_*(\varepsilon^2)\), \(dx=L^2(1+O_*(\varepsilon^2))du\). The scaled horizontal offsets and physical barycentrics differ from projected tangent offsets and angular barycentrics by \(O_*(\varepsilon^2)\) and \(O_*(\varepsilon^3)\), respectively, by the logarithmic face diameters and slope bound. The area and Laplacian including area are
\[
   dA=L^2 z^{-1}du,\qquad
      (\Delta_S f^*)\,dA=(\Delta f+\lambda\varepsilon\mathcal T f
                                          +O_*(\varepsilon^2))\,du .
\]

The surface Taylor calculation S567 (4), expanded at this scale as in P664 §3, uses a fifth derivative of the potential of size \(O_*(L^{-4})\) on area \(O_*(L^2)\). The mean in the cubic term of \(-C_V(1)\) is
\[
   -c\int g_0\cdot\nabla\phi+
      \varepsilon\left(-c\int g_1\cdot\nabla\phi
                            +c\lambda\int C[u,u,g_0]\right)
                            +O_*(\varepsilon^2).
\]
Here the projection of the tangent identity is \(I_2-\lambda\varepsilon uu^\top\), and \(w E[M_2/2]=c I+O_*(\varepsilon^2)\) by T6 and T17. The leading part from \(m\) equals \(4\rho\lambda\int\psi\). The centered part is \(\varepsilon(W_3(C)-\lambda W_2(C[m]))+\varepsilon O_{\rm p}(1)\). To check the remainders, T38 (1) gives moment norms \(L^{-1}X^{o(1)}\) for du integrals of deterministic subpower tests against centered tensors or their centered products with D. Here and below a subpower disk is covered by subpower many unit pieces in chart coordinates. The terms of first relative order from changing the area and horizontal projection or dropping \(\varepsilon g_1\) thus have a power gain, including the term with h times a centered second tensor. For the latter freeze h on squares of side \(t^{-1/12}\), at cost \(O_*(t^{-1/12})\) before the factor \(\varepsilon\), then use Hölder and the preceding bound on each of \(t^{1/6+o(1)}\) squares. Rotation through a half turn centers the third moment and the product of the second tensor with D. Replacing the tensor centering by c costs \(O_{\rm p}(1)\) in the normalized tensors by the mean estimate. The quartic term carries \(\varepsilon\) in du. After T38 centers \(M_4,M_3\otimes D\), the remaining tangent means are constant by isotropy, with horizontal frame error \(O_*(\varepsilon)\) using the shorter rotation. Their integrals against \(\nabla^4\psi\) vanish. This proves the claimed precision for the surface term. With weight \(f^\sharp\) just the leading term is required and gives \(C_V(f^\sharp)=c\int f g_0\cdot\nabla\phi+O_{\rm p}(1)\).
At vertex arguments \(x_i/L=r_i u_i\) the negative divergence sum equals
\[
  \varepsilon\sum_i\phi(u_i)
       -\varepsilon^3\lambda\sum_i h(u_i)u_i\cdot\nabla\phi(u_i)
                                                +O_*(\varepsilon^2).
\]
Use T6 (2) also for the random second test, with its good supremum and Lipschitz bounds, and expand the first by the definition of J and the area and Laplacian formulas, using \(\int |u|^2\phi=4\int\psi\). This supplies the first three terms of \(A_\psi\) at order \(\varepsilon\) and adds \(2\rho\lambda\int\psi+(\rho/4)\int h\Delta\phi\) at order one. Finally **add** \(a D_V Z\) from T35 (2) in the negative score. It gives the last term of \(A_\psi\), and changes the total constant \(6\rho\lambda\int\psi\) to \(6\rho q\lambda\int\psi=6\rho s\int\psi\).

For the radial velocity the interpolated normal formula in P664 §4 has prefactor \(z+O_*(\varepsilon^2)\) multiplying \(2\psi(x/L)+\varepsilon(a_F-x)\cdot\nabla\psi(x/L)+O_*(\varepsilon^3)\). This proves the last line of (4). The vertex velocity in \(\sqrt t P\theta_y\) is \(-d(u_i)+2\lambda\varepsilon u_i\psi(u_i)+O_*(\varepsilon^2)\) by differentiating the radial normalization. Thus the count velocity before the facet correction is
\[
    -\varepsilon\sum_i(d\cdot\nabla f)(u_i)
        +2\rho\lambda\int\psi u\cdot\nabla f+O_*(\varepsilon).
\]
Expand this sum by J and the area formulas, add \(C_V(f^\sharp)\) and subtract the derivative of the height correction obtained from \(\dot h\). This gives the middle line of (4).

For rigor in T35 use the half ball adjoined in all hull functions being differentiated. The observations and integrals are then bounded Lipschitz hull functions at fixed parameters. They agree locally on good lists. Count extensions use the radial cutoff above. All exceptional errors are negligible by polynomial bounds in size and count, with arbitrarily high polynomial probability accuracy for geometry. At each deterministic ray there is almost surely a defined derivative on good lists by rotation and the facet formula. For a deterministic sensitivity measure the same holds almost everywhere in the argument by Fubini, and the difference quotients converge in the first norm for that measure by the fixed-parameter Lipschitz bounds. Taylor's formula with (1) therefore permits evaluating DF on the bounded measurable velocity via the continuous extension in that first norm. These arguments justify the derivative and error conventions in (4).

## 3. Using the count as multiplier

For the T35 (1) applications with multiplier \(F(h)\) or \(J(f)F(h)\) the boundary contribution is negligible. Indeed on a good list the largest radius division preserves the logarithmic supremum and Lipschitz bounds, since the divided gauge equals the old gauge times the largest radius. If the boundary velocity is nonzero the divided profile is zero at the corresponding argument of \(D_A\). Apply the value condition of §1, with polynomial bounds on the other factors including \(M+at|K|/v\) and on exceptional lists. The count correction \(C_V(f^\sharp)\) in (4) is exactly the additional term in T35 (1) when applying it to \(J(f)F(h)\).

Write
\[
          M_\psi=J(\phi)+W_3(C)-\lambda W_2(C[m])+A_\psi(h) .
\]
By (4) and T46 (4) the count norm is \(L X^{o(1)}\) and the other terms besides \(J(\phi)\) in \(M_\psi\) have subpower finite moment norms. We obtain
\[
 \begin{split}
 2E[J(f)\Sigma_\psi]
      &=E[\delta_V J(f)F(h)]
        -\varepsilon E[J(f)M_\psi F(h)]\\
      &\quad+\varepsilon E[J(f)DF(h)[\nabla h\cdot d+\lambda p_1]]
                                                   +O(X^{-\gamma}).    \tag{5}
 \end{split}
\]
Indeed the \(2\psi\) term of the velocity supplies the derivative in \(\Sigma_\psi\). All discarded terms are power small by (4) and Hölder.

The last expectation in (5) before multiplication by \(\varepsilon\) is subpower. For the gradient direction partition the observation disk into small cells, approximating the direction by its readings at deterministic arguments on these cells. The coefficient \(DF(z)[{\bf1}_E]\) for a cell E is bounded by \(\nu(E)\) and its first difference in direction v by \(\nu(E)\int|v|d\nu\), using (1) and continuous approximation in the first norm. Thus T46 (2) applied to this coefficient divided by \(\nu(E)\) for positive masses, and to deterministic components of the scaled gradient, costs at most subpower after summation. The chart gradient is a bounded deterministic linear transformation of D. At fixed size the approximation converges by Fubini, almost sure continuity of gradients at each fixed ray off face boundaries and polynomial bounds. Use the same first-difference estimate for \(DF(h)[p_1]\). The terms with \(\varepsilon J(d\cdot\nabla f)\) and \(\varepsilon J(f) A_\psi(h)\) cost a power in expectation as well by T46 (2), after integration by parts on \(A_\psi\) and smooth clipping of this affine reading at a sufficiently large subpower bound.
At \(T_0=qX\) the fixed-list input in T46 is \(Y_{T_0}/T_0^{1/3}\). Our h on a fixed list is \(s q^{1/3}\) times this observation in the frozen chart. The varying hypotheses for (3) of T46 therefore follow from (1) and the assumption on \(F_s(su)\), since \(q^{1/3}\) is fixed and \(dt/t=2ds/s\). The derivative bounds on \(f,\psi\) give the required angular test bounds for f and \(\phi\). As in N666 §3, the deterministic factors \(L^{-1}\), \(L^{-2}\) in our scaled expressions can be taken at the base size with the powers of s carried inside by integration by parts on the subinterval errors. The same holds for \(\lambda=s/q\). Hence T46 (3) gives
\[
 \begin{split}
 \varepsilon E[J(f)J(\phi)F(h)]
 &\simeq E\left[F(h)\left\{\tfrac{\rho L}{2}\int f\phi+
          \tfrac{\rho\lambda}{4}\int |u|^2 f\phi+
                  \tfrac{\rho}{8}\int h\Delta(f\phi)\right\}\right],\\
 \varepsilon E[J(f)W_3(C)F(h)]
 &\simeq \tfrac{\rho}{4}E\left[F(h)\int f\nabla\phi\cdot\nabla h\right],\\
 \varepsilon E[J(f)W_2(C[m])F(h)]
 &\simeq -\tfrac{\rho}{4}\left(\int f\nabla\phi\cdot m\right)E F(h).
 \end{split}                                                          \tag{6}
\]
Here the first area term uses \(z^{-1}=1+\lambda\varepsilon |u|^2/2+O_*(\varepsilon^2)\). The tensor trace conversion uses the leading area \(L^2du\), the horizontal tangent identity \(I_2+O_*(\varepsilon)\), \(PD=\nabla h+O_*(\varepsilon)\), and \(\operatorname{tr}_{12} C=\nabla\phi\). These errors are power small after the indicated normalizations.

## 4. Cancellation and comparison

Substituting (6) in (5) cancels the leading \(\rho L\int f\phi/2\) in the count velocity. The remaining integrand multiplying F is
\[
 D_{f,\psi}(h)-\tfrac{\rho\lambda}{4}\int |u|^2 f\phi
        -\tfrac{\rho}{8}\int h\Delta(f\phi)
        -\tfrac{\rho}{4}\int f\nabla\phi\cdot(\nabla h+\lambda m).
\]
Its h-dependent part is \(K^0_{f,\psi}(h)\). Integrating by parts, the constant part divided by \(\rho\lambda\) is the integral against f of
\[
      -u\cdot d+\tfrac14|u|^2\phi-4\psi+
               \tfrac14 m\cdot\nabla\phi-\tfrac14\Delta p_1
                                         -\tfrac12\mathcal T\psi .
\]
This is \(-3\psi\), using
\[
 \Delta p_1=2u^\top\nabla^2\psi\,u+m\cdot\nabla\phi-4\psi,\qquad
 \mathcal T\psi=\tfrac12|u|^2\phi-u^\top\nabla^2\psi\,u-2u\cdot d .
\]
Thus the surviving constant for the count J is \(-3\rho\lambda\int f\psi\).

For the height multiplier use \(H(f)=\rho\lambda\int f h/z\) and its ordinary hull derivative. The boundary vanishes to negligible precision as before. In the score correction \(\varepsilon M_\psi\) the only term needing attention is \(\varepsilon J(\phi)\), which costs a power after expectation with \(H(f)F(h)\) by the single count bound T46 (2) and clipping. The leading height velocity in (4) consequently gives, pointwise,
\[
           2E[H(f)\Sigma_\psi]
             =2\rho\lambda\left(\int f\psi\right)E F(h)
                                    +O(X^{-\gamma}).
\]
Adding \(3/2\) times this identity cancels the curvature term. Subtracting \(3q\) times it from the resulting equation gives the second line of (2) since \(q\lambda=s\).

For (3) use T44 (2) at \(L_*=(t/q)^{1/3}\) in each law. In our coordinates
\[
                 h(u)=s^{-1/3} h_{L_*}(s^{1/3}u).
\]
The two fields can therefore be coupled to have expected supremum difference power small on \(D_{A'}\) at each common s. The right side in (2) uses the same deterministic functionals of these fields, with the linear reading of h obtained by integration by parts. Clip that reading outside a sufficiently large subpower range by good geometry. The resulting product has a subpower Lipschitz bound in supremum norm by (1), and removing the clip costs negligibly. Its ordinary expectations thus differ by a power uniformly, proving (3). All the signed estimates are uniform along common subpower ranges. Indeed failure of a common power would give a sequence of violating parameters with powers tending to zero, contradicting the preceding estimates on that sequence.

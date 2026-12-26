# TRANSFER T35 · Moving the hull under a scalar volume charge

26 December 2026. We compute the charged boundary functional, the first two volume terms for a local deformation and a bound on the number of near-minimum patches. The boundary change is relevant even when the volume derivative in the interior is small.

## 1. Statement

Use the solid unit ball in three dimensions, \(v=4\pi/3,\ \rho=1/(4\pi),\ w=e/(v\,12\pi c_3)\) in the labelled convention. Use the successful grand law on lists of vertices with count factorials at intensity \(w t^2\,dy\) against ordinary volume, t real, weighted by \(\exp(-aZ)\), with
\[
  U=|K|/v,\quad Z=t(1-U),\quad K=\operatorname{conv}\Xi,\quad
  M=\#\Xi,\quad R=t^{1/3},\quad -1+(\log t)^{-B}\le a\le A .
\]
Here \(\Xi\) is the vertex list, A and B fixed positive, and estimates are uniform as \(t\to\infty\). Put \(Y=t(G_K-1)\) on directions, with \(G_K\) the gauge and Y zero unless K contains the half ball. A tilde permits fixed logarithmic powers. Negligible means smaller than every inverse polynomial.

**Motion.** For a real \(C^1\) physical velocity V near the ball, write \(V_\partial(o)=o\cdot V(o)\), \(N(f)=\sum_{y\in\Xi} f(y)\) and
\[
 \begin{split}
 C_V(f)&=w t^2\int_{\partial K} f(y)(V(y)-\mathcal L_K V(y))\cdot n_K(y)\,dS(y),\\
 S_a&=N(\operatorname{div} V)+C_V(1)-a D_V Z,\\
 \mathcal B^a_V(T)&=3E[(M+a t U)V_\partial(o_*)T(\Xi/r_*)].
 \end{split}
\]
Here \(\mathcal L_K\) interpolates affinely on triangular facets, using physical area and exterior normals, with the integral zero on nonfull or nongeneric lists. The largest radius and its direction are \(r_*,o_*\), with zero boundary contribution on empty lists and null ties. The U in the multiplier is evaluated on the original list. \(D_V\) denotes the derivative moving all vertices with velocity V, zero for empty lists. For any bounded hull observation H Lipschitz in Hausdorff distance on nonempty hulls, with a finite empty value, use real \(C^1\) tests \(f_j\) on a neighborhood of the ball, real constants \(c_j\), \(J=\{1,\ldots,m\}\) with \(m\ge0\), \(X_I=\prod_{j\in I}(N(f_j)-c_j)\), \(f_I=\prod_{j\in I}f_j\). Then
\[
 \boxed{
 \begin{split}
 \mathcal B^a_V(H X_J)
       ={}& E[(D_V H+S_a H)X_J]
         +\sum_{j\in J} E[H X_{J\setminus\{j\}} N(V\cdot\nabla f_j)]\\
          &+\sum_{\varnothing\ne I\subset J}
                                  E[H X_{J\setminus I} C_V(f_I)] .
 \end{split}}                                                         \tag{1}
\]
This identity holds for any fixed \(t>0\) and real a.

**Volume derivative.** Use a fixed frame with pole e and horizontal projection P in that frame. Put \(x=\sqrt t P y,\ d=t(1-e\cdot y)\). Use CELL V310 (1), the velocity in these coordinates
\[
  \zeta(d/t)(-\nabla p(x),\,2p(x)-x\cdot\nabla p(x)),\qquad
  p(x)=L\psi(x/L),
\]
with smooth \(\zeta\) equal to one up to \(1/4\) and zero from \(1/2\) on. For \(L\asymp R\) allow smooth real \(\psi\) of subpower support radius and subpower derivatives through order four including zero. Define
\[
         \theta_L(u)=(Lu/\sqrt t,\sqrt{1-L^2|u|^2/t}),\qquad
         h_L=Y\circ\theta_L/L,\quad \lambda=L^3/t.
\]
Then off negligible probability
\[
 \boxed{
  D_V Z=6\rho\lambda\int\psi\,du
      -\frac{3\rho\lambda}{L}\int
         (h_L(u)+\lambda |u|^4/8)\Delta\psi(u)\,du
      +O(t^{-2/3+o(1)}).
 }                                                                     \tag{2}
\]
For \(t^\alpha\le L\le R\) with any fixed \(0<\alpha<1/3\), and a fixed smooth \(\psi\) supported inside the open unit disk, we also have off negligible probability
\[
                 |S_a|\le\widetilde O(1),\qquad
                          |D_V Z|\le C L^3/t .                         \tag{3}
\]

**Competing patches.** In this statement take \(h=h_R\) on the chart disk \(D_H=\{|u|\le H\}\), \(1\le H=t^{o(1)}\). Use any nonempty compact deterministic set of labels
\[
 \mathcal A\subset D_H\times\{c:H^{-1}\le |c|\le H\}\times\mathbb R,
 \qquad m_*=\min_{(u,c,b)\in\mathcal A}(c h(u)+b).
\]
For \(t^\alpha/R\le\delta\le1\) group the labels by closed regular grid squares of mesh \(\delta\) containing u and by sign of c, counting boundary labels in all incident squares. For each nonempty group i let \(m_i\) be its minimum. Then for fixed positive integer k,
\[
 \boxed{
       E\left(\sum_i e^{-(m_i-m_*)/\delta}\right)^k\le t^{o(1)} .
 }                                                                     \tag{4}
\]
Moreover, for every fixed \(D>0\), \(t^{-D}\le l\le1\) and every real z,
\[
                  \Pr(|m_*-z|\le l)\le l\,t^{o(1)} .                  \tag{5}
\]
With unit coefficients, labels in a single scaled cap of radius \(R/4\) and no sign change, the last multiplier is a fixed logarithmic power. In particular (4) gives the second input of T34 §2 for the charged law by its mesh comparison. No assertion here supplies the projected count input (4) of that section.

Use T5 (1)–(4) with §2, T6 (1)–(2), T16 (2)–(4) with the extensions there, T17 (1), CELL F566 (1) with §2, V310 (1)–(2) with §2, the geometric calculations of S311 §3 through (7) and C315 §2 at (3), N413 §§2–3 at (2) and (6)–(8), and P416 §2. We use the deterministic motion calculations and the minimum arguments, verifying the changed-law estimates below.

## 2. Integrating the radius

Apply F566 (1) with \(H\exp(-aZ)\) in the unweighted law, dividing by the unweighted expectation of the charge. The product is bounded Lipschitz at fixed parameters by the Hausdorff volume bound of F566 §2. Its derivative gives exactly the displayed \(S_a\), with no change in \(C_V(f_I)\). The left hand side has the charge taken on the divided list, so one must still change it to a boundary term under the charged law.

At every count \(n\ge1\) disintegrate by the label of largest radius, the divided list and \(s=r_*^3\). The radial factor is proportional to \(s^{n-1}ds\) by common dilation as in F566 §2. With \(u_0\) the volume fraction of the divided hull, \(U=s u_0\). The boundary evaluation follows from
\[
 \int_0^1(n+a t s u_0)s^{n-1}\exp(-a t(1-s u_0))\,ds
                           =\exp(-a t(1-u_0)).
\]
This is the integral of a derivative. It includes \(u_0=0\). The other factors in the boundary term depend only on the divided list and count. The unweighted radial integral of n is one in this convention, proving (1). In particular no pointwise positivity of \(M+a t U\) is needed for the identity.

We record two consequences for estimates. The good lists from T5, T6, T16 and T17 have
\[
 |M-t|\le\widetilde O(\sqrt t),\quad
 1-U\le\widetilde O(t^{-2/3}),\qquad
             c t(\log t)^{-B}\le M+a t U\le C t                     \tag{6}
\]
with negligible exceptions. All fixed moments of the count are polynomial, by the lift. Also \(1-r_*\le(\log t)^{B+4}/t\) except with negligible probability. Indeed given the divided list and n the density of s is proportional to \(s^{n-1}\exp(a t s u_0)\). For n within the good count bound its log derivative is at least \(c t(\log t)^{-B}\) throughout \((0,1)\), and on \([1-1/t,1]\) it is at most \(C t\). Compare the integral below the indicated gap from one with the last interval of length \(1/t\). This proves the claimed bound since \(s\le r_*\). A divided list on the good event has the same hull geometry bounds up to enlarged logarithmic powers.

## 3. Geometry of a velocity

Take the good lists of (6), T5 and T6 or their T16 versions. The scaled Lipschitz bound on Y is logarithmic from the tangential covector estimate, and every facet has logarithmic diameter in the scaled metric. Work first with support \(|x|\le R t^{o(1)}\) as in (2). All surface terms of the velocity are on the upper graph \(d=D(x)\), the least d at fixed x. The transition of \(\zeta\) in this cylinder is interior, and the lower graph is inactive. In a neighborhood covering all contributing faces the supporting slope m satisfies \(|m-x|\le t^{o(1)}\). Indeed the unit normal differs from the ray by \(\widetilde O(t^{-1/2})\) and \(m=\sqrt t P n_K/(e\cdot n_K)\), giving also an error \(O(|x|^3/t)+\widetilde O(|x|t^{-2/3})\). These are the bounds of V310 §2 allowing subpower enlargement. For the smaller fixed bump of (3) all these losses are only logarithmic.

On an upper facet, with projected barycentric weights \(\beta_i\), write \(f_m(x)=2p(x)+(m-x)\cdot\nabla p(x)\). The oriented area formula of S311 §3 gives
\[
  B_V=-C_V(1)=w\int(f_m(x)-\sum_i\beta_i f_m(x_i))\,dx ,
  \qquad
              D_V Z=\frac{3\rho}{t}\int\sum_i\beta_i f_m(x_i)\,dx .
\]
Indeed \(t^2 n_K\cdot V\,dS=-f_m(x)\,dx\), interpolation gives the volume derivative, and \(1/v=3\rho\). The Hessian of \(f_m\) is \((m-x)\cdot\nabla^3 p\). Its bound \(L^{-2}t^{o(1)}\) and the subpower face diameters yield \(|B_V|\le t^{o(1)}\) by cancellation of the linear Taylor term and the support area \(L^2 t^{o(1)}\). For (3) this gives a logarithmic bound. There also \(|f_m(x_i)|\le C L\), giving the second part of (3). At vertices \(N(\operatorname{div}V)=-\sum\zeta(d/t)\Delta p(x)\) since the transition is inactive. For (3) replacing each affected position by its unit direction costs \(\widetilde O(Lt^{-2/3})\) in sum, by T6 counts and the derivative bound on \(\Delta p\). Apply T6 (2) with the test scaled by a constant times L, centered using the actual mean count \(E M\). This costs \(\widetilde O(1)\) after scaling back. The integral has bound \(O(L^3/t)\) because \(\int\Delta p=0\) and the area factor in x is \(1+O(L^2/t)\). This proves (3).
For (2), integrate by parts in x using \(m=\nabla D\) almost everywhere. With \(Q=|x|^2/2\),
\[
 D_V Z=\frac{3\rho}{t}\left(2\int p\,dx
                       -\int(D-Q)\Delta p\,dx-B_V/w\right).
\]
There are no interior edge terms since D is continuous and locally Lipschitz. Write r for the norm of the surface point at x and \(\theta\) for its direction. On the required disk
\[
 \begin{split}
 D(x)&=t(1-\sqrt{r^2-|x|^2/t})
       =t(1-r)+|x|^2/(2r)+|x|^4/(8t r^3)+O(t^{o(1)}),\\
 D-Q&=Y(\theta_L(x/L))+|x|^4/(8t)+O(t^{o(1)}).
 \end{split}
\]
Indeed \(|x|^6/t^2\le t^{o(1)}\), \(1-r\le\widetilde O(t^{-2/3})\), and \(Y(\theta)=t(1/r-1)\) differs from the first term by \(\widetilde O(t^{-1/3})\). Replacing \(\theta\) by \(\theta_L(x/L)\) costs \(\widetilde O(|x|t^{-2/3})\) in height. Since \(\int|\Delta p|\,dx\le L t^{o(1)}\), scaling \(x=Lu\) proves (2). All exceptional errors against bounded polynomial factors cost negligibly by the good probability and moment bounds. For example \(|D_V Z|\) has a polynomial bound everywhere it exists by Hausdorff volume control.

For use at an arbitrary deterministic pole e take a nonnegative smooth bump \(\psi\) supported inside the open unit disk and one on the half disk, or its negative. For \(t^\alpha\le L\le R\) the resulting change of \(Y/R\) per unit displacement parameter has absolute bound \(C L/R\) on the good lists, is zero outside scaled chord \(4L\) about e and has the chosen sign and magnitude at least \(L/R\) inside \(L/4\). These estimates also hold for one-sided difference quotients in the limit uniformly over rays, with the strict inequality in the inner estimate allowed to relax to equality. Here the patch chart at e may differ from the observation chart. To check this, at a generic full list all incidences are stable for sufficiently small displacement. The vertices at a ray of an affected triangle are within logarithmic scaled distance of one another. The derivative of Y along that ray is
\[
         \frac{e\cdot n_K}{r^2(n_K\cdot\theta)}
                         \sum_i\beta_i f_m(x_i)
\]
by differentiating the point \(r\theta\) as in C315 §2. The prefactor tends to one uniformly in the patch. Throughout the inner cap the terms are exactly \(\pm2L\), and in the remaining region they are \(O(L)\). The same bounds with slack hold along a sufficiently short segment at each such list by continuity on its finitely many faces. A ray can switch containing faces along the segment, but the radial formula is piecewise differentiable with the bounds on each piece by the finite determinant tests of C315. Integrating gives the asserted uniform limits.

## 4. Thresholds

For the Lipschitz hull observations below one may compute all gauges with the half ball adjoined before applying (1), assigning any bounded empty value. Indeed for bodies containing the half ball the gauges on unit directions are Lipschitz in Hausdorff distance by mutual inclusion after dilation. Pointwise minima over a compact label set with coefficient bound H preserve a finite Lipschitz constant, and our bounded functions of them have polynomial Lipschitz constants at the stated scales. The resulting observations equal the intended ones with a neighborhood of agreement on the good lists, including after division by the largest radius. Failure errors are negligible including for derivatives by the polynomial Lipschitz bounds. This convention avoids differentiating the half-ball cutoff. Derivatives of the observations in (1) exist almost surely by F566. Bounds via one-sided quotients suffice even when there are ties of minimizing labels.

For (5) cover the label locations by \(O((1+H)^2)\) closed scaled caps of radius \(R/4\), grouping labels by cap and sign. Use \(L=R\) for the corresponding signed bump increasing each label value of one group. The group's minimum changes with lower derivative \(1/H\) and upper derivative \(C H\) on good lists. Test a smooth nondecreasing function of this minimum valued in \([0,1]\) with derivative at least \(1/(10l)\) on \([z-l,z+l]\) and at most \(1/l\) everywhere. The expected derivative of this observation is logarithmically bounded by (1),(3) and the boundary estimate
\[
            3E[|M+a t U|\,|V_\partial(o_*)|]\le C L^3/t .             \tag{7}
\]
Indeed the velocity on the sphere has normal component at most \(C L/t\), supported in scaled radius \(2L\), and rotational invariance gives the area fraction \(O(L^2/t)\) against the invariant weight of mean \(O(t)\). This proves the claimed probability for a group, with factor H and a logarithmic power, and a union bound proves (5). For a single cap with all coefficients one, both the derivative bound and the group count lose no H. The proof uses the same increasing threshold as P416 §2 with the infinitesimal formula in place of a finite difference.

## 5. Counting competing locations

Put \(w_i=\exp(-(m_i-m_*)/\delta)\), \(W=\sum_i w_i\). There are at most \(O((1+H/\delta)^2)\) groups. We use N413's comparison of increasing group minima. For each fixed k the hull tests \(W^{k-1}\) and \(-w_i W^{k-1}\) have polynomial bounds and Lipschitz constants in the adjoined convention. In particular the exponents are nonpositive regardless of the label offsets. Write \(\widehat W\) for the test on the divided list. On good lists
\[
           1\le W,\qquad
          \widehat W^{k-1}\le 2W^{k-1}
\]
eventually, since division multiplies the gauge by \(r_*\), changing h by at most \(\widetilde O(1/R)\), and \(H/(R\delta)\le t^{-\alpha+o(1)}\). For any of the signed bumps at \(L=dR\le R\), the absolute derivative of \(W^{k-1}\) is at most \(C_k dH W^{k-1}/\delta\) on good lists by §3. These bounds follow also from difference quotients of each log weight.

We first control the boundary when the largest direction is in the chart. With a positive bump and \(L=R\), on the exterior sphere write \(z=e\cdot o,\ u=\sqrt t P o/L\). On the active northern chart
\[
            -V_\partial(o)=\frac Lt
                    \{2z\psi(u)+(1-z)u\cdot\nabla\psi(u)\}.
\]
It vanishes off that patch, the bracket is at least one within scaled chord \(R/4\) and is bounded below by \(-C/R\) everywhere on the patch. Apply (1) to \(W^{k-1}\), using (6) to handle the sign of the multiplier on good lists. Using (3), the derivative bound and the divided comparison to pay \(O(E W^{k-1})\) for the negative part of the bracket gives
\[
 R E\!\left[\frac{|M+a t U|}{t}
             {\bf1}_{\sqrt t\,|o_*-e|\le R/4}\widehat W^{k-1}\right]
                      \le (t^{o(1)}/\delta) E W^{k-1}.                \tag{8}
\]
The same estimate holds for the entire chart enlarged by scaled distance \(10R\), by a cover with \(O((1+H)^2)\) caps. All indicators at \(o_*\) give zero on the empty list.

Fix a logarithmic power \((\log t)^p\) bounding (3) on the good lists for these bumps. Put \(D_0=H(\log t)^{p+3}\). If \(D_0\delta>1\) the total number of groups is subpower. Otherwise take \(d=D_0\delta,\ L=dR\), centering each motion at the image of the corresponding grid center, with sign chosen to raise its label values. The scaled metric in the observation chart compares to plane distances with factors between R and \(2R\), so throughout that group the lower derivative of each label is \(d/H\). Every label changes at speed at most \(C d H\), and only groups with centers within \(10d\) can be affected.

Write \(i\sim j\) for this last neighborhood, \(W_i^*=\sum_{j\sim i} w_j\), and choose one original minimizing group \(i_0\) with deterministic tie order. Put \(B_i={\bf1}_{i\sim i_0}\). If \(B_i=0\) the original minimizing value is available unchanged, so the global minimum cannot increase. Hence for the motion attached to i the upper derivative of \(w_i\) is at most
\((d/\delta)w_i(-1/H+C H B_i)\), and that of W is at most
\(C(d/\delta)H(W_i^*+B_i W)\). This gives
\[
 D_{V_i}(-w_i W^{k-1})\ge
    (d/\delta) w_i W^{k-1}
          \left\{1/H-C_k H(W_i^*/W+B_i)\right\}
\]
almost surely on good lists. Since \(W_i^*\le C D_0^2\) and \(\sum_i w_i B_i\le C D_0^2\), the sum of expected derivatives is at least
\[
            (D_0/H)E W^k-C_k H D_0^3 E W^{k-1}-{\rm negl}.
\]
By (1) the score terms in this sum have absolute cost at most \((\log t)^p E W^k+{\rm negl}\). For each largest direction at most \(C D_0^2\) boundary velocities are nonzero and then it lies in the enlarged region of (8). Each velocity has magnitude in the normal direction at most \(C dR/t\), and \(|\widehat w_i|\le1\). Thus by (8) the summed boundary cost is at most \(C D_0^2 d(t^{o(1)}/\delta) E W^{k-1}\). The polynomial number of terms allows discarding all the exceptional costs. Absorb the score cost using \(D_0/H=(\log t)^{p+3}\). This bounds \(E W^k\) by \(t^{o(1)} E W^{k-1}\), giving (4) by induction. All assertions concern the charged grand law.

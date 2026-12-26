# TRANSFER T44 · The matched wall law at a scalar missing-volume charge

26 December 2026. We identify the change of critical radius in the charged grand ensemble. The bulk curvature, the volume derivative and the contact must be scaled together. We obtain a height response through the critical scale and an increasing-disk coupling to the same planar field as for the unweighted ball. A comparison of finite fields suffices before passing to the known limit.

## 1. Statement

Use the solid unit ball, \(v=4\pi/3,\ \rho=1/(4\pi),\ w=e/(v\,12\pi c_3)\) in the labelled convention, \(t\to\infty\) real, \(R=t^{1/3}\). Use the successful grand law with count factorials at intensity \(w t^2\,dy\) against ordinary volume, hull K, M vertices and additional weight \(\exp(-at(1-U))\) for \(U=|K|/v\). Take
\[
           q=1+a,\qquad (\log t)^{-B}\le q\le A,\qquad
           L_*=(t/q)^{1/3}
\]
with fixed \(B>0,\ A\ge1\). Fix a deterministic frame with pole e and orthonormal horizontal projection P. Write \(Y=t(G_K-1)\) on directions, with \(G_K\) the gauge, using zero off half-ball inclusion. Put
\[
     \theta_L(u)=(Lu/\sqrt t,\sqrt{1-L^2|u|^2/t}),\qquad
     h_L(u)=Y(\theta_L(u))/L,\qquad a_0=3\rho/8,\quad b_0=3\rho .
\]
Use \(D_c=\{|u|\le c\}\). For a real smooth planar function \(\psi\) let
\[
          H_L(\psi)=\int h_L(u)\psi(u)\,du .
\]

**Response.** Fix \(0<\alpha<1/3\), \(t^\alpha\le L\le R t^{o(1)}\). Use \(n=t^{o(1)}\) deterministic finite signed measures \(\nu_i\) on a disk of radius \(t^{o(1)}\) with total variations at most \(t^{o(1)}\), \(X_i=\int h_L\,d\nu_i\). Take a bounded real \(C^1\) function F on \(\mathbb R^n\) with it and each partial bounded by subpowers, and \(\psi\) compactly supported in that disk with derivatives through seven including zero bounded by subpowers. Let \(Q_{t,a,L}(du,dh)\) have Lebesgue spatial marginal on the disk. Its conditional field at u is the profile computed with the hull divided by its greatest vertex radius, given a nonempty list and greatest-vertex direction \(\theta_L(u)\), in area disintegration. There is **no** additional count bias in this definition. Thus \(h(u)=0\) almost everywhere for this measure, including under the zero convention. Then
\[
 \boxed{
 \begin{split}
 E\left[\left(a_0 H_L(\Delta^2\psi)+b_0 q\frac{L^3}{t}\int\psi\right)F(X)\right]
  ={}&\sum_i \left(\int\psi\,d\nu_i\right)E[\partial_i F(X)]\\
     &+b_0 q\frac{L^3}{t}\int\psi(u)F(X(h))\,dQ_{t,a,L}
               +O(t^{o(1)}/L).
 \end{split}}                                                           \tag{1}
\]
Here \(\Delta\) in a planar expression is the planar Laplacian and \(X(h)\) uses h instead of \(h_L\).

**Coupling.** For some \(\gamma>0\) there is a coupling of \(h_{L_*}\) and the stationary field \(h_\infty\) of CELL U382 (1) with
\[
 \boxed{
      E\|h_{L_*}-h_\infty\|_{C(D_{t^\gamma})}\le C t^{-\gamma}.
 }                                                                       \tag{2}
\]
This holds uniformly in the stated charge range. The norm is the supremum. These are grand law conclusions. Subpower bounds allow every fixed positive loss with corresponding onset along the common ranges. Tildes allow fixed logarithmic powers. Negligible means smaller than every inverse polynomial.

Use T5 (1)–(4) with §2, T6 (1)–(3), T16 (2)–(4), T17 (1) and §2, T35 (1)–(3),(6) with §§2–4, T38 (1)–(2) with §5, T42 (1)–(2), CELL V310 (1), S311 §3 at (7), H314 §2 at (3)–(4), U382 (1), T387 (1)–(2), V388 §§1–4, Q391 §§1–3, R393 (2) with §§2–3, W449 §§1–3. The last three height notes concern the original unweighted law. We detail the uniformity and the log-loss stability required for the charged comparison.

## 2. Interior terms

Use scaled chord distance \(\sqrt t|\theta-\theta'|\) and area \(dA\) and Laplacian \(\Delta_S\) at radius \(\sqrt t\). On the good geometry T5, T6, T16 and T17, contact normals and vertex directions are within a fixed logarithmic scaled distance and \(\sup Y\le\widetilde O(R)\) with scaled Lipschitz bound logarithmic. All derivatives in the motion will be used in expectation. Exceptional probability costs with arbitrary polynomial savings suffice, because the factors and their derivatives have polynomial bounds in t and the count, with polynomial count moments. In applying the exact T35 (1) to F use the gauge with the half ball adjoined, which agrees locally on good lists and after the radial division there. This yields a bounded Lipschitz observation at each fixed t. The divided and original tests can be restored at negligible cost when off the good geometry.

Take the motion of T35 with \(x=\sqrt t P y,\ d_y=t(1-e\cdot y)\), potential \(p(x)=L\psi(x/L)\), \(g=\Delta p\), velocity \((-\nabla p,2p-x\cdot\nabla p)\) with its axial cutoff. Use scaled directional coordinates \(\xi=\sqrt t P\theta\) in the northern chart. Let
\[
       X_{\Delta\psi}=\frac1L\int \Delta\psi(\xi/L)
                  \left(\sum_{y\ {\rm vertex}}\delta_{\theta_y}-\rho\,dA\right),
\]
with test zero off this chart. By T42,
\[
       E[X_{\Delta\psi} F(X)]
                   =(\rho/4)E[H_L(\Delta^2\psi) F(X)]+O(t^{o(1)}/L).
                                                                         \tag{3}
\]
Indeed \(F(X)\) is a test of \(Y/L\) with deterministic sensitivity \(\sum_i\|\partial_i F\|_\infty|\nu_i|\) pushed onto directions. Use patch scale \(L_0=\min(L,R)\), so in the argument \(Y/L_0\) the sensitivity is multiplied by \(L_0/L\). Cover the support of \(\Delta\psi\) by \(t^{o(1)}\) smooth bounded-overlap patches of scale \(L_0\) by a planar partition. The derivatives through five meet T42 after normalization by a subpower, since the chart metric after dividing by \(L^2\) is uniformly comparable to the flat one through the needed orders. Sum the tests before computing the projected integral. In
\[
             L^{-1}\int Y\,\Delta_S[\Delta\psi(\xi/L)]\,dA
\]
subtract the central height since the Laplacian has zero integral. The oscillation after division by L is subpower. The metric and area conversion from \(u=\xi/L\) costs \(O(t^{o(1)}L^2/t)=O(t^{o(1)}/L)\) by the orthographic metric \(I+(L^2/t)uu^\top/(1-L^2|u|^2/t)\) after scaling. This proves (3), including atoms in the height observation.

We now compute the score \(S_a=N(\operatorname{div} V)+C_V(1)-aD_V[t(1-U)]\) in T35. On good lists
\[
 \begin{split}
 -N(\operatorname{div} V)&=X_{\Delta\psi}
                     +2\rho(L^3/t)\int\psi+O(t^{o(1)}/L),\\
 -C_V(1)&=(\rho/2)H_L(\Delta^2\psi)
                     +4\rho(L^3/t)\int\psi+O(t^{o(1)}/L),\\
 D_V[t(1-U)]&=6\rho(L^3/t)\int\psi+O(t^{o(1)}/L).
 \end{split}                                                             \tag{4}
\]
The second line holds at any prescribed polynomial probability accuracy. For the first the divergence on contributing vertices is \(-g\) at their physical horizontal coordinates. Replacing these by \(\xi\) costs \(O(t^{o(1)}Lt^{-2/3})\) in total by the count and derivative bounds. The mean area term is
\(\rho\int g(\xi)(1-|\xi|^2/t)^{-1/2}\,d\xi\).
The flat integral vanishes, and \(\int|\xi|^2\Delta p=4\int p\), giving the displayed term up to \(O(t^{o(1)}L^5/t^2)\).

For clarity about the enlarged supports in the second line, write \(A_F\) for the slope on an upper facet \(d_y=A_F\cdot x+c_F\), and set \(u_F=A_F-x\). All contributing faces are in the upper chart with the cutoff inactive. As in T35 §3, \(|u_F|\le t^{o(1)}\) since the sphere slope error costs \(O(t^{o(1)}L^3/t)\). The interpolation defect in \(-C_V(1)\) uses
\[
        f_F(x)=2p(x)+u_F\cdot\nabla p(x),\qquad
       -C_V(1)=w\int(f_F(x)-\textstyle\sum_i\beta_i f_F(x_i))\,dx ,
\]
where \(x_i,\beta_i\) are the projected triangle nodes and barycentric weights. Its Hessian is \(u_F\cdot D^3p\) and its third derivative is \(-D^3p+u_F\cdot D^4p\). Taylor expansion as in S311 (7) gives the triangle statistic of T38 (2) with error \(O(t^{o(1)}/L)\), using fourth derivative \(O(t^{o(1)}/L^3)\), logarithmic offsets and area \(L^2 t^{o(1)}\).
Here is the extension of the last step of T38 §5 to these supports. Use the angular tensors \(T=M_2/2,\ J_3=P^{\otimes3} M_3\) of T38 §1, \(E T=\tau I\) in tangent coordinates, and \(Q_t(\xi)=t(1-\sqrt{1-|\xi|^2/t})-|\xi|^2/2\). Write \(Y(\xi)\) by composition in this chart. At \(x=r\xi\) for the radial value r, the physical offsets differ from the projected angular offsets by \(O(t^{o(1)}(t^{-2/3}+L/t))\), the weights by \(O(t^{-2/3+o(1)})\), and the area factor from one by \(O(t^{o(1)}(L^2/t+t^{-2/3}))\). These follow by the angular barycentric formula and radial projection as in H314 §2, since the incident diameters are logarithmic and \(|\xi|\le L t^{o(1)}\). For the slope use the supporting covector \(\ell\) normalized by \(\ell\cdot y=1\). Then
\[
  \nabla_\xi Y=(\ell\cdot e)(A_F-\xi/\sqrt{1-|\xi|^2/t}),\qquad
  \ell\cdot e=1+O(t^{o(1)}(t^{-2/3}+L^2/t)).
\]
Hence \(u_F=\nabla_\xi(Y+Q_t)+O(t^{o(1)}/L)\) with \(|\nabla Q_t|\le t^{o(1)}\). The change of argument from x to \(\xi\) in \(D^3p\) costs \(O(t^{-2/3+o(1)})\) after integration. The mean tensor gives the trace with \(2w\tau=\rho+\widetilde O(t^{-2/3})\) by T6, T16 and T17. Its projected identity differs from \(I_2\) by \(O(t^{o(1)}L^2/t)\). Thus after integration by parts the result, up to \(O(t^{o(1)}/L)\), is
\[
 \frac\rho2\int (Y+Q_t)\Delta g\,d\xi
   +w\int\left(\tfrac16 J_3:D^3p
       -(PTP^\top-\tau I_2):D^3p[\nabla_\xi(Y+Q_t)]\right)d\xi .
\]
The second integral costs \(O(t^{o(1)}/L)\) at any fixed polynomial probability accuracy by T38 (1) at a containing disk of scaled radius \(L t^{o(1)}\). The tests after multiplication by \(L^2\) are bounded by subpowers, including the metric factors for the scaled gradient and the area change. Odd tangent tensors and the product of the centered second tensor with the slope have zero mean by rotation at the ray. For the first integral use \(Q_t=|\xi|^4/(8t)+O(t^{o(1)}L^6/t^2)\) with \(\Delta^2|\xi|^4=64\). This proves the second line of (4).

For the last line of (4), the interpolated expression in T35 §3 gives
\[
            D_V[t(1-U)]=\frac{3\rho}{t}\int\sum_i\beta_i f_F(x_i)\,dx .
\]
The difference from \(2p(x)\) in the integrand is subpower by the slope and diameter bounds. Its cost \(O(t^{o(1)}L^2/t)\) is allowed, proving the line.

## 3. Motion and boundary response

The velocity of \(h_L\) is \(2\psi+O(t^{o(1)}/L)\) in the uniform one-sided difference bounds of T35 §3. Indeed the preceding interpolant estimates apply at each active ray, with \(x=r\xi\), and the normal multiplier \(e\cdot n_K/(r^2 n_K\cdot\theta)\) differs from one by \(O(t^{o(1)}(t^{-2/3}+L^2/t))\). Inactive rays on this chart satisfy the same formula, since every incident vertex is in the upper patch when the leading test can be nonzero. The finite-face argument of T35 §3 bounds the limits uniformly, also across switches of the incident face. Thus
\[
       E D_V F(X)=2\sum_i\left(\int\psi\,d\nu_i\right)E[\partial_i F(X)]
                                                     +O(t^{o(1)}/L).
\]
Here F need only be \(C^1\), since a bounded Lipschitz hull test is permitted and the first partial bounds control its derivative error.

Let \(o_*\) be the greatest-radius direction on nonempty lists, with radius \(r_*\), and write \(\widehat X\) for measurements on the divided hull. At the sphere point \(\theta_L(u)\) put \(z=(1-L^2|u|^2/t)^{1/2}\). Then
\[
         -V_\partial=\frac L t\{2 z\psi(u)+(1-z)u\cdot\nabla\psi(u)\}.
\]
It vanishes off the upper patch. The boundary in T35 (1) is
\[
 3E[(M+atU)V_\partial(o_*)F(\widehat X)]
          =-6\rho q\frac{L^3}{t}\int\psi(u)F(X(h))\,dQ_{t,a,L}
                                    +O(t^{o(1)}/L).                    \tag{5}
\]
To see this use the **original** U in the multiplier. It gives \(M+atU=qt+\widetilde O(\sqrt t)\) except on negligible failures by T35 (6). The support fraction \(O(t^{o(1)} L^2/t)\) and absolute speed \(O(t^{o(1)}L/t)\) make this replacement cost \(O(t^{-1/2+o(1)})\). The greatest direction conditional on a nonempty list is uniform by rotation, with the nonempty probability differing from one by a negligible amount. Its area-probability element on the chart is \(\rho L^2\,du/(tz)\), so replacing the bracket divided by z by \(2\psi\) costs \(O(t^{o(1)}L^5/t^2)\). This proves (5) with the stated conditional probability kernel, without interpreting a potentially signed multiplier as a density.

Insert (3)–(5) into the exact T35 (1). The projected count and facet give the coefficients \(\rho/4,\rho/2\) on the same height functional. The three scalar terms in \(-S_a\) give \(2\rho+4\rho+6a\rho=6q\rho\) times \((L^3/t)\int\psi\). Dividing by two gives (1). In particular when \(qL^3/t\) is small one may omit both terms with \(b_0\) at additional cost \(O(t^{o(1)}qL^3/t)\), recovering the response across radii needed in the W449 calculation.
## 4. Comparing finite fields

Take \(L=L_*\), so the coefficient multiplying \(b_0\) in (1) is one. Compare this field with the unweighted grand field **at the same t** using L equal to R on that side. Along every sequence
\[
           \exp(\sqrt{\log t})\le S=t^{o(1)}
\]
we claim there are couplings with
\[
         E\|h_{L_*}-h'_R\|_{C(D_{S^{1/3}})}\le S^{-2/3+o(1)}           \tag{6}
\]
where \(h'_R\) is the unweighted field. We use the proof of V388 with varying local bounds and verify the resulting losses, since that theorem is stated at a fixed bound.

For both finite fields on \(D_{4S}\), at every center in \(D_{3S}\), the two terms in V388 (1) are at most \(S^{o(1)}\). These terms are the fourth norm of the local \(C^{1/2}\) norm on the disk of radius two and its integral against contact with location in the disk of radius one. Indeed on good lists the supremum and Lipschitz bounds are logarithmic on the whole chart, since \(R/L\) is bounded here and the scaled chart derivative is at most \(2L\). The divided field has the same bounds by T35 (6). The good condition for these bounds can be taken rotation invariant, requiring global geometry and a lower bound for \(r_*\), hence its conditional failure given the greatest direction is negligible for almost every direction. Even off these conditions, when a gauge is used its body contains the half ball, giving deterministic polynomial bounds by sublinearity. Finally logarithmic powers are \(S^{o(1)}\) here.

Use \(k=2,\ a_0,b_0\) in V388. The two test families of R393 §2 are enough. Every fixed derivative in them is bounded by a fixed power of S, and there are at most \(C S^{202}\) coordinates of total variations bounded by fixed powers of S. Consequently (1) holds with error at most \(S^{-1800}\|F\|_{(2)}\) for all these tests eventually along the sequence. Here the norm bounds the value and coordinate partials through order two. Normalize F first. Uniformity follows also by selecting a violating deterministic sequence if necessary.

We record the details of the comparison. Set \(r=S^{1/3}\), \(\sigma=S^{-12}\), and use a fixed smooth nonnegative even mollifier of mass one and radius one at scale \(\sigma\), denoted by \(\omega_\sigma\). For either field h,
\[
                     E\min_{D_r}h\le S^{-2/3+o(1)} .                   \tag{7}
\]
Indeed use the soft minimum of V388 §2 on the mollified readings on the mesh \(\sigma\) in \(D_{r/2}\), at temperature \(S^{-2}\) with the average in the logarithm. Clip as there above \(S^2\). It dominates the raw minimum on \(D_r\) truncated at \(S^2\), has second norm \(S^{o(1)}\) by using one grid reading, and has test norm \(O(S^4)\). With the fixed nonnegative bump at radius \(r/4\) the derivative term in (1) costs at most one by the normalized weights. The \(H_L(\Delta^2\psi)\) term costs \(S^{o(1)}r^{-2}\) by the local bounds and Cauchy–Schwarz. On a contact in this support there is a mesh point within \(\sigma\). Thus the contact integral costs at most \(r^2 S^{o(1)}(\sigma^{1/2}+S^{-2}\log S)\) by the local contact bound, \(h(u)=0\) there, and a unit-disk covering. Divide by the bump integral of order \(r^2\) and bound the truncation error by \(S^{-2}E h(0)^2\) to prove (7).

Next follow V388 §3 at mesh \(l=S^{-100}\), with \(\chi\) a fixed smooth bulk cutoff at scale S, equal to one on \(D_S\), supported in \(D_{2S}\). For centers \(u_i\) with positive cutoff, take \(\phi_i=l\chi(u_i)^2\omega_\sigma(\cdot-u_i)\). Apply T387 (2) to the nonnegative vector of readings against \(\phi_i\), the vector of forces \(a_0\int h\Delta^2\phi_i+b_0\int\phi_i\), and similarly on the other side. The positive definite Gram matrix uses the \(\phi_i\) in planar \(L^2\), by the finite distinct-translate argument of V388 (Fourier transform near zero). The contact measures are images of \(b_0\phi_i(u)dQ\) under the whole vector. They have masses \(O(l)\). All moment and diagonal bounds of T387 are \(S^{o(1)}\), since \(l\sigma^{-4}\le1\) and \(l^2\sigma^{-2}\le1\). The sum of the contact first moments of the corresponding coordinates is at most \(S^{2+o(1)}\sigma^{1/2}\), by the same local contact bound and \(l^2\sum_i\omega_\sigma(u-u_i)\le C\). With \(d\le C S^{202}\) in T387 and error \(S^{-1800}\), its additional cost is at most \(S^{-46+o(1)}\).

Write \(v_1=\omega_\sigma*(h_{L_*}-h'_R)\) on \(D_{3S}\) in the resulting coupling, filling the fields conditionally on the finite vectors. The constant forces cancel. The Riemann sum from T387 therefore gives
\[
          E\int\chi^4 v_1\Delta^2 v_1\le S^{-4+o(1)} .
\]
The discretization error is at most \(S^{2+o(1)}l\sigma^{-5}\), since each differentiated convolution of order j has second norm at most \(S^{o(1)}\sigma^{-j}\) at each point. To see the interior cost explicitly use
\[
 I=E\int\chi^4|\Delta v_1|^2,\quad J=S^{-2}E\int\chi^2|\nabla v_1|^2,
 \quad K_0=S^{-4}E\int_{D_{2S}} v_1^2\le S^{-2+o(1)} .
\]
Integration by parts as in V388 §4 gives \(J\le\sqrt{IK_0}+C\sqrt{JK_0}\) and \(I\le S^{-4+o(1)}+C\sqrt{IJ}+C\sqrt{IK_0}\), hence \(I+J\le S^{-2+o(1)}\). Rescale to unit radius and cut off inside \(D_1\), retaining \(D_{1/2}\) in rescaled coordinates. The squared norms of the function and its Laplacian have expectations at most \(S^{o(1)}\). Fourier inversion with Cauchy–Schwarz as in V388 §4 bounds the expected oscillation on \(D_r\) in original variables by \(S^{o(1)}(r/S)\sqrt{\log S}\). The expected supremum cost of removing the mollifier on \(D_{S/2}\) is at most \(S^{1/2+o(1)}\sigma^{1/2}\) by the fourth moments on unit disks. Finally for two continuous functions the difference of the minima lies between the extrema of their difference. Use (7) for both nonnegative fields and the oscillation to get (6).

As in R393 §3, there must exist some fixed \(0<\delta<1/12\) for which at \(S=t^\delta\) all sufficiently large t and all stated charges admit a coupling of cost at most \(S^{-1/2}\) on \(D_{S^{1/3}}\). Otherwise take successively \(\delta=1/j\), \(j\ge13\), with failures at increasing \(t_j\) such that \(\log t_j\ge j^2\). Then \(S_j=t_j^{1/j}\) is a sequence in the range of (6), contradicting that estimate. Couple the resulting unweighted field in turn by R393 (2) to the stationary field U382, using conditional sampling on continuous field spaces. Decreasing the exponent to cover both disk radii and both costs proves (2). The comparison did not assume unweighted uniform local moment constants under the changed law.

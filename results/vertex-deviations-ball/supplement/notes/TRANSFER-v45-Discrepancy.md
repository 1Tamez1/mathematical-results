# TRANSFER T45 · The sampling discrepancy at matched volume weights

26 December 2026. At a scalar volume charge, the discrepancy between the sum of vertex depths and the mean radial height changes by a logarithm of the charge parameter. We compare at one shared physical scale at both ends of a range of radii. The slope along the range then cancels.

## 1. Statement

Use the solid unit ball, \(v=4\pi/3,\ \rho=1/(4\pi),\ w=e/(v\,12\pi c_3)\) in the labelled convention. For real \(t\to\infty\) use the successful grand law with count factorials at intensity \(w t^2\,dy\) against ordinary volume, hull K and additional weight \(\exp(-aZ)\), with \(Z=t(1-|K|/v)\). For fixed \(B>0,\ A\ge1\) set
\[
           q=1+a,\qquad (\log t)^{-B}\le q\le A,\qquad
           X=t/q,\qquad L=X^{1/3}.
\]
Write \(T(1)=\sum_y(1-|y|)\) over the vertices. Use \(C_D\) from CELL D457R (1), and \(C_0,\mathcal D,B(t,a)\) as in T33 §1, distinguishing this covariance from the constant B. Then for some \(\gamma>0\),
\[
 \boxed{
    C_0(t,a)=E[T(1)-Z/3]=-\tfrac49\log(t/q)+C_D+O(t^{-\gamma}).
 }                                                                     \tag{1}
\]
On each fixed compact interval of positive q the error estimate holds with any fixed number of partial a derivatives at fixed t, allowing a smaller positive exponent. In particular the first line of T33 (3) holds pointwise with a power error. On such intervals T33 (1) takes the form
\[
 \boxed{\quad
   q\frac{d}{dq}\mathcal D(qX,q-1)
     =6 B(qX,q-1)-\frac8{9q}+O(X^{-\eta})
   \quad}                                                               \tag{2}
\]
for some \(\eta>0\), holding X fixed on the left. The covariance comparison in T33 (3) remains a separate condition.

Use CELL D457R (1) and §§1–3, the stationary field in U382 (1), T5 (1)–(4) with §2, T6 (1)–(3), T16 (2)–(4), T17 (1) with §2, T33 (1)–(2), T37 (5), T42 (1)–(2), T44 (1)–(2). We use only grand laws. Subpower bounds allow every fixed positive loss with corresponding onset, and tildes allow fixed logarithmic powers.

## 2. Two experiments

Work at either \((n,c)=(t,a)\) or \((X,0)\), in each case with charge parameter \(1+c\). Then \(n/(1+c)=L^3\), \(n=t^{1+o(1)}\). Let \(dA\) and \(\Delta_S\) use the sphere scaled to radius \(\sqrt n\). Put
\[
  \mu=\sum_y\delta_{y/|y|}-\rho\,dA,\qquad Y=n(G_K-1),\qquad
  \theta_s(u)=(s u/\sqrt n,\sqrt{1-s^2|u|^2/n}),\qquad
  h_s(u)=Y(\theta_s(u))/s ,
\]
using directions at a fixed pole o, omitting null origins, and setting Y to zero unless K contains the half ball. Here \(G_K\) is the hull gauge. On the good geometry T5, T6, T16, T17, \(\sup Y\le\widetilde O(n^{1/3})\), the scaled Lipschitz bound is logarithmic and the vertex count is \(O(n)\). Exceptional probability costs with arbitrary polynomial savings suffice by polynomial moments. At each vertex \(Y(y/|y|)/n=(1-|y|)+\widetilde O(n^{-4/3})\). For radial values r of K one has \(Y=n(1-r^3)/3+\widetilde O(n^{-1/3})\) and the directional mean of \(n(1-r^3)/3\) equals \(n(1-|K|/v)/3\) on this event. Consequently
\[
                  D(n,c)=n^{-1}E\int Y\,d\mu
                         =C_0(n,c)+\widetilde O(n^{-1/3}).              \tag{3}
\]

Take a fixed smooth real radial planar kernel g of unit mass, compactly supported inside the open unit disk. Write \(K_s=K_{s,n}\) of T37 §1, \(G_s=2K_s-K_s^2\) and \(D_{n,c}(s)=n^{-1}E\int G_sY\,d\mu\). For \(S=t^{1/20}\), \(s_0=S^{1/4000}\), both n are in \([S^{12},S^{24}]\). The angular averages preserve the uniform law, so
\[
        D(n,c)-D_{n,c}(s_0)=n^{-1}E\sum_y (I-K_{s_0})^2Y(y/|y|).
\]
By T37 (5) the difference of these expressions between the two experiments is \(O(S^{-1/700})\). This is the only use here of the local coupling of vertex lists.
## 3. The common slope

Let \(d=t^{-\xi}\) with a sufficiently small fixed \(0<\xi<1/100\), to be chosen. Throughout \(s_0\le s\le d L\), one has \(n^{1/100000}\le s\le n^{1/3}\) for all large t. With \(z_s(u)=\sqrt{1-s^2|u|^2/n}\) put
\[
  \phi(u)=-2g(u)-u\cdot\nabla g(u)=-\Delta\chi(u),\qquad
  \chi(u)=-\int_{|u|}^\infty r g(r)\,dr ,
\]
using radial values g and planar Laplacian \(\Delta\). Let \(F_s(\theta_s(u))=z_s(u)\phi(u)\), extended by zero off the northern chart. D457R (4) gives
\[
 \frac{d}{d\log s}D_{n,c}(s)
       =8\pi E\left[\left(s^{-1}\int F_s\,d\mu\right)W_s\right],
 \qquad W_s=h_s(0)-\int g h_s .                                         \tag{4}
\]
Indeed \(K_s\) has kernel \(s^{-2}z_s(u)g(u)\) at o against \(dA\). Its derivative replaces g by \(\phi\). Symmetry and invariance under orthogonal maps give commutation with the derivative and permit moving the derivative to the count side after differentiating \(G_s\). Integrate over the sphere of area \(4\pi n\) and use rotation invariance of the charged law. Kernels can be differentiated in the expectation at fixed n by the count moments.

Clip \(W_s\) smoothly at a large logarithmic power, with bounded derivative. The contrast is logarithmically bounded on the good event by the scaled Lipschitz bound, and the clip is the identity with derivative one there. The clipped function has sensitivity bounded in the sense of T42 (1) by a constant times \(\delta_0+|g(u)|du\) in the chart. Thus T42 (2) at scale s, with no exterior restriction and test \(F_s\) with the required five derivative bounds, replaces \(s^{-1}\int F_s\,d\mu\) in this expectation by
\[
                \frac{\rho}{4s}\int Y\Delta_S F_s\,dA
\]
at cost \(n^{o(1)}/s\). On the unit disk \(dA=s^2du/z_s\), and the matrix of the Laplace operator in divergence form including the area factor is
\((I-(s^2/n)uu^\top)/z_s\). Thus the last expression equals
\[
        \frac{\rho}{4}\int h_s\Delta\phi
                +\widetilde O\big((s^2/n)n^{1/3}/s\big)
\]
on the good geometry, by the \(C^2\) error of the test and \(C^1\) error of the matrix. Each error is \(O(s^2/n)\) before multiplication by the height bound.

Apply T44 (1) at scale s with \(\psi=-\chi\) and the same clipped contrast. The differentiated reading gives \(-\chi(0)+\int\chi g\) up to negligible error. Both the constant and contact terms cost \(\widetilde O((1+c)s^3/n)=\widetilde O(d^3)\) by boundedness of the clip and the spatial marginal in T44. Since \(a_0=3\rho/8,\ \chi(0)=-1/(2\pi),\ \int\chi g=-\pi\chi(0)^2\), we have for some \(\gamma_1>0\)
\[
 \frac{d}{d\log s}D_{n,c}(s)
        = 8\pi\frac{\rho}{4a_0}\left(-\chi(0)+\int\chi g\right)
                    +O(t^{-\gamma_1})=\frac43+O(t^{-\gamma_1}).          \tag{5}
\]
All clips in the ordinary expectations can be removed at negligible cost by the good geometry and polynomial moments. No unclipped contact estimate is required.
## 4. The common upper radius

Take \(s=dL\). For the kernel \(\mathscr G_{n,s}\) of \(G_s\) against \(dA\) write
\[
    \varphi_{n,d}(u)=L^2\mathscr G_{n,s}(o,\theta_L(u)),\qquad
    \varphi_d(u)=d^{-2}(2g-g*g)(u/d).
\]
The support is in \(D_{4d}\) with no kernel outside the chart, and
\[
   \|\nabla^j\varphi_{n,d}\|_\infty\le C d^{-2-j}\quad(0\le j\le5),
   \qquad
   \|\varphi_{n,d}-\varphi_d\|_{C^2}\le C d^{-4}s^2/n .
\]
These are D457R (6) with L in place of its critical radius. Its proof works here since in \(u=d b\), after removing \(d^{-2}\), the metric parameter for the two kernel steps is just \(s/\sqrt n\). In the second step following displacement w, the rotated argument of g is
\((I-(s^2/n)ww^\top/(1+z_s(w)))b-w z_s(b)\) up to choice of orthonormal horizontal frame. This differs from \(b-w\) by \(O(s^2/n)\) with five derivatives on the bounded support, and the dot product factor differs likewise from one.

By symmetry and rotation invariance, extending angular tests by zero as before, one gets
\[
 \begin{split}
 D_{n,c}(s)
   &=4\pi E\left[h_L(0)L^{-1}\int\varphi_{n,d}\,d\mu\right]\\
   &=\pi\rho E\left[h_L(0)\int h_L(u)\Delta\varphi_d(u)\,du\right]
              + O\big(t^{o(1)}(d^{-2}/L+d^{-4} L^2/n)\big).           \tag{6}
 \end{split}
\]
In the first line the centering uses \(\rho L^2du/z_L(u)\), including the spherical Jacobian. In the second line apply T42 at scale **s** to \(d^2\varphi_{n,d}\), whose angular derivatives of order j are \(O(s^{-j})\). The multiplier is a logarithmically clipped \(h_L(0)\), with sensitivity at most a constant times \(s/L\) in \(Y/s\) at o. This costs \(t^{o(1)}d^{-2}/L\) after restoring factors. The metric matrix in the L chart differs from identity by \(O(L^2/n)\) in \(C^1(D_1)\). The kernel estimates and the logarithmic height bound in this chart then give the remaining error as in §3.

Both \(h_L\) can be coupled to the same stationary field by T44 (2), and hence to each other on \(D_1\) with expected supremum error \(O(t^{-\gamma_0})\) for some \(\gamma_0>0\). Their fourth supremum moments there are logarithmically bounded by T5 and T16. Interpolating, the supremum distance has second norm \(O(t^{-\gamma_0/3+o(1)})\). In the second line of (6), the difference therefore costs \(O(d^{-4}t^{-\gamma_0/3+o(1)})\) by Cauchy–Schwarz. Taking \(\xi<\min(1/100,\gamma_0/40)\) makes every error a power saving.

By (5) integrated on the very same interval from \(s_0\) to \(dL\) for both experiments, the difference at \(s_0\) is power small as well. Using §2 and (3) gives \(C_0(t,a)=C_0(X,0)+O(t^{-\gamma_2})\) for some \(\gamma_2>0\). D457R (1) at X and (3) with the directional height comparison give (1).

Finally enlarge a fixed compact q interval slightly within the positive half-line. Every fixed partial a derivative of the error in (1) is subpower there by T33 (2). For any fixed \(j\ge1\) a jth difference quotient at step \(t^{-\gamma/(j+1)}\) costs \(O(t^{-\gamma/(j+1)})\) using (1) and differs from the derivative by \(O(t^{-\gamma/(j+1)+o(1)})\) using the next derivative. This proves the derivative assertion. Substitution of \(\partial_a C_0=4/(9q)+O(t^{-\eta})\) into T33 (1) proves (2).

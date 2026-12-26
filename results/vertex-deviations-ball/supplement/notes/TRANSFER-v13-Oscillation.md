# TRANSFER T13 · Joint Fourier bounds for the count and volume of a convex list

26 December 2026. Work in the solid unit ball in dimension three, with volume probability \(\mu\), \(v=4\pi/3,\ w=e/(v\,12\pi c_3)\) in the labelled convention. Take n a large integer. Use the grand law on successful lists Y, with site measure \(w n^2\,dy\) against ordinary volume, count factorials and charge \(\exp(-b(1-\mu(K)))\) on their hull K. Successful means that all sites are distinct vertices. Use the empty hull for zero sites. Fix \(A<\infty\), \(0\le b\le An\), and put
\[
  R=n^{1/3},\quad M=\#Y,\quad Z=n(1-\mu(K)),\qquad
           \varphi(\theta,t)=E\exp(i\theta M+i t Z).
\]
Distance on directions is scaled chord \(d(x,x')=\sqrt n\,|x-x'|\). A tilde allows fixed logarithmic powers. Negligible means smaller than every inverse polynomial in n, with constants allowed to depend on A and the requested power.

## 1. Statement

There are positive constants \(c,C\) such that, uniformly for \(-\pi\le\theta\le\pi\) and all real t,
\[
 \boxed{
 \begin{split}
 |\varphi(\theta,t)|&\le
   \exp\big(-c R\min(t^2,1)/(\log n)^C\big)+\mathrm{negl},\\
 |\varphi(\theta,t)|&\le \exp(-c n\theta^2)+\mathrm{negl}
                           \qquad (|\theta|\ge C |t|/n).
 \end{split}}                                                         \tag{1}
\]
The bounds concern the joint grand law. The first is useful at frequencies just above the inverse standard deviation scale of Z by logarithmic factors. Its negligible remainder can include atoms at very small counts. No integrability at infinity is asserted.

Use TRANSFER T2 §§3–4, T5 (1)–(2) with its count bounds in §2, T6 (1)–(2) and the charged flux argument in §2. Use the geometric arguments of CELL A119 §2, L192 (6),(10), W366 §§2–3 and P368 §2. We use only the successful sites, including in the exterior observations. A contact adds one site on the boundary of the shorter hull. It is important to allow a completely different count phase there.

## 2. A local variation of the volume

Fix a pole o. Take the inward field V of W366 (3) at radius R. In an orthonormal frame with last axis o and horizontal projection P put
\[
 x=\sqrt n\,P y,\quad d_0=n(1-o\cdot y),\quad p(x)=R\psi(x/R),
\]
\[
 (\dot x,\dot d_0)=\zeta(d_0/n)
 \left(-\nabla p,\ 2p-x\cdot\nabla p+C_0(R^3/n)\chi(x/R)\right).
\]
Take smooth cutoffs between zero and one with \(\psi=1\) on the radius two disk, supported in the radius three disk, \(\chi=1\) on the latter and supported in the radius four disk, \(\zeta=1\) through \(1/4\) and zero from \(1/2\) on. The physical vector V is zero in a neighborhood of the exterior of the directional disk of radius \(20R\). On the sphere in the support write \(h=o\cdot y\), so \(1-h\le16R^2/n\). The normal velocity is
\(-(\zeta/n)(2hp+(1-h)x\cdot\nabla p+h C_0 (R^3/n)\chi)\le0\)
for a sufficiently large fixed \(C_0\).

Write \(\dot Z\) for the derivative under simultaneous motion of all sites. For a face T with normal \(N_T\), use \({\cal I}_T V\) for the physical affine interpolation of the vertex velocities. On an event of negligible complement, uniformly at the given pole,
\[
 \begin{split}
  \dot Z&=v_\psi+\widetilde O(1/R),\qquad
             v_\psi=\frac{2}{v}\int_{\mathbb R^2}\psi(x)\,dx>0,\\
  \left|\sum_{y\in Y}\operatorname{div} V(y)\right|
    +w n^2\sum_T\int_T |N_T\cdot(V-{\cal I}_T V)|\,dS
                &\le\widetilde O(1).                                  \tag{2}
 \end{split}
\]
Here \(v_\psi\) denotes just this motion speed. All quantities on the left have polynomial moment bounds on arbitrary lists under our law. The surface sum is zero at fewer than four sites.

Indeed use T5 (2) and T6 (1)–(2). The active faces are on the top graph above \(|x|\le5R\), since every contact direction is within logarithmic scaled distance of the outward normal, and the radial deficit is at most \(\widetilde O(R/n)\). This graph covers the whole disk there, with \(\zeta=1\). On each face of slope \(\alpha\) of the \(d_0\)-graph we have \(|\alpha-x|\le\widetilde O(1)\). This follows by comparing \(\sqrt n\,P N_T/(o\cdot N_T)\) to the same ratio for the local ray and then to x, with errors \(\widetilde O(1)\) and \(O(R^3/n)+\widetilde O(R^2/n)\) respectively. The normal velocity times surface element is \(n^{-2}\) times
\[
        L(x)=-2p+(x-\alpha)\cdot\nabla p-C_0(R^3/n)\chi(x/R)
\]
times planar area, or its affine interpolation for the moving triangle. In the Hessian of L the terms in \(\nabla^2 p\) cancel, leaving \(\widetilde O(R^{-2})\). Its interpolation error is at most this times a logarithmic factor from the squared projected diameter. Integrating the absolute error over \(O(R^2)\) area proves the surface bound. The first variation of volume is the integral using interpolated normal motion, by T6 §2 or by differentiating signed tetrahedra. Thus
\(\dot Z=-(vn)^{-1}\int {\cal I} L\,dx\)
on this graph. The leading term integrates to \(2R^3\int\psi/(vn)\), while the others cost \(\widetilde O(R^2/n)\).

For the divergence only \(-\Delta p\) on the top graph contributes. Applying T6 (2) to this test in directions, with amplitude \(O(1/R)\) and scaled Lipschitz bound \(O(1/R^2)\), gives error \(\widetilde O(1)\). Replacing directions by sites in its argument costs \(\widetilde O(R^2/n)\) in the sum over \(O(R^2)\) sites. The mean integral is a bounded factor times \(\int \Delta p(x)(1-|x|^2/n)^{-1/2} dx=O(R^3/n)\) since the planar integral is zero. This proves (2). For arbitrary lists use the physical area bound \(4\pi\), the derivative and field bounds and the count moments. Almost sure differentiability of volume at fixed count follows from the face formula on full-dimensional generic lists and zero volume below four sites.

## 3. Excluding concentration of a joint phase

Take \(t>0\), \(H=\theta M+tZ\), and let \({\cal E}\) observe all sites outside the disk of radius \(20R\). For any event \(E_0\in{\cal E}\), \(0<d\le1\) and any nonnegative smooth periodic F of period \(2\pi\) bounded by \(2d\) with \(|F'|\le1\), we have
\[
        t E[{\bf1}_{E_0} F'(H)\dot Z]
                  \le d\big(B_n\Pr(E_0)+\mathrm{negl}\big),
                           \qquad B_n=(\log n)^{C_1}.                  \tag{3}
\]
To see this, integrate the product divergence on successful lists at each count, using the field multiplied by \(F(H)\), the charge and a smooth exterior test \(0\le e\le1\). Use tests generated by sums of smooth functions supported in the open exterior away from zero as in L192 (10). Their derivative along the field vanishes. The physical sphere contributes a nonpositive integral. Its intersection with an ordinary coplanarity surface gives zero surface area by transversality away from degeneracies, using an exclusive other site for the determinant differential. The A119 §2 argument removes multiple contacts and lower-dimensional coincidences. Counts at most four have no interior boundary term because success has full measure there and volume is Lipschitz. For larger counts, in addition to the terms from the derivative of F, the internal integrand is
\[
              e\,F(H)\left(\sum\operatorname{div} V-(b/n)\dot Z\right).
\]
Its absolute expectation is bounded by the right side of (3) with \(E e\) in place of \(\Pr(E_0)\), by (2). At regular contact on a face T of the shorter list Y the longer list contributes \(e(Y\cup\{y\}) F(H+\theta)\), where H is evaluated at Y. The volume and charge are unchanged. The factorial cancellation gives an upper bound on the absolute contact contribution of
\[
 2d w n^2 E\sum_T\int_T e(Y\cup\{y\})
                        |N_T\cdot(V-{\cal I}_T V)|\,dS(y).
\]
On the event of (2) with its geometry all nonzero terms have y inside the disk of radius \(20R\), so e equals \(e(Y)\). On the complement take \(e\le1\) and use the polynomial moment bounds. This proves the claimed bound for smooth tests. The integrals at fixed parameters are justified by the coordinate integration in A119, Lipschitz volume, the polynomial bounds and factorial convergence. After the contact bound, approximate exterior indicators by such tests in the finite measures of the original list weighted by \(1+|\dot Z|\), using the generating sums and the null boundary of the cone. This proves (3). The negligible bound in (3) is independent of \(t,\theta,d,F,E_0\).

For any shift u, set
\[
      F(h)=d\left(1+\sin\big(\sin(h-u)/d\big)\right).
\]
Then \(F'(h)\ge1-C(1-\cos(h-u))/d^2\), by \(1-\cos v\le v^2/2\) and \(\sin^2 v\le2(1-\cos v)\). The inequality (3) also holds when u is \({\cal E}\)-measurable with at most polynomially many values, by splitting the event and allowing a corresponding negligible error. Suppose \(t\ge n^{-1}\), choose \(d=c_0\min(t,1)/B_n\) with \(c_0>0\) small, and let \(E_0\) be the exterior event
\[
           |E[e^{iH}\mid{\cal E}]|>1-c_1 d^2 .
\]
Choose u on a grid of spacing \(n^{-4}\) nearest the argument of this conditional expectation on \(E_0\). Then \(E[{\bf1}_{E_0}(1-\cos(H-u))]\le(c_1 d^2+n^{-8})\Pr(E_0)\). For sufficiently small fixed \(c_1>0\), (2) and \(|F'|\le1\) imply that the left side in (3) divided by t is at least \(v_\psi\Pr(E_0)/2-\mathrm{negl}\). Its upper bound is at most \(c_0\Pr(E_0)+\mathrm{negl}\). Thus the probability of \(E_0\) is negligible. This estimate is uniform in the two frequencies, for each choice of them. It is not a supremum inside a probability.

## 4. Multiplication over disks

Use the support restriction of P368 §2 directly on Y. For sufficiently large \(L=(\log n)^{C_2}\), require at every unit direction x that the maximum of \(x\cdot y\) among sites of directional distance at most L from x is at least \(1/2\) and is attained within \(L/20\). Call this event G. Its complement is negligible by T5 (2). On G this maximum equals the global support h, with no possible tie from farther than L. In fact P368's near-maximizer comparison gives \(|h(x)-h(z)|\le Ld(x,z)/(8n)\) first for the local maxima. A farther site of norm at least \(1/2\) would lose at least \(d(x,\theta_y)^2/(4n)\) against its own direction, with \(\theta_y=y/|y|\). The same comparison confines the radial minimum \(h(z)/(x\cdot z)\), \(x\cdot z>0\), to \(d(x,z)\le L\). Hence the radial value at x uses just sites within \(2L\).

Moreover on G each site must win **strictly** for some normal within L of its direction to be a vertex, and this test against all sites within L of that normal suffices. Here distinctness holds almost surely. Thus each success test uses a disk of radius \(2L\) about the site. These tests are measurable by finite real quantifiers at fixed count. The law restricted to G has a density proportional to
\[
      {\bf1}_G{\bf1}_{\rm success}\exp(-(b/n)Z)
\]
against ordinary Poisson measure of intensity \(w n^2\,dy\). Choose \(J\asymp n/R^2=R\) deterministic disks of radius \(20R\) with centers separated by \(60R\), by maximal packing. Given the common exterior of all disks, their contents under the restricted law are independent. Indeed no support or success test uses two disks. For local radial recovery off the tests use an arbitrary bounded value on a failed local computation. On G the integral giving Z splits by assigning each direction to its unique possible disk of influence, or to the common exterior. The product reference, restrictions and weight therefore factor, and the phase \(e^{iH}\) factors into unit complex functions of these same data.

For each disk the modulus of the conditional phase expectation given its entire exterior thus equals the modulus of its single factor averaged over that disk given the common exterior. The conditional expectation under restriction differs from the original one in integrated absolute value by a negligible amount, since \(\Pr(G^c)\) is negligible. This follows by conditioning the decomposition into G and its complement. The exceptional probability in §3 therefore remains negligible under restriction with half the contraction \(c_1 d^2\), using \(d\gg n^{-2}\) for \(t\ge n^{-1}\). Union over the disks and multiply the conditional factors. Removing G costs negligibly, yielding the first line of (1). For smaller t the displayed upper bound alone need not follow from one. To cover \(0<t<n^{-1}\), for each requested error \(O_J(n^{-J})\) repeat §3 down to \(t=n^{-J-2}\) with grid spacing \(n^{-2J-8}\). All losses remain polynomial and \(B_n\) is unchanged. Below that cutoff \(1-\exp(-c R t^2/(\log n)^C)=O_J(n^{-J})\). At zero the bound is immediate and simultaneous sign reversal handles negative t.

Finally apply the active cores of T2 §§3–4. Except on negligible data there are at least \(c n\) independent core completions conditional on the revealed list. Both M and Z split into the revealed part and the independent changes. The single-core change in Z is bounded by \(C_3/n\) by the geometric estimate T2 (8) with auxiliary integrand n, regardless of the charge used in the law. Each count has masses at zero and one bounded below by a positive constant. When \(|\theta|\ge 2 C_3 |t|/n\), the phase difference between these two outcomes has magnitude between \(|\theta|/2\) and \(3|\theta|/2\), hence distance at least \(|\theta|/2\) from \(2\pi\mathbb Z\) for \(|\theta|\le\pi\). Expanding the squared modulus with independent copies gives contraction by \(c\theta^2\) per core. Multiplication proves the second line of (1).

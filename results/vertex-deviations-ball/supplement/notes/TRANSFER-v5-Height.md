# TRANSFER T5 · Height and triangle estimates for a constant volume weight

26 December 2026. Work in the solid unit three-ball \(\mathbb B\) with \(v=4\pi/3\), volume probability \(\mu\), \(D=12\pi c_3\) in the labelled convention and \(w=e/(vD)\). For real n large put \(z=wvn^2,\ d\Lambda=wn^2\,dy\) against ordinary volume, and let \(0\le b\le An\) for any fixed A. Take the grand law on lists in convex position with intensity \(\Lambda\), count factorials, weight \(\exp(-b(1-\mu(K)))\) on their hull K and log normalizer \(F=F(n,b)\) of T2. Denote the count by M. Define
\[
             \beta=b/z,\qquad c=w(1-\beta),\qquad R=n^{1/3}.
\]
Thus c stays bounded away from zero. The lift X adjoins independent Poisson points of intensity \({\bf1}_K\Lambda\) conditional on the original list. Its hull is still K.

Use length scaled by \(\sqrt n\) on the sphere of directions, area \(dA\) in that metric and area probability \(d\sigma=dA/(4\pi n)\). Let G be the hull gauge and set \(Y=n(G-1)\) on directions, with \(Y=0\) unless \(K\supset\mathbb B/2\). Put \(\mathcal D=\int|\nabla Y|^2d\sigma\) in the scaled metric. A tilde on a bound allows a fixed logarithmic power.

## 1. Statements

Uniformly in b,
\[
           F=2n+O_A(R),\qquad EM=n+O_A(n^{2/3}).                        \tag{1}
\]
For each fixed \(a>1\), except with probability at most \(\exp(-(\log n)^a)\),
\[
 \boxed{
 K\supset\mathbb B/2,\qquad
       0\le\sup Y\le\widetilde O(R),\qquad
       \sqrt n\sup_{x,\,P_x\in\partial G(x)}|P_x-x|\le\widetilde O(1).
 }                                                                      \tag{2}
\]
Here x ranges over all unit directions. In particular \(\|\mathcal D\|_{\lceil(\log n)^a\rceil}\le\widetilde O(1)\).

Use a rotation-invariant geometry event \(\mathcal E\) as in §2 below. On it let \(x_i\) be the directions of the incident triangle at almost every ray x, with \(v_i=\sqrt n\,\operatorname{proj}_{x^\perp}x_i\). Take the unique barycentric weights \(\lambda_i>0,\ \sum_i\lambda_i=1,\ \sum_i\lambda_i v_i=0\), and set
\[
                       T(x)=\tfrac12\sum_i\lambda_i v_i v_i^\top ,
\]
using zero on ambiguities or outside \(\mathcal E\). Then \(E T(x)=\tau I\) in tangent coordinates with \(c_1\le\tau\le\widetilde O(1)\). For any fixed \(C_*>0\) take \(1\le N\le n^{C_*}\) deterministic piecewise continuous symmetric tangent tests \(\Psi_i\) of norm at most one with null discontinuity sets, supported in specified scaled geodesic disks of radius \(1\le r\le\sqrt n\), with nonzero sets disjoint up to null sets. Put \(Z_i=r^{-2}\int\Psi_i:(T-\tau I)\,dA\). At the same probability precision,
\[
                         r^2\sum_i Z_i^2\le\widetilde O(N).             \tag{3}
\]
This holds per family. Polynomially many specified families can be treated together with a larger initial failure power. These are grand assertions.

Use TRANSFER T2 §2 and T3 (1)–(5) with their geometric consequences, CELL U382 (2), H196 (1)–(2),(8), P197 §2 for the event convention, R207 (1)–(2), S208 §4 including (12), T210 (1),(4)–(8) and the tensor mean argument in §4, W211 (1)–(18) with its differentiation argument, G212 (7), T238 §§2–4 and G239 §§2–6. We use the geometric, integration and entropy calculations in those proofs. We do not assume any of their unweighted distributional conclusions under a changed law. The proof below also explains why using the altered coefficient as the Poisson intensity would be incorrect.

## 2. Initial estimates and the lift

The upper bound on F follows from the unweighted U382 (2). For the lower bound retain the term at \(\lfloor n\rfloor\) using U382 (2), Stirling and Jensen with T2 (4). Since F is convex as a function of log activity at fixed b, compare at \(n\exp(\pm n^{-1/3})\). The derivative with respect to \(\log n\) is \(2EM\) by the factorial series. The errors in the difference quotients are \(O_A(n^{2/3})\), proving (1). Counts outside \([n/2,2n]\) have probability at most \(e^{-c_2 n}\) by T3 §4.

By splitting the factorials of vertices and hidden points, the lifted density against the Poisson reference \(\mathsf P_\Lambda\) is
\[
 \Phi(X)=\exp\{(1-\beta)\Lambda(\mathbb B\setminus K)-F\}
       =\exp\{c\textstyle\int f_{\rm miss}\,dA-F\},\qquad
 f_{\rm miss}(x)=n\int_0^1{\bf1}_{\{s x\notin K\}}s^2\,ds .           \tag{4}
\]
In fact the hidden Poisson normalizer is \(\exp(-\Lambda(K))\), while the original weight contributes \(-\beta\Lambda(\mathbb B\setminus K)\) to the log density. Insertion decreases \(\Phi\), so H196 (2) still holds with the original \(\Lambda\), by exactly the same deletion in the Poisson series. Thus the factorial moments of \(\#X\) are bounded by \(z^j\) at each order j.

In the proof fix \(p=\lceil(\log n)^{a+3}\rceil\). Arrange exception probabilities at most \(\exp(-(\log n)^{a+7})\) before the final moment and net estimates, increasing logarithmic powers as necessary. Any variable bounded in absolute value by \([C n^C(1+\#X)^C]^{C p}\) costs less than every inverse polynomial on such exceptions, by the factorial bounds and Cauchy–Schwarz. Indeed moments through order \(C'p\) are at most \(\exp(O(p\log n))\).

Use \(\mathcal E\) requiring \(M\in[n/2,2n]\), the shell \(K\supset(1-l)\mathbb B\), the angular and face estimates of T3 including the count bounds and (2) there, with \(l=(\log n)^m/\sqrt n\) the mesh, accuracy \((\log n)^{-4}\) and m sufficiently large for the preceding exception convention. The shell uses the scalar grand part. This gives the deterministic hypotheses in P197 §2 used by T210 and W211. In particular with \(H=\sqrt n(\log n)^d\), d sufficiently large after m, one has \(Y\le H/100\) and \(|\nabla Y|\le\sqrt H/100\) almost everywhere on \(\mathcal E\). The latter follows from \(|P_x|\le(1-l)^{-1}\), \(P_x\cdot x\ge1\). Triangles are nondegenerate almost surely, and the generalized angular gap bounds hold for all supports. The mean tensor bounds follow as in T210 §4. Invariance makes the mean scalar. The diameter bound gives the upper bound. Outside scaled disks of small constant radius about the at most \(2n\) vertex directions, an area fraction at least \(1/2\), all three offsets are bounded below in length by a positive constant using also the diameter bound. This proves the lower bound by integrating the trace.

## 3. The tensor estimate before bounding energy

First we prove (3) with the right side enlarged to
\[
                 \widetilde O(N+\mathcal D+E\mathcal D).               \tag{5}
\]
We give the changes to T238 in detail. Use the same radial clock \(W(h)=n(1-(1+h/n)^{-3})/3\), \(h=n(1/|y|-1)\), ceiling \(W(\infty)=n/3\). Thus \(\Lambda=w\,dA\,dW\). For each deterministic piecewise continuous tangent form J as in T210 (4), \(\sup|J|\le1/2\), use \(V_J(x)\) the maximum \(V\in[0,H]\) feasible with some tangent slope q of norm at most \(2\sqrt H\) for
\[
       W(h')+Q+\tfrac12 J(x)[v',v']\ge(1+3 Q/n)V+q\cdot v',
       \quad Q=n(1-x\cdot x'),\quad v'=\sqrt n\operatorname{proj}_{x^\perp}x',
\]
on all lifted sites and all ceiling data. For an event A' of positive lifted probability u, the comparison is
\[
 c\int E[V_J-f_{\rm miss}\mid A']\,dA
             +c\int E[V_{-J}-f_{\rm miss}]\,dA\le\log(1/u).           \tag{6}
\]
Indeed use the two equal-weight inputs of T238 §2, the conditional and unconditional laws, with opposite tests. Their divergences against the reference are \(c E[\int f_{\rm miss}\,dA\mid A']-F+\log(1/u)\) and \(c E\int f_{\rm miss}\,dA-F\) by (4). Mix a positive fraction of the unconditional law into the first to give two-sided density bounds at fixed n. The coupling H196 (8) averages first clocks in identical equal-area columns, using the reference extension past the ceiling and completing the output conditionally under the reference. Its divergence is at most the half sum of input divergences, by convexity and the chain rule. As in T210 §2, adding the two inequalities at identical representative directions cancels J and the first clocks are averaged in the same \(wW\) coordinates. Replacing sites by column representatives changes the constraints by \(o(1)\) at fixed n as the mesh tends to zero, using ceiling data for later clocks. R207 (2) bounds the output missing clock below by the average intercept up to this error. The Riemann sums are valid for bounded piecewise continuous tests with null discontinuities. The variational inequality from (4) and removal of the mixture give (6). In particular only the **outer** factor c changes, while the column clock and geometric test are the same.

For the exceptional anchors in T238 (3), take \(P_*\) a sufficiently large logarithmic power dominating \(\sqrt n l\). On the good event the geometric lower bound T210 (7) for \(V_J\) holds verbatim, since it is a deterministic statement using the same clock, heights and angular gaps. The altitude integral bound S208 (12) applies to each contact triangle, with the truncated minimum altitude of the tangent triangle. There are at most logarithmically many triples over any piece of scaled diameter one by the angular counts. As in T238 (4)–(6), the area of anchors in a disk of radius r giving a fourth point or small altitude at threshold h is therefore at most
\(\widetilde O(1+r^2 h)\)
off the agreed exceptions, simultaneously for \(n^{-1}\le h\le1\) and polynomially many disks. Here are the probability details affected by the new weight.

Color the diameter-one pieces with a logarithmic number of colors so pieces of one color are separated by \(100P_*\). With k prescribed pieces of one color, dominate the product of the k normalized fourth-point areas by marking one witness per anchor as in T238 (6). Hidden witnesses still have conditional intensity \({\bf1}_K\Lambda\) and disjoint windows, giving the same estimate. For true vertices the k witnesses are distinct, separated by at least \(20\sqrt n l\) in scaled distance, and outside all retained triples. Deleting them preserves the tested triangles at their anchors and the upper count bound on the shorter list. The original weight is at most
\[
               \exp(C_A n k l^4)\,W_b(K_{\rm shorter})
\]
by T3 (2). Thus the factorial cancellation in T238 (6) costs at most an extra \(2^k\). The remaining integrations use the anchor tests of S208 §4 on the shorter list. Each witness costs at most \(C P_*^3 h\) times the inverse truncated altitude, since \(W'\le1\) on nonnegative h and the base disk has area \(O(P_*^2)\). The altitude integral bound gives a total of at most \(((\log n)^{C_3}h)^k\) for the normalized product. It requires no law of the reduced list conditioned on the original geometry. Expanding the exponential moment over subsets of each color as in T238 and adding threshold \((\log n)^{a+10}\) gives the claimed area bound after dyadic rounding h. The small-altitude part follows directly by integrating inverse altitude.

Consequently T238 (7) holds on this good set for \(J=\sum m_i\Psi_i\) with \(|m_i|\) bounded by a sufficiently small fixed inverse logarithmic power. Namely,
\[
 \int (V_J-f_{\rm miss})\,dA\ \ge\ \int J:T\,dA
        -(\log n)^{C_4}(N+\mathcal D+r^2\sum m_i^2).
\]
Here T210 (6) cancels the undifferentiated height term, leaving initial loss \(O(P_*^4(1+|\nabla Y|^2)/n)\), and on each support the extra exceptional loss uses threshold a logarithmic power times \(n^{-1/2}+|m_i|\), exactly as in T238 §4. Take unconditional expectation also at \(-J\), retaining \(E\mathcal D\) in the error. All clocks are polynomially bounded. Apply (6) with the event on which the excess of \(r^2\sum m_i Z_i\) over
\((\log n)^{C_5}(N+\mathcal D+E\mathcal D+r^2\sum m_i^2)\)
on the good set is greater than B'. Its probability is at most \(\exp(-c B')\) for \(C_5\) sufficiently large. Use \(B'=N(\log n)^{a+10}\) on the grid of step \(n^{-4}\) of coefficient vectors, cardinality \(\exp(O(N\log n))\). Rounding a sufficiently small inverse logarithmic multiple of the \(Z_i\) to this grid and absorbing the quadratic term as in T238 proves (5).
## 4. Local motions

We record how the energy term closes, since a prior energy bound under the changed law would be circular. Work at
\((\log n)^{B_*}\le t\le 2R\)
with \(B_*\) sufficiently large for W211. Take N disjoint disks of sufficiently large constant times t in scaled geodesic radius and a fixed smooth compactly supported planar vector field \(\varphi\). Use one orthographic chart per disk sending y to \(x(y)=(y/\sqrt n,\sqrt{1-|y|^2/n})\) in its frame. As in W211 (2) put \(g_j=Y\circ x_j,\ f=t\varphi(\cdot/t),\ u=\operatorname{div}f\),
\[
 A_j=t^{-2}\int g_j\Delta u\,dy,\qquad
 B_j=t^{-2}\int T_{\parallel,j}:J_j\,dy ,
\]
where \(T_\parallel\) is horizontal projection and \(J_j\) is the centered kernel of W211 (2),(5). In these formulas take zero off \(\mathcal E\). The deterministic trace identity is \(t^{-2}\int I:J_j=2A_j\), and \(J_j\) is bounded with increments \(\widetilde O((1+|y-y'|)/t)\) on the good event. The hypotheses for these statements in W211 §§1–2 hold by the choice of \(\mathcal E\) and its support bounds.

For these patches G239 §3 gives with (5)
\[
 \frac{t^2}{N}\sum_j|B_j-2\tau A_j|^2
       \le\widetilde O(1+(\mathcal D+E\mathcal D)/N).                  \tag{7}
\]
To see the dependence on N explicitly, at each dyadic side \(1\lesssim d\lesssim t\) use the deterministic chart squares, testing the horizontal tensor entries with area correction. The sum of squared integrals of \(T_\parallel-\tau(I-yy^\top/n)\) on those squares is at most \(\widetilde O(d^2(Nt^2/d^2+\mathcal D+E\mathcal D))\) by (5), using containing disks of radius \(O(d)\). There are \(O(t^2/d^2)\) squares per chart. Each coefficient of the telescoping averages of \(J_j\) is \(\widetilde O(d/t)\) at that side, canceling the count loss in Cauchy–Schwarz. The finest remainder is \(\widetilde O(1/t)\), and \(t^2/n=O(1/t)\) bounds the projected mean correction. This proves (7) by the trace identity. Only deterministic tests enter (5).

For differentiation let \(A_j^\circ\) use the enlarged gauge obtained by adjoining the centered ball of radius \((1+H/n)^{-1}\), as in W211 §3. Set
\[
                           U=\frac{t^2}{N}\sum_j (A_j^\circ)^2 .
\]
Use the variable-parameter field of W211 (5)–(6) in chart j, with the three centering parameters computed from the enlarged gauge. Write \(S_j\) for the derivative of \(\log\Phi\) along this field and \(\mathcal T_j\) for its full divergence on lists. On \(\mathcal E\), almost surely,
\[
  |\mathcal T_j|+|\dot A_j^\circ|\le C,\qquad
             S_j=c\,t^2 B_j+\widetilde O(t),\qquad
             D A_i^\circ[V_j]=0\quad(i\ne j).                         \tag{8}
\]
Indeed the reference divergence for fixed parameters is zero by W211 (6). The variable-parameter trace and derivative bounds are the deterministic (12)–(13) there. The score is exactly \(1-\beta\) times the geometric derivative in W211 (9) at the same configuration, since the density is (4), proving the middle statement by W211 (14)–(18). The last assertion uses W211 (8) and the face diameter with a margin between the supports of the kernels and the other fields. All differential calculations concern actual lists, regardless of the changed sampling law.

Integrate the field multiplied by \(A_j^\circ U^{p-1}\), and average over j. This is the ordinary integration by parts of W211 §3 with the reference unchanged. For clarity both gauge and volume have polynomial Lipschitz bounds at fixed n on each finite list, the former by adjoining the centered ball, the latter by the volume change on adding a small Euclidean ball to a convex subset of \(\mathbb B\). The latter bound also follows by adding three coordinate segments successively and integrating chord lengths over bounded projections. Hence (4) has bounded logarithmic derivatives almost everywhere at fixed n. The velocity is tangent at the physical boundary and polynomially bounded with its needed derivatives. All growth through order p is allowed by §2. As in G239 §4 no event indicator is differentiated. Exceptional contributions are negligible after taking the derivatives and discarding exceptions.

On the good event the product derivative terms average to at most \(C(1+p/N) U^{p-1}\) in absolute value, using (8) and the definition of U. The score and divergence errors have bound \(\widetilde O(U^{p-1}\sqrt U)\). By (7) and Cauchy–Schwarz, replacing \(B_j\) by \(2\tau A_j\) in the averaged main term costs at most
\[
      \widetilde O\!\left(E\,U^{p-1/2}
                      (1+(\mathcal D+E\mathcal D)/N)^{1/2}\right)
\]
plus a negligible error. Its main part is \(2c\tau E U^p\). Since \(c\tau\) is bounded below, Hölder gives
\[
                         \|U\|_p\le\widetilde O(1+\|\mathcal D\|_p/N). \tag{9}
\]
Indeed \(E\mathcal D\le\|\mathcal D\|_p\). For \(\|U\|_p\ge1\) divide by \(\|U\|_p^{p-1}\) to bound \(\|U\|_p\) by a logarithmic multiple of \(1+\sqrt{\|U\|_p(1+\|\mathcal D\|_p/N)}\) and absorb. The smaller case is immediate.

## 5. From averages to all directions

Here we give the last steps of G239 §§5–6 with the weighted minimum estimate. Let \(\psi\) be a smooth radial probability kernel supported in the unit disk, \(\psi_t=t^{-2}\psi(\cdot/t)\). For coordinate i take \(\varphi=e_i V\) with \(\Delta V=\psi-\psi_2\). The radial primitive is smooth and compactly supported since the right side is radial with zero integral. Then \(tA_j=-\partial_i[g_j*(\psi_t-\psi_{2t})](0)\) by scaling. Rotate a maximal packing of \(N\asymp n/t^2\) of the disjoint disks uniformly together. For each fixed sample the rotation average of the mean of the sums of both squared differences is the spherical average. By (9), the integral triangle inequality and negligible geometry exceptions,
\[
 \left\|\int|\nabla[g_o*(\psi_t-\psi_{2t})](0)|^2\,d\sigma(o)\right\|_p
          \le\widetilde O(1+(t^2/n)\|\mathcal D\|_p).
\]
Here \(g_o=Y\circ x_o\) centered at o. This argument uses (9) separately at each rotation.

Double \(t_0=(\log n)^{B_*}\) to a first scale \(t_*\ge R\). The gradient of \(g_o\) at zero, where defined, differs from its first smoothing by \(\widetilde O(1)\) on \(\mathcal E\) by W211 (4). The final smoothing is bounded in squared norm by \(C t_*^{-4}\int_{D(o,2t_*)}Y^2\,dA\) by Cauchy–Schwarz. Put \(\mathcal U=\int Y^2d\sigma\). Separate the last term by \((a+b)^2\le2a^2+2b^2\) before summing the logarithmically many intermediate differences. Then
\[
  \|\mathcal D\|_p\le\widetilde O(1+n^{-1/3}\|\mathcal D\|_p)
                                 +C R^{-2}\|\mathcal U\|_p,             \tag{10}
\]
with a constant independent of n on the last term.

Take \(d=R(\log n)^{-2},\ h(o)=\min_{D(o,d)}Y\) on the closed scaled geodesic disk. By T3 (5) with unit angular radius \(d/\sqrt n\),
\[
                      \|h(o)^2\|_p\le C(p n/d^2)^2.
\]
Integrate the exponential tail up to \(c_0 d^2\), then use \(h(o)\le n\) and \(d^4/n\) larger than every fixed logarithmic power. G212 (7) and the chart metric comparison give deterministically
\[
 Y(o)^2\le C\left(1+h(o)^2+(\log n)^2
                              \int_{D(o,6d)}|\nabla Y|^2\,dA\right).
\]
The gauge cutoff gives the required Lipschitz bound \(O(\sqrt n)\), even on exceptions. Average over o and take the p-norm. This gives
\(R^{-2}\|\mathcal U\|_p\le\widetilde O(1)+C(\log n)^{-2}\|\mathcal D\|_p\).
Insert into (10) and absorb to get \(\|\mathcal D\|_p\le\widetilde O(1)\). Markov's inequality at an enlarged logarithmic threshold proves (3) by (5).

At a deterministic \(n^{-1}\)-net in unit chord, use (9) with \(N=1\) and the last bound. Each intermediate gradient difference has \(2p\)-norm at most logarithmic, hence simultaneously all are logarithmic except on an event of probability \(O(e^{-2p})\), increasing thresholds. Differentiability at those deterministic directions holds almost surely on \(\mathcal E\) by rotation invariance. The last smoothing is bounded by \(C R^{-1}\sup Y\). The shell already bounds \(\sqrt n\sup(G-1)\) by a logarithmic power. By T3 (1) at nearest net points we obtain for all supports
\[
                 \sqrt n\sup|P_x-x|\le\widetilde O(1)+C R^{-1}\sup Y .
\]
This controls the scaled Lipschitz constant of Y. At all net centers \(h(o)\le\widetilde O(R)\) by T3 (5) with the same exception budget. Every direction lies within scaled distance \(d+1\) of such a minimum. Thus
\(\sup Y\le\widetilde O(R)+C(d+1)R^{-1}\sup Y\).
Absorption proves (2). The argument uses neither prescribed-count conditioning after tilting nor any assumed limit for the weighted mean height.

# TRANSFER T38 · Angular face tests for volume-biased hulls

26 December 2026. A measurable test can use the three directions of the vertices of the facet hit by a ray. Its angular average concentrates, also after centering the test at each ray and multiplying by one component of the surface gradient. A consequence is the triangle replacement used in the height projection. We retain logarithmic losses on disks down to unit radius and up to the whole sphere.

## 1. Statements

Use the solid unit ball, \(v=4\pi/3,\ \rho=1/(4\pi),\ w=e/(v\,12\pi c_3)\) in the labelled convention. Use the successful grand law on vertex lists with count factorials at intensity \(w t^2\,dy\) against ordinary volume, t real, weighted by \(\exp(-at(1-|K|/v))\) for the hull K. Fix finite positive A and B and take
\[
                 -1+(\log t)^{-B}\le a\le A .
\]
Unless marked otherwise, all expectations and centerings refer to this law. Use the sphere of directions at radius \(\sqrt t\), scaled chord \(d(x,y)=\sqrt t\,|x-y|\) on unit vectors, area \(dA\), gradient \(\nabla\) for this metric and the Euclidean representation of tangent vectors. Put \(Y=t(G_K-1)\) with \(G_K\) the hull gauge and \(D=\nabla Y\) almost everywhere, using zero defaults when \(K\not\supset\mathbb B/2\) or the derivative is missing.

At direction x use the three unit directions \(\theta_1,\theta_2,\theta_3\) of the vertices of the radial face struck by that ray. Let
\[
     Z(x)=b(x,\theta_1,\theta_2,\theta_3),\qquad U(x)=Z(x)-E Z(x).
\]
Here b is any deterministic real Borel function symmetric in the last three arguments, allowed to depend on t and a, satisfying
\[
             |b(x,\theta_1,\theta_2,\theta_3)|
                \le (1+\max_i d(x,\theta_i))^m
\]
for a fixed nonnegative integer m. Use \(Z=0\) off half-ball inclusion, on a nontriangular or ambiguous face or at a zero site. For a scaled chord disk of radius \(1\le L\le 2\sqrt t\), take measurable deterministic scalar f and tangent vector field F supported on this disk and bounded by one. Then for each fixed \(J>0\), for some fixed \(C_J\), uniformly at all these data,
\[
 \boxed{
 \Pr\left\{
   \left|\int f U\,dA\right|+
   \left|\int F\cdot(UD-E[UD])\,dA\right|
                 >L(\log t)^{C_J}\right\}\le t^{-J}.
 }                                                                       \tag{1}
\]
The bound is per test and permits a union over polynomially many deterministic tests after increasing J. Any fixed finite list of components can be used. Thus (1) gives the first norm estimate in CELL R565 (1) for the angular moments and centered products there, with logarithmic losses. Indeed for any fixed \(k\ge2\) use the entries of
\[
          M_k=\sum_i\lambda_i v_i^{\otimes k},\quad
      v_i=\sqrt t\,\operatorname{proj}_{x^\perp}\theta_i,\quad
      \sum_i\lambda_i v_i=0,\qquad
                   \sum_i\lambda_i=1,\quad\lambda_i>0 ,
\]
using zero in the absence of a unique such triangle and weights. These are functions of the three directions alone. Negligible cutoff changes with polynomial bounds have no effect on the assertion after increasing the logarithmic power. We give no assertion here about a product against two projected counts.

In a fixed frame with pole e and orthonormal horizontal projection P, take \(t^\alpha\le L\le C t^{1/3}\), \(0<\alpha<1/3,\ C\ge1\) fixed. Write \(p(x)=L\psi(x/L)\), \(g=\Delta p\), where \(\psi\) is real smooth supported in the open unit disk with derivatives through five including zero bounded by fixed constants. Use physical coordinates \(x=\sqrt t P y,\ d_y=t(1-e\cdot y)\). On upper triangles \(d_y=b_F\cdot x+c_F\), use projected nodes \(x_i\), barycentric weights \(\beta_i\), \(u=b_F-x,\ h_i=x_i-x\), and set
\[
 \Lambda=w\int\sum_i\beta_i
       \left(-\tfrac12 D^3p(x)[u,h_i,h_i]
                       +\tfrac16 D^3p(x)[h_i,h_i,h_i]\right) dx .
\]
Here upper means smallest \(d_y\), with cutoffs of CELL S311 (1), all three \(d_{y_i}<t/4,\ |b_F|\le t\), and zero for nonsimplicial or lower dimensional hulls. Write \(Y(\xi)\) by composition in the northern chart \(\theta=(\xi/\sqrt t,\sqrt{1-|\xi|^2/t})\). Then
\[
 \boxed{\quad
   \Pr\left\{\left|\Lambda-\frac{\rho}{2}\int Y(\xi)\Delta g(\xi)\,d\xi
                       -\frac{4\rho}{t}\int p(\xi)\,d\xi\right|
                    >(\log t)^{C_J}/L\right\}\le t^{-J}.
 \quad}                                                                  \tag{2}
\]
This is the extension of CELL T442 (1) used for the volume charge.

Both statements persist under any probability with density on vertex lists bounded by a fixed power of t if the same original centerings are used. This follows by increasing J. All polynomial exceptional costs in the proof refer to deterministic polynomial bounds or fixed moment bounds. A tilde permits fixed logarithmic powers. Negligible means smaller than any inverse power, taking first the mesh limit superior at fixed t for mesh estimates.

Use T5 (1)–(4) with §2, T6 (1)–(3), T8 (3) and §3, T16 (2)–(4), T17 (1) and §2 for the signed extensions, CELL H196 §3, C294 (1)–(4),(6)–(10) with §§2–5, G295 §§2–4 including (2),(7), C297 §§2,4 including (6),(9)–(11), S311 (1) and the geometry of §§2–4, H314 §§2–3 through (6), E340 (1)–(2), L353 §§2–4 including (3)–(8), H407 §§2–4 including (3)–(7), T442 §§2–4 including (2)–(9), R565 §§2–3. We check the one-column laws and crossing costs under the charge. The unweighted small-height estimate C294 (5) is not assumed.
## 2. Coupled angular data

Set \(c=w(1-at/(w v t^2))\), so \(w/2\le c\le2w\) for large t. By T5, T8, T16 and T17 §2 use the equal-area mesh of C294 at common physical clock coefficient w. In detail the mesh has n columns of area \(\Delta=4\pi t/n\) with generic representatives and vanishing maximal diameter. A clock U has exponential reference law of rate \(\Delta\) and represents radius \((1-3U/(wt))_+^{1/3}\). Adjoin the half ball, denote the gauge excess at scale t by G here and put
\[
           H=W(G),\qquad W(z)=t(1-(1+z/t)^{-3})/3.
\]
Use the normalized tilt \(\nu\) proportional to \(\exp(c\int H\,dA)\) against the independent reference clocks. All estimates up to and including (6) below concern a coupling of \(l\nu,\nu\) with \(t^{-B_1}\le l\le t^{B_1}\) of mean one for any fixed \(B_1>0\). Use uniform order independent of the clocks in each marginal, and common fresh seeds for conditional quantiles at every position. The density l depends only on the clocks.

We verify the inputs to T442 §§2–3. T5 §2 and T17 §2 give the same conditional filling inside K by a Poisson process of intensity \(wt^2\) and show that the half-ball change costs negligible variation since the lift density decreases under enlargement. Thus the fixed-size rounding in C294 §2 applies. Its late-prefix geometry (4) follows from T5 (2), T6 (1)–(2) and T16. In particular use retained hidden points within \((\log t)^4\) in physical clock of the boundary on a fine fixed scaled net as there. Four surrounding points suffice for each intermediate height, and unit-distance tests of the support plane bound its tangent part. These bounds hold simultaneously for all prefixes past half. The transfer to the biased input costs a polynomial only.

For the conditional kernel of the unbiased input at any history the factor in C294 (6) is the conditional mean of
\[
                \exp(-c t^2(|\operatorname{conv}(K',y)|-|K'|))
\]
for the reduced completion \(K'\) and proposed site y. The upper cutoff \(wt/3\), lower bound \(e^{-\Delta wt/3}\) for the conditional normalizer and upper density \(2\Delta\) use the original w. As in T8 §3, the near-boundary lower density in C294 (7) holds with a sufficiently small inverse-logarithmic width. Indeed on reduced-completion geometry the added pyramid cost in this exponent is at most that width times a fixed logarithmic power. The geometry failure is negligible per chosen late rank in the ordinary law by conditioning on the indicated column being absent, an event of conditional probability at least \(e^{-\Delta wt/3}\). Exceptional histories for these **ordinary** kernels transfer under the polynomial bias. We need no uniform density ratio for the biased kernels at individual histories.

Consequently the local counts and reciprocal edge-distance integrals of C297 §2 and simultaneous near-tie area bound E340 (2) apply to the ordinary marginal and then by density to the other. Indeed E340 uses the half-prefix height comparison and the conditional density upper bound for the ordinary law. The local counts also follow by successive conditional density bounds on a unit net and deterministic clock bands with integer endpoints, taking factorial moments of logarithmic order. Fixed count moments are polynomial.

Write \(G_i,H_i\) for the levels in copies i and use 0 for their midpoint **clocks**. Let \(I_j\) be the quantile derivative deficit of C294 (2), \(K_j\) the conditional divergence in copy one from its ordinary kernel at the same history divided by \(\Delta\), and \(\mathcal D=w(H_0-(H_1+H_2)/2)\). Here the chosen column is specified and its seed still fresh. Then
\[
 \begin{split}
 \Delta\sum_j E K_j&=E_\nu l\log l,\\
 \Delta\sum_j E I_j+(c/w)E\int\mathcal D_+\,dA
       &\le \tfrac12 E_\nu l\log l+(c/w)E\int\mathcal D_-\,dA
          \le\widetilde O(1).
 \end{split}                                                            \tag{3}
\]
The first line is the chain rule. In the midpoint entropy inequality H196 §3 and L353 (3), the derivative deficit is unchanged because the same exponential reference is used. Only the envelope energy gets \(c/w\). The deterministic supporting-plane estimate C294 (10) is in units of w and its full-input error integrates to a logarithmic power by the simultaneous slope bound. Thus (3) follows.

For any deterministic disk of radius L as in (1), the expected area of disagreement of the actual three column indices on the full radial faces, counting ambiguity as disagreement, is
\[
                                     \widetilde O(L).                  \tag{4}
\]
Here are details. In either list use the edge distance \(a_i\) and fourth-column slack \(\delta_i\) of C297 §4, both cut at one. With \(h=1/L\) the area where one \(a_i\delta_i<h\) is \(\widetilde O(L)\) off negligible exceptions. On unit disks with bounded overlap, \(\delta_i\le 2s<1\) requires a quadruple with determinant of size at most s times a fixed logarithmic power by C297 (9), with the enlarged allowances valid throughout that unit disk. Hence only \(\widetilde O(1+L^2 s)\) such disks by E340. For larger thresholds the trivial disk count suffices. For \(\delta_i\le h\) use the whole such area. For \(s<\delta_i\le2s,\ s\ge h\) dyadic, each disk costs \(\widetilde O(h/s)\) by the edge tubes of C297 §2. The case \(\delta_i=1\) costs \(\widetilde O(h L^2)\). Bounded L is immediate. On remaining mismatches, C297 (10) gives \(h\le\widetilde O(1)(\mathcal D_++t^{-1})\) pointwise, using the contact mass of the mean clocks. Now (3) and \(L^2/t\le4\) prove (4). This extends T442 (3) through the stated larger range.
## 3. Slope comparison

For each disk as in (4) there is a smooth random function \(\Psi\) on an extension satisfying
\[
 E\int_{\rm disk}\left(
   |\nabla(G_1-G_2)-\nabla\Psi|+|\nabla^2\Psi|\right)dA
                                    \le\widetilde O(L).                 \tag{5}
\]
The two derivatives are bounded by logarithmic powers off negligible failures, polynomially otherwise. In this part the shallow-height estimate must accommodate the tilted input and the charge.

Use the remaining-fraction windows of H407 and T442. Start at \(\epsilon_0=(\log t)^{-C_0}\) with \(C_0\) sufficiently large after the geometric logarithmic powers, then halve down to the first \(\epsilon_i\le t^{-3}\). Choose a rank independently and uniformly in each window of remaining fractions in \([\epsilon_i,2\epsilon_i]\), including the current position. Use \(p\) now for its past. Write \(a_*\) for the lesser of one and the two scaled distances to prefix triangle edges, raised to at least \(t^{-10}\), and use one on bad geometry.

At a chosen position j use precisely L353 §§3–4 with the second anchor \(G_2^p(x)\ge1\) only. Let e be the discrepancy of the two inverse clock quantiles at their respective support planes for the next direction y, truncated at the inverse logarithmic allowance of L353 and set to zero on ineligible pairs. The first plane threshold can be negative and is clamped at zero before the inverse. The assertions used from T442 (5)–(7) are
\[
 \begin{split}
 E(I_j+K_j+\textstyle\int a_* e^2\,dA)&\le
                      \widetilde O((\epsilon_i t)^{-1}),\\
 E\int_{\{G_2^p\ge1\}} a_*(x)\int_{d(x,z)\le r/2}
     |b_p(x)+\nabla b_p(x)\cdot v_{xz}-\kappa_i(z)|^2\,dA_z\,dA_x
                             &\le\widetilde O(1/\epsilon_i).
 \end{split}                                                            \tag{6}
\]
Here \(r\) is the inverse logarithmic trial radius, \(v_{xz}=\sqrt t\,\operatorname{proj}_{x^\perp}z\), \(b_p=H_1^p-H_2^p\), and \(\kappa_i\) is the conditional table clipped within a fixed constant of \(b_p\).

We verify the charges in these two estimates. The Hellinger bounds L353 (4)–(5) apply at the first history with its ordinary kernel, whose density bounds were proved in §2. For \(e>C_*K_j\), the interval of seeds of probability \(c_*\Delta e\) just below the larger inverse threshold in L353 §3 lowers one level while preserving the plane inequality in sum. Here \(c_*\) is small and then \(C_*\) large. Only the ordinary second anchor is needed to ensure a positive seed margin. The gnomonic segment of G295 §3 gives a lowering at x at least a constant times e times the edge distance truncated at one. Thus on retaining the trial the same defect lower bound L353 (6) holds in units of w by C294 (10). At most one trial is retained per x. Truncate earlier trials at each x to a sufficiently large logarithmic number, without effect on simultaneous geometry by the band counts in §2. In the exclusions, later hits cost \(\widetilde O(\epsilon_i)\) times the expected integrated trial weight from the ordinary densities, absorbed by choice of \(C_0\), plus at most a logarithmic power times \(\Delta\sum_k E K_k\) by L353 (4) and the truncation. Here use the remaining-area test on a net at fixed t, valid for each window in the mesh limit. The simultaneous geometry failure costs negligibly by polynomial count moments. Thus the integrated trial weight is bounded by a logarithmic power by (3). For \(e\le C_*K_j\) use \(e^2\le C_*K_j\) on bounded area. Raising the edge distance costs \(O(t^{-10})\) per step after averaging. Division by \(\Delta\) times the number of window positions, comparable to \(\epsilon_i t\), proves the first line.

For the second line, use the clipped table of L353 (8) divided by w. By that estimate and G295 (7), the squared discrepancy from the affine expression in (6) with z replaced by y is bounded on eligible pairs by
\(\widetilde O(e^2+I_j+K_j+t^{-4/3})\). Indeed the common quadratic terms differ by \(\widetilde O(t^{-2/3})\) at the same clock coefficient w. Clipping permits the first power of \(K_j\) even if large. Match the uniformly chosen remaining direction to area measure conditionally on the past, take the conditional mean of the table at the matched point and clip again as in H407 §2. The mean matching distance vanishes under refinement at fixed t by uniform sampling without replacement. Jensen on the reduced radius and multiplication by \(4\pi t\) give the second line of (6), since the good-history and good-choice failures cost negligibly. This uses no estimate for the discarded anchors.

Cover the disk by bounded-overlap disks of sufficiently large fixed logarithmic radius as in H407 §3. Mark those whose fixed enlargement meets the logarithmic neighborhood of a **full** shallow vertex in the second input with scaled reciprocal height at most two. The enlargement and neighborhood are chosen large enough to include all disks where \(G_2^p<1\) somewhere on the disk or on its trial neighborhoods on good geometry. Indeed the full gauge is smaller and a point on a full triangle at this height implies a vertex of at least its radius. Its direction is within the logarithmic face diameter. For every fixed \(0<\eta<1/2\), the expected total area of marked disks is at most
\[
                      \widetilde O(t^{\eta-1} L^2)=O(L).               \tag{7}
\]
For the true reference, T8 (3) and T17 §2 bound the global expected number of shallow vertices by \(O(t^\eta)\) at any enlarged fixed height allowance, using polynomial moments on failures. Rotation invariance charges only those in the deterministic disk enlarged by logarithmic radii, of area \(\widetilde O(L^2)\). Each vertex marks at most logarithmic area by the chosen net. For the mesh, fixed-size rounding and half-ball comparison give the same estimate, enlarging the allowance and disk before transfer. Counts on the exceptional half-ball event have polynomial moments. This argument uses the unmodified charged input alone. The bound also holds when L is logarithmic or smaller.

Smooth \(\kappa_i\) at radius \(r/8\) as in H407 §2, obtaining \(A_i\). Take zero on failed prefix geometry. The derivative bounds off failures follow by subtracting a local constant and using the clipping and Lipschitz bounds. On the unmarked disks, (6) gives
\[
 E\int_{\rm unmarked}
       (a_*|\nabla b_p-\nabla A_i|^2+|\nabla^2 A_i|^2)\,dA
                                      \le\widetilde O(1/\epsilon_i).
\]
In fact the first derivative of the smoothed affine test at its anchor is its prescribed vector up to \(\widetilde O(t^{-1})\), and its Hessian near the anchor is \(\widetilde O(t^{-1})\) by the spherical linear harmonic calculation in H407. For the latter error average the residual over nearby anchors via Cauchy–Schwarz and \(\int a_*^{-1}\,dA\le\widetilde O(1)\) on logarithmic disks by C297 (6). All required anchors are available off the marks. We can bound weighted errors there by the whole good-anchor integral of (6) without conditioning on the marked set.

For each unmarked disk l of area \(A_l'\), write \(d_{li}\) for the mean absolute deviation of \(\nabla b_p\) from its disk average, in ambient coordinates. H407 (5) now gives \(E\sum_l A_l'd_{li}^2\le\widetilde O(1/\epsilon_i)\) by the reciprocal integral bound and Poincaré. The larger range here still allows the ambient connection cost \(\widetilde O(L^2/t)\). On at least half the area of each disk, both full faces are unchanged at every chosen prefix, off negligible probability. This last assertion transfers separately from each ordinary marginal as in T442 §3. At the earliest window, a missing relevant final vertex must have a clock in a fixed logarithmic band of the first prefix. By conditional density \(2\Delta\), the order-k factorial moment for such hits in an enlarged disk is at most \((\epsilon_0(\log t)^{C'})^k\) on the past area test. Take \(k=\lceil(\log t)^2\rceil\), disk area exceeding the influence area of one vertex by a factor at least \((\log t)^3\), then \(C_0>C'+1\). This leaves negligible error after the polynomial bias. At window i the probability that a disk misses a relevant full vertex on good full geometry is \(\widetilde O(\epsilon_i)\), by independent ordering given each full list, **including** the biased marginal. The two successive gradients agree on the common half-area, so the disk mean absolute difference is at most \(C(d_{li}+d_{l,i+1})\) and vanishes absent an omission. Cauchy–Schwarz summed over disks and probability gives cost \(\widetilde O(L\sqrt{\epsilon_i/\epsilon_{i+1}})\) per step. The final window costs \(\widetilde O(L^2 t^{-3})\) by the same omission bound. For the first window Cauchy–Schwarz gives integrated absolute error and Hessian cost \(\widetilde O(L)\) off the marks. The marked disks are bounded directly by (7) and the logarithmic derivative bounds. Sum the windows and use \(W'=1+\widetilde O(t^{-2/3})\), with \(L^2 t^{-2/3}=O(L)\), to obtain (5) with \(\Psi=A_0\).
## 4. Tests and their products with the slope

First take b continuous in the four directions, with the size bound in §1. The deterministic f and F need only be measurable. Use the same centering fields \(E Z\) and \(E[UD]\) in both mesh inputs and the actual law. For mesh tests put the triangle data zero unless the physical sites alone have simplicial hull strictly containing \(2\mathbb B/3\), using the augmented gauge for the slope. At fixed t, the ordinary mesh means converge to the true means up to negligible error in t. For strict threshold probabilities the lower bound by their true analogues holds in the limit inferior up to negligible error. This is the H314 §3 argument. Eventually under Poisson rounding all physical columns are distinct, the simplicial hull and strict inclusion test are stable off a null threshold, and the gradients and evaluated functions converge off limiting edges. Use the polynomial bounds and dominated convergence at fixed t, also with the continuous half-ball volume tilt, then the negligible half-ball and cutoff changes. For probability upper bounds use a closed enlarged event when transferring from the true law to meshes, or bound its limit superior by the true closed event at a strictly smaller threshold. These transfers suffice for polynomially many deterministic tests at each t followed by the t estimates.

On simultaneous good geometry the face data and slopes are bounded by logarithmic powers. Where the full triples agree, b agrees exactly. Thus (4) bounds the difference of the two mesh means of \(\int f U\,dA\) in absolute value by \(\widetilde O(L)\), with constants depending on \(B_1\) and the fixed data bounds only. The first tail in (1) follows as in R565 (3). Indeed for any desired failure power J choose \(B_1>J+3\). A strict one-sided tail of probability greater than \(t^{-J}/4\) on the true law at a sufficiently enlarged logarithmic threshold would have mesh probability exceeding \(t^{-J}/8\) on fine meshes. For that mesh event E use
\[
                            l=\frac{1+{\bf1}_E/\nu(E)}2 .
\]
This violates the mean comparison, because the ordinary mesh mean is negligible in the limit and the conditional mean has at least the threshold with the given sign. Both signs can be treated this way. The argument applies for every radius down to one by (4).

Next compare the second integral in (1). In the difference the mismatches cost \(\widetilde O(L)\) as before. By (5) the remaining term reduces up to that cost in expected absolute value to \(\int U_1 F\cdot\nabla\Psi\,dA\). Work on an orthographic chart with a square of side \(O(L)\) covering the support and a bounded inverse metric. For \(L>\sqrt t/100\) use a bounded number of such charts by partitioning the directions into pieces of radius at most \(\sqrt t/200\) and using this smaller radius for each piece with the test cut off to it. We may thus do the comparison for each small disk separately with its own \(\Psi\) on a fixed enlargement. The planar Hessian of its pullback has expected integrated norm \(\widetilde O(L)\), including the extra connection coefficient \(O(L/t)\) times its gradient on area \(O(L^2)\). The new integral is a sum over two coordinates of
\[
                        \int U_1(x) F_j'(x)\,\partial_j\Psi(x)\,dx
\]
with bounded deterministic coefficients absorbing the metric and area factors.

For every dyadic subsquare of side r down to side in \([1,2]\), the integral of \(U_1 F_j'\) over it has magnitude \(\widetilde O(r)\) with any prescribed polynomial failure. Apply the first tail just proved in a containing disk of radius \(O(r)\) to the test with the square cutoff and the inverse area conversion. Choose its failure power after \(B_1\), to cover the mesh transfer, the polynomial bias, the union over squares and all polynomial cost bounds. In particular there is no \(t^\epsilon\) loss on the smallest squares. Resolve \(\partial_j\Psi\) by its dyadic averages as in H407 §4 and R565 §3. Its coarsest average costs \(\widetilde O(L)\). On each parent the sum over its children of their side times the absolute change from the parent average is at most a constant times the integral of the planar Hessian norm there by square Poincaré. Use the square integral estimates at each level, and the pointwise bound on \(U_1\) and Poincaré for the last within-square errors. Thus the mean comparison costs \(\widetilde O(L)\). The same one-sided bias argument as above proves the second tail. Together they give (1).

Finally for a Borel b approximate the function divided by its continuous positive size bound in \(L^1\) of the finite measure obtained by integrating the true law of the four directions over x on valid triangles with area \(dA\), symmetrizing the final three arguments. For each fixed t this is a finite Borel measure on a compact metric space. Continuous functions bounded by one suffice by regularity, and we can symmetrize the approximants. Multiply back by the bound. Both displayed observations in (1), including their deterministic centerings, converge in first moment at fixed t because all other factors are bounded at fixed t. The probability inequality for the strict event passes to the limit by taking a subsequence converging almost surely. All constants for continuous b used only the size bound. This proves the claimed Borel version. No continuity of b on a particular rounded mesh has been presumed.

## 5. Physical triangle correction

Apply the deterministic calculation H314 §2 on the T5, T6 and T16 geometry. We give the terms where the law enters. Write \(T=M_2/2\), \(E T=\tau I\) in tangent coordinates. With the standard good-event cutoff of T5, T6 (3) and T17 (1) give \(2w\tau=\rho+\widetilde O(t^{-2/3})\). Any replacement by the §1 convention costs a negligible deterministic mean error. In the northern chart write
\[
   T_\parallel=P T P^\top,\qquad J_3=P^{\otimes3} M_3,\qquad
   A_3=D^3p,\qquad
   q_t(\xi)=t(1-\sqrt{1-|\xi|^2/t})-|\xi|^2/2 .
\]
At the point \(x=\xi/G_K(\theta)\) the projected area factor is \(1+\widetilde O(L^2/t+t^{-2/3})\), the projected node offsets differ from \(P v_i\) by \(\widetilde O(t^{-2/3}+L/t)\), and \(\beta_i-\lambda_i=\widetilde O(t^{-2/3})\). In the notation of (2) we have \(u=\nabla_\xi Y+\nabla_\xi q_t+\widetilde O(1/L)\). These are the geometric statements in S311 §4 and H314 (3), using \(L^3/t=O(1)\). The cutoffs are inactive on contributing triangles on this event. Since \(D^j p=O(L^{1-j})\), the above substitutions, followed by integration by parts on the scalar trace, give up to \(\widetilde O(1/L)\)
\[
 \Lambda=\frac{\rho}{2}\int(Y+q_t)\Delta g\,d\xi
       + w\int\left(\tfrac16 J_3:A_3
            -(T_\parallel-\tau I_2):A_3[\nabla_\xi Y+\nabla_\xi q_t]\right)d\xi .
\]
The two deterministic tangent identities in \(T_\parallel\) and \(\tau I_2\) differ after projection by \(O(L^2/t)\). Its contribution is \(\widetilde O(1/L)\) even against the slope. The last integral is \(\widetilde O(1/L)\) at each prescribed polynomial accuracy by (1), using \(L^2 A_3\) as a bounded deterministic test, the chart factors and bounded \(\nabla_\xi q_t\). Indeed \(E M_3=0\) and \(E[(T-E T)\otimes D]=0\) by rotation through \(\pi\) about the observing ray. Finally \(q_t=|\xi|^4/(8t)+O(L^6/t^2)\) and \(\Delta^2|\xi|^4=64\). Thus the first integral contributes the two terms in (2) with error \(O(L^5/t^2)=O(1/L)\). This proves (2).

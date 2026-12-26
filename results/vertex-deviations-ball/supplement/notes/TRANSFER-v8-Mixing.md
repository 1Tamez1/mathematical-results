# TRANSFER T8 · Conditional decorrelation and volume cumulants at scalar charge

26 December 2026. Use the solid unit three-ball and the scalar grand law of TRANSFER T5–T7. Fix \(A<\infty\), take \(0\le b\le An\), \(v=4\pi/3,\ w=e/(v\,12\pi c_3)\) in the labelled convention, \(d\Lambda=w n^2\,dy,\ z=wvn^2\), \(R=n^{1/3}\). A list Y of vertices has weight \(\exp(-bD_K)\) on successful lists against the site measure \(\Lambda\) with count factorials. Here K is the convex hull, \(D_K=1-\operatorname{vol}(K)/v\). Denote the normalizing log partition by F. The lift X includes independent Poisson sites of intensity \({\bf1}_K\Lambda\) conditional on Y. Mark all sites by independent uniforms on \([0,1]\). Take \(d(x,x')=\sqrt n|x-x'|\) in directions, scaled area \(dA\), \(\sigma=dA/(4\pi n)\), \(f=n(1-r_K^3)/3\) for the radial value \(r_K\) when the hull contains the half ball and zero otherwise. Tildes allow fixed logarithmic factors. Negligible means smaller than every inverse polynomial in n.

## 1. Statements

Put \(m_s=\min(R,s^{-1/3})\) with \(m_0=R\), \(0\le s\le1\). Write W for the entire lift observed up to s, with marks. For fixed \(\delta>0,\ 0<a<d_0\le3\), let
\[
  m_s n^\delta\le r\le\sqrt n/100,\qquad
  U=X|_{\{d(o,x)\le ar\}},\quad V=X|_{\{d(o,x)\ge d_0 r\}}
\]
with o a deterministic direction. Use all radial levels and allow the marks and the vertex labels. The regions may be interchanged. Uniformly at these parameters, for measurable tests \(g(W,U),h(W,V)\) of fourth norms bounded by a fixed power of n, for every fixed J,
\[
 \boxed{
 \|E[g\mid W,V]-E[g\mid W]\|_1+
          E|\operatorname{Cov}(g,h\mid W)|=O_J(n^{-J}).
 }                                                                    \tag{1}
\]
These estimates average over histories. They do not give a supremum inside expectation. For every fixed \(p\ge1,\epsilon>0\), real \(a_i\) measurable in direction with \(\|a_i\|_\infty\le1\),
\[
 \boxed{
 \left|\operatorname{cum}\left(
   \int a_1 f\,d\sigma,\ldots,\int a_p f\,d\sigma\right)\right|
                       \le O_{p,\epsilon}(n^{1/3+\epsilon}).
 }                                                                    \tag{2}
\]
In particular each fixed derivative of positive order p in \(u\) of \(F(n,nu)\) is \(O_{p,\epsilon}(n^{1/3+\epsilon})\) on \([0,A]\). These are grand law assertions.

The proof uses T5 (1)–(4), T6 (1)–(2) and T7 (5). Use the proofs in CELL H196 §3, C294 §§2–4, E340 (1)–(4), D348 (1)–(10) with §§2–4, L349 (8) with its disk argument, M350 (2)–(7) with §§2–5, C351 (3)–(9) with §§2–5, G352 §§2–3, E359 §2, W366 §§2–4, C367 §§2–4 and P368 §§2–3. We give the changes required to these arguments. The ordinary geometry, shallow-site bound and estimates for one next clock cannot be transferred by a polynomial density comparison to the unweighted law.

## 2. A shallow-site estimate

Put \(\beta=b/z,\ c=w(1-\beta)\). For n large, \(w/2\le c\le w\). By T5 the lift has density proportional to \(\exp(-(1-\beta)\Lambda(K))\) against marked Poisson measure of intensity \(\Lambda\), with insertion ratios at most one. For each fixed \(B,\eta>0\), except with negligible probability,
\[
                \#\{y\in X:n(1-|y|)\le(\log n)^B\}\le n^\eta .         \tag{3}
\]
To see this apply the field (3) of W366 for \(n^{\delta'}\le q\le R\) in place of its radius r with fixed \(\delta'>0\), and its test at height \(1\le H\le(\log n)^B\). The field is supported in directions at distance less than \(20q\) from a chosen pole. Its inward boundary condition and derivative of the nonnegative test are independent of the law. In the product divergence inequality W366 (5) the hull derivative is now multiplied by \(1-\beta\). The hidden divergence still integrates with the full reference intensity since insertion can affect the test only where the divergence vanishes. Thus (6) there, writing V for the field, changes by
\[
                -\beta w n^2\sum_T\int_T N_T\cdot {\cal I}_T V\,dS ,
\]
where \({\cal I}_T\) uses the triangle vertex values and \(N_T\) is the outward unit normal. On the good geometry T5, only the upper graph in horizontal coordinates \(x=\sqrt n\,P y,\ |x|\le5q\) at the pole can contribute. In these coordinates the horizontal velocity is bounded and the velocity in \(n(1-o\cdot y)\) has size \(O(q)\). The normal's horizontal projection is \(O(q/\sqrt n)\) by the logarithmic support bound and \(q\ge n^{\delta'}\), and surface area is \(O(q^2/n)\). This bounds the change by \(O(\beta q^3)=O_A(1)\). The unchanged interpolation error is \(\widetilde O(1)\) by the Hessian cancellation in W366 §3 and the face diameter in T5. For the divergence sum there use T6 (2) on the support of radius \(O(q/\sqrt n)\). The multiplier \(\Delta p\) of W366 has size \(O(1/q)\) and scaled Lipschitz bound \(O(1/q^2)\), and \(EM\) can be replaced by n there since \(q\le R\). The change from projected directions to projected sites costs \(\widetilde O(q n^{-2/3})\), and the area integral costs \(O(q^3/n)\) by zero planar integral. On failures use the polynomial count moments and the polynomial derivative bounds of W366.

Consequently, for the event of a site in this strip within q of the pole and any event E outside the disk of radius \(20q\), their intersection has probability at most \(\widetilde O(1/q)\Pr(E)\) plus negligible error by W366 (4)–(5). The covering proof of W366 §4 now applies. Use \(O(R)\) centers of radius R in boundedly many separated classes, with the kth falling factorial moments of their occupied counts at most logarithmic powers for every fixed k. At each subsequent radius \(q=h^{4/5}\) below a parent of radius h the probability of k occupied children in a separated class is at most \((\widetilde O(h^2/q^3))^k\) plus negligible error. Stop just below \(n^{\eta/8}\) for small \(\eta\), using \(\delta'\le\eta/10\). The final strip count per disk is at most \(n^{\eta/2}\) with negligible failure by Poisson factorial domination. Only \(O(n^{\eta/4})\) final disks are needed to any prescribed polynomial probability accuracy by taking k large. This proves (3).

## 3. Comparing two conditional completions

First ignore vertex labels. When \(1-s\le(\log n)^{-B}\) for a sufficiently large B, the coupling of G352 §§2–3 gives (1) for bounded unit tests. Indeed, given the past, the free completion density against Poisson intensity \((1-s)\Lambda\) is proportional to \(\exp(-(1-\beta)\Lambda(K))\). Its factorial densities are bounded by those of that Poisson process by insertion. T5 and retained hidden points in unit disks give the revealed hull within logarithmic scaled radial depth of both full hulls, with logarithmic scaled Lipschitz bound as there. For any assignment of the union of two independent completions the near-boundary active points needed at a ray are within a fixed logarithmic radius L. In the band of logarithmic width l outside the past hull the simple-path estimate for k points at successive distances at most \(3L\) is
\[
           C n(1-s)l\,\big(C'(1-s)lL^2\big)^{k-1}.
\]
Take \(k=\lceil(\log n)^2\rceil\) and enlarge B. Exchanging labels on active components meeting one endpoint and inactive sites there preserves the sum of the two hull volumes on the relabeling-invariant good event, hence also the product density with coefficient \(1-\beta\). Use identity off that event. This couples the conditional joint and product with negligible mean failure since the gap exceeds \(3kL\). The case \(s=1\) is immediate.

Assume now \(1-s\ge(\log n)^{-B}\). We show the estimate of C367 (2) at this charge. For any fixed \(J\), event A' of \((W,U)\) of probability at least \(n^{-J}\) and \(|h(W,V)|\le1\), we have
\[
       |E[h-E[h\mid W]\mid A']|\le O(n^{-\delta/6}).                   \tag{4}
\]
For nonempty ranges one may take \(0<\delta<1/2\). Use the equal-area mesh approximation and adjoin the half ball. The loss of the latter is negligible in variation by T5 since it only decreases the unnormalized tilt and does not change it on good geometry. In the mesh of area \(\Delta\) per column use independent exponential clocks U of rate \(\Delta\), physical radius \((1-3U/(wn))_+^{1/3}\), independent red probability s and free probability \(1-s\). The log tilt before normalization is
\[
                                c\int f\,dA .                           \tag{5}
\]
Here f always uses the augmented hull. Only the prefactor in (5) changes. The radial clock conversion, geometry of supports, reference clocks and coloring are those at w. Take the mesh limit first at fixed n with generic representatives. The Poisson approximation, independent ordering and fixed-n rounding of C294 §2 and C351 §2 work verbatim by continuity and bounded density at fixed n.

Here are the needed estimates in the two biased copies used in C367. Use any \(0\le l(W,U)\le n^{J+1}\) of mean one at that mesh, now taking W to include the colors and red clocks, U and V the free endpoint data. Couple \(l\nu\) and \(\bar l\nu\) for the mesh law \(\nu\), \(\bar l=E_\nu[l\mid W]\), by shared W, conditionally independent endpoint pairs, and fresh common order and quantile seeds in the free gap. The conditional kernel there for either copy is ordinary because the bias is already observed. Individual full marginal failures negligible before bias remain so after bias. In particular:

* Late prefix geometry C294 (4) and D348 §2 follows from T5, the hidden Poisson filling with unchanged intensity and the independent order. The first quarter of an independent full order extending the free order precedes the midpoint of the free gap order with probability tending to one at fixed n. Retained hidden sites in fixed disks and logarithmic clock bands give the prefix comparison as in C294. For one next clock use C294 (6) with exponent \(-c n^2\) times the added physical volume, keeping ceiling \(wn/3\), normalizer at least \(e^{-\Delta wn/3}\) and density at most \(2\Delta\). The lower density in a sufficiently narrow inverse logarithmic interval just outside the prefix, in the units of C294 (7), uses only T5 for the reduced completion, conditioning on absence of this column with probability at least \(e^{-\Delta wn/3}\), and the same visible pyramid bound. This holds outside negligible failure per selected rank. Thus the quantile derivative bounds, local column counts and reciprocal altitude integral D348 (5) still hold. E340 (2) applies to each original marginal by its two hypotheses, then transfers to the biased copies. It gives simultaneous near-tie area \(\widetilde O(1+S^2 q)\) in every disk of radius S at threshold q for the triple and quadruple determinants there.
* By T7 (5) the discrepancy \(d_*=f_1-f_2\) is \(\widetilde O(m_s)\) uniformly on the good event, also for the late prefixes, since both use the same red predictor. Mesh rounding works with slack in the logarithmic powers because the predictor uses a finite net at fixed n with null boundary circles. By (3), the enlarged shallow disks of D348 §2 have total area \(\widetilde O(n^{\delta/10})\) even in expectation in the biased laws, using (3) with smaller exponent before bias and polynomial bounds on failures. Shallow rounded sites come from the physical strip of depth at most \(2/n\).
* With \(p_{ai}\) the complementary mixing weights of M350 and \(f'_i\) the resulting output levels, the comparison at retention or exchange is
\[
 \iota D_V + 2\Delta E\sum_{j:y_j\in B_0} I_j
                      \le -c E\int\sum_i(f'_i-f_i)\,dA .               \tag{6}
\]
Here \(\iota=1\) for exchanging the inner endpoint and zero for retention, \(D_V\) is the divergence of the \((W,V)\) marginals in the indicated order, \(I_j\) is D348's derivative cost at a free gap position and \(B_0\) a subannulus of the half plateau. Indeed condition on W and apply E359 §2 as in C367 (3). Projection on the biased endpoint pays for the entire bias entropy, and the gap derivative saving is unchanged by the entropy formula H196 §3. Only the change of density from the product law uses c. In particular no derivative loss accumulates over all columns from the \(O(1/n)\) change in the energy coefficient.

For clarity we detail how these inputs suffice at the smaller radii. Use
\[
 Z=|\nabla d_*|+|d_*|/r+1/r,\quad q=(\log n)^C/r,\quad
 L(E)=E\int_E \left(Z^2/n+Z/(rn)+(Z/r){\bf1}_{W(q)}+n^{-10}\right)dA
\]
on simultaneous good geometry, where \(W(q)\) is the near-tie set of the first input in E340 with sufficiently large logarithmic allowances. Take C still larger. The deterministic bounds of M350 (3)–(6) compare full-clock supports in units of w, using \(Z\le\widetilde O(1)\), \(r\ge n^\delta,\ r^2\le n\). In the slope term the varying weights multiply the discrepancy by the row sum identity. The common contact triangle and determinant test use the first input even for red contacts. On a half plateau, upper locality uses free seeds up to \((\log n)^{B+5}\) at late positions as in C351 §4, with fixed-n available area proportional to \(1-s\). Therefore (6) bounds either the exchange divergence or the local cost D348 (1) on an interior half plateau by \(\widetilde O(L(E))\) up to negligible errors. In that cost the positive midpoint defect in units of w is multiplied by \(c/w\) on using (6), and this is at least \(1/2\). Use only free positions in the derivative cost and the full area in the midpoint term. The restrictions on \(r\) and E340 give \(L(E)=\widetilde O(1)\) initially.

Now use the crossing and smoothing proof D348 §§3–4 as adjusted in C351 §3 and C367 §3. On nested smaller bands one obtains a smooth \(\Psi\), a nonnegative G and a marked set \(\mathcal J\), with \(D_*=n^{\delta/10}\), satisfying
\[
 \begin{split}
 \sup (|\Psi-d_*|+|\nabla\Psi|+|\nabla^2\Psi|)&\le\widetilde O(1),
 & |\nabla^2\Psi|&\le G+\widetilde O(1){\bf1}_{\mathcal J},\\
 E\int G^2\,dA&\le\widetilde O(1), & E|\mathcal J|&\le\widetilde O(D_*),\\
 E\int_{W(q')}|\nabla d_*-\nabla\Psi|\,dA
          &\le\widetilde O(D_*+r\sqrt{q'}) && (q'=q,1).
 \end{split}                                                          \tag{7}
\]
Use \(W(1)\) for the full band and the failure conventions of D348. To check the dependence on the law, at each remaining fraction window \(\epsilon'\) of the free count, the expected square costs off the shallow disks in D348 (6) are \(\widetilde O(1/\epsilon')\). The eligible crossing trials have probability comparable to \(\Delta e\) for the truncated quantile gap e, using the proved kernel bounds and later avoidance by the upper density. Disjointness and loss per trial use the physical clock geometry at w. The factor \(1/(1-s)\) for the free count is logarithmic, and the table remainder has integrated square cost \(\widetilde O(r^2m_s^2/n^2)=\widetilde O(1)\) by the common-weight derivative calculation in C351. No comparison of supports with different clock units occurs. In telescoping slopes, the expected total area of disks both witnessing and changing later is \(\widetilde O(\epsilon'(1+r^2q'))\). Indeed, enlarge allowances so the disk count on geometry is \(\widetilde O(1+r^2q')\) by E340. For witnesses with a remaining member use the fresh permutation given each full list and colors and the local tuple bound. For already seen witnesses use the past test of D348 §4, which implies the enlarged full test on geometry, and the conditional later-hit bound \(\widetilde O(\epsilon')\). The common good event is imposed only after using the unconditional kernel bounds, with failure absorbed by polynomial moments. Cauchy–Schwarz with the preceding square costs and D348 (9)–(10) gives the last line of (7) on unmarked disks, the first window using D348 (5) and the last the remaining-area bound. The marked contribution is at most \(\widetilde O(D_*)\) by (3). This verifies the biased input modifications including the free ordering.

As in C367 (6)–(7), integration by parts with a smaller band cutoff and \(|\Psi|\le\widetilde O(m_s)\) gives mean squares of \(\nabla\Psi,Z\) averaged over area and law at most
\[
 \widetilde O(m_s/r+m_sD_*/r^2+m_s^2/r^2+D_*/r^2+1/r)
                                           =\widetilde O(n^{-\delta}).
\]
Cover the next band by \(O(r)\) disks of radius \(\sqrt r\) with bounded overlap of triples. Each has witness area \(\widetilde O(1)\). The disk estimate L349 (8) on \(|\nabla\Psi|+|\Psi|/r\) gives disk constants of expected sum of squares \(\widetilde O(r n^{-\delta}+1)\). The inverse-distance term from \(\mathcal J\) costs \(\widetilde O(D_*)\) on the witnesses by local integrability and the area bound. Cauchy–Schwarz for the disk constants and (7) for the gradient replacement give
\[
                E\int Z{\bf1}_{W(q)}\,dA
                   \le\widetilde O(r n^{-\delta/2}+\sqrt r+D_*).
\]
Hence \(L(E)\le\widetilde O(n^{-\delta/2})\) for the final exchange, proving this bound on \(D_V\). Use the entropy bound \(\sqrt{2D_V}\) for differences of bounded unit tests. Pass to the marked lift as in C367 (8) and C351 (9), first with continuous bounded list tests and l normalized by the mesh mean. The replicated marginal densities are bounded above and below at fixed n. All finitely many distinct reference sites occupy separate columns eventually, so coloring and clock rounding converge to independent Poisson groups with shared arguments retained. The change (5) preserves these bounds and convergence. Remove the half ball by variation, including the conditional product using the joint and marginal variation bounds, and approximate indicators and bounded tests in first moment of the associated marginals. Normalization by an event of probability at least \(n^{-J}\) costs at most \(n^{J+1}\) at sufficiently fine mesh. This proves (4).

## 4. Iteration and cumulants

Apply the local restriction of P368 §2. Its tests on local support maxima hold with negligible failure by T5. They imply the exact global support values and recovery of each radius from a disk of radius \(2L\) for a fixed logarithmic power L, by the near-maximizer Lipschitz comparison there. The restricted exponential density still factors across a collar of width a fixed fraction of r given W and the free data in the collar, since the exponent in (5) is additive over directions. Thus the nested prediction argument P368 §3 applies to (4). In detail, for any unit inner test, deviations of its conditional mean given W and the exterior from its conditional mean given W exceeding \(n^{-\delta/8}\) have negligible probability. Otherwise a signed exception of polynomial probability contradicts (4) with interchanged ends. Restriction changes both means by negligible integrated error, harmless even on polynomial-probability events. For each prescribed J split the gap into sufficiently many fixed smaller gaps and collars. Predict a centered inner test on the next exterior, clip at \(n^{-\delta/8}\) times its current bound and center again given W. The conditional independence makes the prediction measurable in W and the next collar. Each step costs negligible first moment error and multiplies the bound by \(2n^{-\delta/8}\). The tower property proves (1) for unit tests. Duality gives the reverse orientation. Vertex labels are recovered from enlarged regions except with negligible probability by the nearby supporting normal tests of P368 and T5. Truncate fourth-norm tests at sufficiently large powers of n for a given accuracy and use Hölder's inequality. For covariance use the W-measurable sign in duality.

Finally take \(s=0\). For any p deterministic directions use joint cumulants of their f values, defined by the finite partition formula. Each individual moment product is bounded by \(\widetilde O(R^p)\) by T5 and the polynomial bound everywhere. Set \(r_*=R n^\xi\) for arbitrarily small fixed \(0<\xi<1/6\). If at least one of the directions is at distance greater than \(4p r_*\) from the first, some interval \([2j r_*,(2j+1)r_*]\), \(1\le j\le p\), contains no distance to the first. There are then two nonempty groups. By local recovery with the reserved margins and (1) at \(r=2j r_*\) and fixed smaller gap multipliers, every subset moment differs negligibly from that for independent groups. One can use the local recovered f clipped to \([0,n]\) and define it as zero on local failure. The joint cumulant for independent groups vanishes by factorization of the exponential moment and additivity of its logarithm. Hence the original one is negligible there. The remaining tuples have \(\sigma^p\)-measure \(O_p((r_*^2/n)^{p-1})\). Integrate the partition formula with bounded weights, choosing \(2(p-1)\xi<\epsilon\) for \(p>1\), to obtain (2). For \(p=1\) use T5 directly. Since \(nD_K=3\int f\,d\sigma\) except on negligible failure and both are bounded by n, differentiation of the finite exponential moment gives the derivative conclusion.

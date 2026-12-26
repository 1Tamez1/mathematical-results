# TRANSFER T68 · Localization at a growing volume charge

26 December 2026. A positive exponential tilt of the ordinary Poisson vertex count can have an arbitrarily large parameter. In its filled-list representation the interaction with the missing volume changes by a factor of order one. The angular length for the height estimates contracts. We obtain geometry on that shorter scale and a bound for the number of near-boundary sites on larger disks.

## 1. Statements

Use the solid unit ball in dimension three with volume probability \(\mu\), \(v=4\pi/3,\ w=e/(v\,12\pi c_3)\) in the labelled convention, \(z=wv n^2\) for real n large. Give lists in convex position mass with site intensity \(d\Lambda=w n^2\,dy\) against ordinary volume, count factorial and weight \(e^{-bD}\) with
\[
  D=1-\mu(K),\quad K=\operatorname{conv}(\text{list}),\quad
 0\le b\le z,\quad \beta=b/z,\quad R=(n^2/(n+b))^{1/3}.
\]
Write F for the log normalizer, M for list size and \(x=EM\). The lift X includes independent Poisson sites of intensity \({\bf1}_K\Lambda\) conditional on the list. Use independent uniform marks if desired. Length on the unit sphere is scaled by \(\sqrt n\), with scaled area \(dA\), area probability \(\sigma\), and \(\rho=1/(4\pi)\). Use scaled chord disks unless otherwise specified. On \(K\supset B/2\) let \(G\) be its gauge, \(Y=n(G-1)\) on directions, \(f=n(1-G^{-3})/3\), and set both fields to zero otherwise. Tildes allow fixed logarithmic powers and negligible probabilities are smaller than every inverse polynomial in n.

For \(b>0\) the original list is exactly the vertex list of an ordinary Poisson sample of mean b tilted by \(\exp(M\log(z/b))\). In the full range above
\[
 \begin{split}
 \Pr(K\subseteq L)&\le \exp(-c(n+b)(1-\mu(L)))\qquad (L\subseteq B\text{ compact convex}),\\
 \Pr(\inf_{\mathcal D}Y\ge u)&\le\exp(-c u l^2/R^3)
       \qquad(0<u\le c_0 l^2),
 \end{split}                                                         \tag{1}
\]
where \(\mathcal D\) is a scaled geodesic disk of radius \(l\le\sqrt n\).
For any fixed \(d>1\), outside probability at most \(\exp(-(\log n)^d)\),
\[
 \boxed{\quad c n\le M\le Cn,\qquad K\supset B/2,\qquad
       \sup Y\le\widetilde O(R),\quad
       \sqrt n\sup_{o,\,P_o\in\partial G(o)} |P_o-o|
                      \le\widetilde O(1).\quad}                        \tag{2}
\]
All face diameters in scaled distance are logarithmically bounded. Every scaled unit disk contains at most logarithmically many vertex directions. The scaled Lipschitz constants of Y and f are logarithmically bounded. For \(0\le s\le1\) set \(m_s=\min(R,s^{-1/3})\) with \(m_0=R\). From the X sites with marks strictly below s, without vertex labels, one can predict f to uniform error \(\widetilde O(m_s)\) off negligible probability at each deterministic s.

For fixed \(a,\eta>0\), except with negligible probability simultaneously on disks of radii \(1\le r\le 2\sqrt n\),
\[
 \boxed{\quad
  \#\{y\in X:\theta_y\in D(o,r),\ n(1-|y|)\le(\log n)^a\}
                 \le n^\eta(1+r^2/R^3).
 \quad}                                                               \tag{3}
\]
Here \(\theta_y=y/|y|\), ignoring null zero sites. In particular the estimate transfers under a density bounded by a fixed power of n.

The following accuracy holds with the actual R, using the T5 triangle tensor T and its mean \(\tau I\) in the large R range specified below. Set \(H=(n/3)E D,\ a_0=E\sum_{\rm vertices}(1-|y|)\).
\[
 \begin{split}
   F&=2n+\widetilde O(n/R^2),\qquad x=n+\widetilde O(n/R),\\
   a_0&=H+\widetilde O(1),\qquad
               2w\tau=\rho x/n+\widetilde O(1/R^2).
 \end{split}                                                         \tag{4}
\]
The last assertion is for \(R\ge(\log n)^K\) with K sufficiently large. More precisely, given fixed d, the fixed test constants and polynomial family size exponent in T5 (3), one can fix K so in this range T5 (3) and its §3 fourth-point and altitude area estimates hold at the precision of (2). Also, for each deterministic smooth angular test \(\phi\) supported in a disk of scaled radius \(l\) between a sufficiently large logarithmic power and \(10 R\), with scaled derivative bounds \(C_j l^{-j}\) through order two,
\[
 \left|\sum_{\rm vertices}\phi(\theta_y)-x\int\phi\,d\sigma\right|
                                  \le\widetilde O(l)                  \tag{5}
\]
at that precision per test. Polynomially many specified tests are allowed together with an increased initial precision. No prescribed-count or global allocation assertion is needed.

Inputs are CELL G167 §§3–4, U382 (2), V123 §§1–4, H124 §§2–4, W366 §§2–4, T3 §§2–5, T5 §§2–5 including its original tensor, motion and energy calculations, T6 §§2–4 for the local radial field, T7 (5) with §4, T8 §2, T61 (3), and T65 (1). We give the changes to the earlier proofs. The earlier probability estimates at \(b=O(n)\) alone would allow an exponentially large loss.

## 2. Confinement and the first length

Summing the interior Poisson list in the ordinary sample gives the claimed tilted representation. As in T5 (4), the density of X against the Poisson law of intensity \(\Lambda\) is
\[
                     \exp((1-\beta)\Lambda(B\setminus K)-F).
\]
Thus all factorial moment bounds by the reference apply through \(\beta=1\). Also \(0=F(n,z)\le F(n,b)\le 2n+O(n^{1/3})\) by this density and U382 (2).

The unweighted mass at \(j\ge1\) has log \(2j(1+\log(n/j))+O(j^{1/3}+\log(2+j))\) by U382 (2). Hence \(M>Cn\) costs \(e^{-c n}\) for a sufficiently large C. For \(b\le\varepsilon n^2\) with \(\varepsilon\) small fixed, the term at \(\lfloor n\rfloor\) and T65 (1) give \(F\ge n\), which excludes \(M<c n\) at the same precision with small c. For \(b\ge\varepsilon n^2\), use \(D\ge c_1/(j+1)\) at size j by T61 (3), decreasing the constant for bounded counts. At \(j<c n\) the penalty now exceeds \(4n\), on decreasing c again. This proves the count assertion. Polynomial moments on all discarded events pose no problem by the factorial bound, including through fixed powers of \(\log n\) in the orders as in T5 §2.

Write \(p=\mu(L)\). The comparison T3 (9) holds up to \(b=z\) inclusive by G167 with the nonincreasing exponential test in T3 (8). Its intermediate bound, increasing the activity from pz to z, gives
\[
 \Pr(K\subseteq L)\le
        \exp(-b(1-p)+ F(n,pb)-F(n,b)).
\]
It also holds for zero p by the empty term. The difference of F values is at most \(b(1-p) E_{n,0} D=o(b(1-p))\) in the sense of a uniform vanishing coefficient, by monotonicity of the tilted mean and T5 (2) at zero. Use T3 (4) also for \(b\le n\). This proves the first inequality of (1). The homogeneous sublevel body of T3 §5 loses at least \(c u l^2/n^2\) in volume fraction, proving the second. A cap net as there gives, at arbitrary precision of (2),
\[
      K\supset(1-\widetilde O(R^{3/2}/n)) B,\qquad
      \sqrt n\,|P_o-o|\le\widetilde O(R^{3/4}).                        \tag{6}
\]
The cap volume fraction is bounded below by a constant times height squared and the support estimate uses \(P_o\cdot o\ge1\). If R is bounded by a fixed logarithmic power, this already gives (2) with logarithmic losses. Directions of faces are then within logarithmic scaled distance of the common normal. Count all lifted sites in this shell over a net of scaled unit disks enlarged by two, using the factorial bound with logarithmic mean. This gives the asserted local count bound at the required precision.

## 3. Large R and window comparisons

Work now at \(R\ge(\log n)^K\). We specify how to choose K without using geometry at the new charge as an input. Obtain T3 (1) with accuracy \(\delta=(\log n)^{-a'}\) for any fixed \(a'>0\), working at an initially larger failure power. In the notation of T3 §3 put
\[
  \lambda=(\log n)^{-B_0},\quad B_0>\max(5,2a'+2),\qquad
  \sqrt n\, r_j=2^{-j}R^{3/4}(\log n)^B,\qquad
          (\log n)^m\le\sqrt n\,r_J<2(\log n)^m .
\]
First take B large enough that the shell error in (6) divided by \(r_0^2\) is \(o(\lambda)\) and its support error in unscaled distance is \(o(\delta r_0)\). Choose m sufficiently large for the finite records, precisions and V123 (2) as in T3 §3. These choices do not depend on K. Increase K so the starting scale exists, all scales satisfy V123 (2) with \(N=nr^2\), and
\[
             b r^4/N\le (\sqrt n r_0)^2/R^3
              =(\log n)^{2B}/R^{3/2}=o(\lambda^4).                    \tag{7}
\]
Indeed \(r_0^2\le n^{-1/2}(\log n)^{2B}\), and the shell inclusion in V123 (3) follows from (6).

In a recorded deletion at a chart passing V123 (3), T3 (6) gives weight loss at most \(\exp(C b r^4)\). Insertion never decreases the kept weight. The unweighted deleted and inserted masses at a failure of the gain test have precisely the bounds in T3 §3 obtained from V123 (10)–(12), at the current intensity. For a fixed record with its deletion region U, integrate the kept lists passing the insertion mass test against their weight. Multiplication by the lower bound on insertion mass gives at most the full grand sum, since the U sites of each completed list identify the added sites and factorials split. Thus the failure mass divided by the full sum is at most
\[
          \exp(N(C\lambda^4-2\lambda^3)+C b r^4)
\]
per record, using the deleted mass bound there. Equivalently one can first restrict deletions to at most \(C_1 N\) sites and bound the rest by \(2^{-C_1N}\exp(C_2 N+C b r^4)\) via doubled activity on the deleted sites. This calculation allows real n and involves no ratio between prescribed counts. By (7), increasing m absorbs logarithms of record counts and all unions of scales and frames.

We have V123 (4) on the same family of tests as in T3 §3. The exact dilation in H124 (6), the convergence to zero of the normalized initial error at every bounded index by (6) here, and \(J\lambda^{1/4}=o(1)\) give H124 (5) throughout by its §§2–3. The larger distances beyond \(r_0\) in H124 §4 use the two bounds in (6) here, costing \(o(\delta)\) times distance and squared distance respectively, by choice of B. This proves the angular and face estimates of T3 (1). At the final chart the probability of p marked sites in a sheared record box of T3 §3 is bounded by
\[
                   e^{C b r_J^4}(C n r_J^2/p)^{2p}.
\]
Indeed the marked-site volume bound there gives \((C r_J^4/p)^p\), the factorial activity gives \((w n^2)^p/p!\), and the shorter successful list integrates against its own weight to at most the full sum. Taking \(p=\lceil C_3 n r_J^2\rceil\) and covering as there gives the angular counts. The deterministic proof of T3 (2) now allows simultaneous deletion of j sites separated at \(20l_0\), \(l_0=(\log n)^m/\sqrt n\), at weight loss at most \(\exp(C b j l_0^4)\le 2^j\), increasing K since \(b l_0^4\le(\log n)^{4m}/R^3\). All statements can use invariant events defined by the geometric tests themselves, regardless of nets in their probability proofs.
## 4. Height at the shorter scale

Here we give the transfer through T5 (10), detailing the changes of error size. Use \(p=\lceil(\log n)^{d+3}\rceil\), with initial failures as in T5 §2 at power at least \(d+7\) and larger when required. For large R, \(b/n^2\le R^{-3}\) and \(M\in[n/2,2n]\) except with exponentially small probability by T65 (1) at \(\lfloor n\rfloor\) and the mass bound of §2 here. Indeed the log normalizer is at least \(2n-o(n)\). Use the invariant T5 event \(\mathcal E\) for truncating T, with that count interval, the shell and angular conclusions at the mesh of §3 here, increasing m for the shell. Its initial height and slope cutoffs at \(H_*=\sqrt n(\log n)^{C_*}\) follow from (6) since \(R^{3/2}\le\sqrt n\). Its tensor mean is bounded below away from zero by the same trace argument. Put \(c_*=w(1-\beta)\). In this range \(w/2\le c_*\le w\) for n large.

The two-input comparison T5 (6) holds with this \(c_*\), since the columns, the entropy of their first clocks and the physical clock conversion have not changed. The variational density uses \(c_*\) multiplying the missing clock integrated in \(dA\). For the fourth-point area calculation in T5 §3 a simultaneous choice of j separated true witnesses costs at most \(2^j\) in the shorter list integration by §3 above, just as in that proof. Conditional hidden integration is unchanged. The retained contact triangles and the bound on their multiplicity are deterministic on the geometry event. Thus the same product estimate of a logarithmic power times the height threshold per colored piece gives the simultaneous area bound there, also for the altitude test. Substitution in the deterministic test of T5 §3 and application of the two-input comparison give its (5), with \(\mathcal D=\int|\nabla Y|^2d\sigma\). For sums of disjoint tests up to null sets one may radially project the matrix on the allowed norm ball on overlaps, leaving all integrals unchanged and enforcing the literal supremum bound.

Use T5 §4 for
\[
                        (\log n)^{B_*}\le t\le 2R .
\]
The starting exponent \(B_*\) for the motion depends on the mesh, initial cutoffs, fixed precision and tests, so we may now increase K. The trace estimates and dyadic projected-mean error in T5 (7) require \(t^3=O(n)\). The fixed-parameter divergence is zero, the score in (8) is \(c_* t^2 B_j+\widetilde O(t)\), and \(c_*\tau\) is bounded below. These are precisely the changes of measure in the derivation through T5 (9). In particular for N separated charts at this scale the moment there is bounded by \(\widetilde O(1+\|\mathcal D\|_p/N)\). No cutoff event is differentiated.

Now double from the starting scale to the first \(t_*\ge R\). The rotation average with \(N\asymp n/t^2\) gives T5 (10) with \(R^2/n\le n^{-1/3}\) in its intermediate terms and with final term \(C R^{-2}\|\int Y^2d\sigma\|_p\). For \(l=R/(\log n)^2\), (1) gives
\[
 \left\|\Big(\inf_{D_{\rm geo}(o,l)}Y\Big)^2\right\|_p
                                     \le C(p R^3/l^2)^2 .
\]
Indeed the tail before \(c_0l^2\) has this moment bound, and \(l^4/R^3=R/(\log n)^8\) dominates \(p\log n\) after enlarging K. Use \(Y\le n\) beyond the cutoff. By the deterministic gradient estimate following T5 (10) and averaging, the final term is bounded by
\[
           \widetilde O(1)+C(\log n)^{-2}\|\mathcal D\|_p .
\]
The last coefficient absorbs, proving \(\|\mathcal D\|_p\le\widetilde O(1)\) and T5 (3) at the stated precision by its (5). The one-chart estimate at the net centers and final smoothing of T5 §5 give
\(\sqrt n\sup|P_o-o|\le\widetilde O(1)+C R^{-1}\sup Y\), since the radial component costs \(\widetilde O(1)\) by (6). The same disk minimum bound at the net centers, with an enlarged logarithmic power, controls \(\sup Y\) by \(\widetilde O(R)+C(l+1)R^{-1}\sup Y\). This proves (2) also for large R. All logarithmic exponents used to require a lower threshold on R were fixed before making that final choice of K. The small R argument in §2 allows any such fixed threshold.

The predictor follows directly from (2) and the hidden filling. For \(s\le R^{-3}\) use zero. Otherwise the minima of earlier radial clocks \(n(1-|y|^3)/3\) in disks of radius \(m_s\) at net centers of mesh \(m_s/2\) give the bound in T7 (5). On good geometry those clocks are bounded below by the local minimum of f, and conditional on the vertex list a hidden band just inside the radial surface of clock width \(m_s(\log n)^3\) has earlier intensity at least \(c' s m_s^3(\log n)^3\) in each disk. Use a union bound and the Lipschitz estimate. The same proof permits every fixed polynomial precision jointly over actual observed marks by the vertex conditioning and the hidden Poisson insertion argument of T7 §4.

## 5. Pressure, radial field and local counts

Integrate the estimate \(E D\le\widetilde O(R/n)\) from zero to b. It holds by (2) and radial integration, uniformly on the whole interval at the corresponding R. Since
\[
 \int_0^b (n^2/(n+u))^{1/3}\,\frac{du}{n}
           =\tfrac32 n^{-1/3}((n+b)^{2/3}-n^{2/3})\le Cn/R^2 ,
\]
U382 (2) yields the F assertion. In the large R range take the secants at \(n\exp(\pm1/R)\) with b fixed, allowed since \(\beta=o(1)\). R changes by a bounded factor. Convexity in log activity gives the x assertion from the derivative \(2x\) with respect to \(\log n\). For bounded logarithmic R it follows directly from (2) and the count tails. Likewise \(a_0,H\) are at most logarithmic in this latter case.

For (5) take large R and the local radial field of T6 §§2–3 with unit angular radius \(s'=l/\sqrt n\). Use \(q=|y|^{-1}-1\) close to the sphere, continued smoothly and monotonically inwards, constant above one near the origin. Clip the minimum of the q values in the fourfold cap at one, defaulting to one. Ties in the clipped constant part have zero derivative almost everywhere, other ties are null. The negative divergence includes the signed term \(-b\dot\mu_V(K)\). The charge does not change the factorial multiplier at a contact, and on good geometry
\[
                 b|\dot\mu_V(K)|\le
                        \widetilde O(b R l^2/n^2)=\widetilde O(1),
\]
since the speed is \(\widetilde O(R/n)\) and participating surface area is \(O(l^2/n)\) by T6 §2. All unweighted interpolation and projection estimates of T6 §3 therefore give the same bounds with \(\sqrt n\,s'=l\). In detail the negative divergence is \(N_\phi+\widetilde O(l)\), the signed contact integral is within \(\widetilde O(l)\) of \(w\int\phi\,\operatorname{tr} T\,dA\) and the absolute contact mass is \(\widetilde O(l^2)\). The tensor integral fluctuates by \(\widetilde O(l)\) by §4, taking the disk radius enlarged by a fixed factor. These estimates use (2), \(R/n\le n^{-2/3}\) and the local oscillation of G. The two divergence identities of T6 §3 give for \(X_*=\|N_\phi-E N_\phi\|_{2p'}\), \(p'=\lceil(\log n)^{d+2}\rceil\),
\[
 X_*^{2p'}\le\widetilde O(l X_*^{2p'-1}+l^2 (X_*+C)^{2p'-2})+o(1).
\]
The charge term keeps its sign before being bounded. This proves (5) by division for \(X_*\ge p'\), the trivial bound otherwise, rotation invariance and Markov's inequality at increased powers.

For \(a_0\) we only need the following deterministic use of these tests. Let \(\mathcal N\) count vertex directions and put \(\mathcal L=\mathcal N-x\sigma\). At each dyadic scale t from R down to a sufficiently large logarithmic power use smooth rotational kernels \(K_t\) of mass one in \(dA\) supported in scaled radius t, with \(t^2 K_t\) satisfying the derivative bounds in (5). Take a fixed smooth nonnegative cutoff of squared chord distance divided by \(t^2\), normalized by the disk area calculation. Uniformly at these scales \(E\|K_t\mathcal L\|_{L^1(dA)}\le\widetilde O(n/t)\) by (5), the count moments and Fubini. Thus
\[
                         E|\mathcal L[f]|\le\widetilde O(n).
\]
Indeed start with \(K_R f\) using (2). In the telescoping differences use
\[
 K_{t/2}f-K_t f=K_{t/2}(f-K_t f)-K_t(f-K_{t/2}f)
\]
by commutation of rotational kernels. The inner differences are \(\widetilde O(t)\) on good geometry. Use total variation for the last logarithmic scale and the count moments on exceptions. At vertices \(1-|y|=f(\theta_y)/n+\widetilde O(R^2/n^2)\). Consequently \(a_0=(x/n)H+\widetilde O(1)=H+\widetilde O(1)\) by the x estimate. Finally the global radial field of T6 §4 costs at most \(\widetilde O(b R/n)=\widetilde O(n/R^2)\) in expected absolute charge derivative. The remaining geometric errors there are \(\widetilde O(n^{1/3})\), also bounded by this order. The trace identity gives \(16\pi w n\tau=2x+\widetilde O(n/R^2)\), as claimed.
## 6. Shallow sites on larger disks

Fix \(a,\eta>0\) in (3), decreasing \(\eta\) below \(1/10\). For \(R\le n^{\eta/8}\) use just the reference factorial bound. On a given disk the strip count has factorial moments bounded by the powers of \(C r^2(\log n)^a\), so a logarithmic multiple of \(1+r^2\) suffices to arbitrary polynomial precision. This is absorbed by the right side of (3) with room for fixed covering factors. Here and below test a scaled one-net of centers and dyadic radii enlarged by fixed factors, including the full sphere, to obtain simultaneity.

Suppose \(R>n^{\eta/8}\) and \(n^{\eta/11}\le q\le R\). For an event E in the lifted configuration outside \(D(o,20q)\), including any marks there, and the event A of at least one site in the strip over \(D(o,q)\),
\[
                  \Pr(A\cap E)\le \widetilde O(1/q)\Pr(E)
                                          +O_J(n^{-J})                  \tag{8}
\]
for every fixed J. Use the inward field and capped minimum test in W366 §§2–3 as in T8 §2. The lifted density gives the change
\(-\beta w n^2\sum_T\int_T N_T\cdot{\cal I}_T V\,dS\)
in W366 (6) since the hidden divergence is still at full reference intensity. The horizontal velocity in the horizontal scaled chart is bounded and the axial one in units of \(1/n\) is \(O(q)\). The normal is within \(O(q/\sqrt n)\) of the axis where a vertex moves, and participating surface area is \(O(q^2/n)\). This bounds the change by \(O(\beta q^3)=O(1)\). The interpolation error still costs \(\widetilde O(1)\), since the normal-slope bound and face diameters of (2) give the Hessian estimate \(\widetilde O(q^{-2}+q/n)\) after the cancellation of W366 §3 and \(q^3\le n\). In the divergence term evaluate \(\Delta p\) there on projected directions by (5), multiplying the test by q for its normalization. Its scaled support fits inside \(5q\). Replacing directions by the projected sites costs \(\widetilde O(qR/n)\) as the number of participating vertices is \(\widetilde O(q^2)\), their projection error \(\widetilde O(qR/n)\) and the multiplier has derivative \(O(q^{-2})\). The expected directional term costs \(O((x/n)q^3/n)\) by the zero planar integral and the area element in W366. The polynomial moment bounds absorb exceptions. The test derivative lower bound W366 (4) now proves (8).

For a disk with \(r\ge R\), cover by at most \(C r^2/R^2\) deterministic R-disks split into a bounded number of classes with center separation exceeding \(22R\) within each class. For each fixed j, successive applications of (8) bound the jth falling factorial moment of the occupied count in one class by
\[
             \big((\log n)^C r^2/R^3\big)^j+O_{J,j}(n^{-J})
\]
with arbitrary J. Thus \(n^{\eta/4}(1+r^2/R^3)\) disks suffice up to a constant with negligible failure, by choosing j for each requested precision. For \(r<R\) start from one enlarged R-disk, or a bounded number at a nearby net center. Below each initial disk use the descent of W366 §4. From radius h cover by \(O((h/q)^2)\) disks at \(q=h^{4/5}\), separated in classes as above, stopping at the first radius below \(n^{\eta/8}\) so the last radius is at least \(n^{\eta/10}\). The probability of j occupied children in a class is bounded by \((\widetilde O(h^{-2/5}))^j\) plus negligible error by (8). There are only polynomially many deterministic disks and boundedly many generations depending on \(\eta\). Outside a set of any specified polynomially small probability only a bounded number of occupied children per parent is needed, with the bound allowed to depend on that precision. The last disks have strip counts at most \(n^{\eta/2}\) with negligible failure by the factorial bound. Multiplication and absorption of constants give (3).

At \(b=z\) the lift is the ordinary Poisson process and the expected number of strip sites over the sphere is of order \(n(\log n)^a\). Hence the old global subpower estimate of T8 (3) could not hold uniformly here. The factor \(1+r^2/R^3\) and local use of the radial field avoid requiring such an estimate.

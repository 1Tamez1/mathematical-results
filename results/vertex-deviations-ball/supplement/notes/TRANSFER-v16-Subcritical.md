# TRANSFER T16 · Confinement and angular transport when missing volume is rewarded

26 December 2026. Use the solid three-ball \(B\), volume fraction \(\mu\), \(v=4\pi/3\), labelled \(D=12\pi c_3\) and \(w=e/(vD)\). For real n large use activity \(z=wvn^2\) against \(\mu\) with count factorials. Sum over lists all of whose sites are vertices, including the empty list. Write M for the count, K for the hull, \(U=\mu(K)\), Z for \(n(1-U)\), F for the log sum and x for the mean count after applying the weight
\[
        W_b(K)=\exp(-b(1-U)),\qquad b=-\lambda n,\quad
        0\le\lambda\le1-(\log n)^{-L}.                                 \tag{1}
\]
Here \(L>0\) is arbitrary and fixed. Thus \(F=F(n,b)\) uses b as its independent second argument. Use \(R=n^{1/3}\). A tilde allows fixed logarithmic powers depending on fixed parameters. Statements about geometry hold with failure at most \(\exp(-(\log n)^d)\) for any prescribed fixed \(d>1\), by choice of logarithmic powers.

## 1. Statements

Uniformly in (1), the following bounds hold.
\[
 \boxed{
 \begin{split}
 \Pr(K\subseteq H)&\le\exp(-c n(1-\lambda)(1-\mu(H)))\quad
                            (H\subseteq B\text{ compact convex}),\\
 F(n,b)&=2n+\widetilde O(R),\qquad x=n+\widetilde O(n^{2/3}).
 \end{split}}                                                          \tag{2}
\]
On \(K\supset B/2\) write \(G\) for the gauge, \(Y=n(G-1)\) on directions, taking Y zero otherwise. For the infimum in a geodesic disk of unit-sphere radius \(l/\sqrt n\) with \(l\le\sqrt n\), we have
\[
       \Pr(\inf Y\ge v')\le\exp(-c (1-\lambda)v' l^2/n),
                   \qquad 0<v'\le c_0 l^2 .                           \tag{3}
\]
T3 (1) including face diameters and angular counts, its deletion estimate (2) with the absolute log ratio and \(A=1\), and (3) there hold in this grand law. So do T5 (2)–(4) and T6 (1)–(3), with the last \(O(n^{-1/3})\) of T6 (3) enlarged to \(\widetilde O(n^{-1/3})\). In particular
\[
 \boxed{
  K\supset B/2,\qquad \sup Y\le\widetilde O(R),\qquad
  \sqrt n\sup_{o,\,P_o\in\partial G(o)}|P_o-o|\le\widetilde O(1),\qquad
  |M-x|\le\widetilde O(\sqrt n)
 }                                                                      \tag{4}
\]
at the stated probability precision. The tensor tests retain the null-overlap convention of T5. Allocation is centered at the actual x.

Inputs are CELL G167 (1) and §§3–4, M179 §2 outer net, U382 (2), V123 §§1–4 including the mass estimates (10)–(12), H124 §§2–4, and the calculations of T3 §§2–5, T5 §§2–5, T6 §§2–4 with their pinned geometric inputs. These are extensions of those proofs. The nonnegative-charge assertions alone do not control the new weighted exceptional probabilities.

## 2. A coarse bound through the transition

First allow \(0\le\lambda\le2\). We claim
\[
  2n-O(R)\le F(n,-\lambda n)
       \le 2n+n\chi(\lambda)+O(\sqrt n\log n),\qquad
  \chi(\lambda)=
  \begin{cases}0&\lambda\le1,\\(\lambda-1)^2/\lambda&\lambda>1.\end{cases}       \tag{5}
\]
The lower bound follows from U382 at zero charge. Take outer containers with Hausdorff error \(C\epsilon\) and log cardinality \(O(\epsilon^{-1}\log(1/\epsilon))\) for all nonempty compact convex subsets of B, with \(\epsilon=n^{-1/2}\). In the projection proof of M179 §2 there is no inner radius needed for this additive bound. In detail take a \(\sqrt\epsilon\)-net on the sphere of radius 2. For each net point retain the halfspace supporting at its nearest point of K, rounding its normal and offset at mesh \(\epsilon\) with an outward margin \(C\epsilon\). Intersect with B. Given \(y=q+s u\in B\) at distance s from K with nearest point q, use the net point near \(q+T u\) at radius 2, \(T\ge1\). Its projection p is within \(\sqrt\epsilon\) of q by nonexpansion. The scalar product of the unrounded normal (net point minus p) with \(y-p\) is at least \(-2\epsilon+(1-2\sqrt\epsilon)s\), using \(u\cdot(q-p)\ge0\). This gives the additive bound. Volume excess is \(O(\epsilon)\) by enlarging successively by three coordinate segments and integrating their lengths over bounded projections.

For a container of volume fraction p the contribution of the covered lists assigned to it is at most
\[
   \exp(\lambda n(1-p)+O(\sqrt n))\,
          \exp F(\sqrt p\,n,0)
\]
by G167 (1) for the unweighted list in the container. A set of zero volume gives zero for nonempty lists. The empty term \(e^{\lambda n}\) is harmless. By U382, \(F(t,0)\le2t+O(1)\) uniformly for \(t\ge0\), using continuity at bounded t. The maximum of \(\lambda(1-p)+2\sqrt p\) on \([0,1]\) is \(2+\chi(\lambda)\). This proves (5).

Return to \(0\le\lambda\le1\). At the same b the count generating function uses the neighbor \(n'=ne^{s/2}\), hence \(\lambda'=\lambda e^{-s/2}\). For small real s of either sign, (5) gives
\[
        \log E e^{s(M-n)}\le C n s^2+C\sqrt n\log n.
\]
Fixed small s bounds the probability of counts outside \([n/2,2n]\) by \(e^{-c n}\). Taking \(s=\pm n^{-1/4}\) and Jensen gives \(x=n+\widetilde O(n^{3/4})\). No estimate of the charged volume was needed.

## 3. Confinement

For a body H let \(Z_H(z,b)\) denote the sum at activity z against its volume probability, with volume missing relative to H. The ordinary-list identity T3 (8) holds for every real b, by factorial splitting. For \(z-b\ge0\) the test \(\exp(-(z-b)U_j)\) of the ordinary volume fraction decreases, so G167 §4 compares this sum from above by the ball sum. At \(p=\mu(H)\in[1/2,1]\) this gives
\[
 \log\Pr(K\subseteq H)\le
   \lambda n(1-p)+F(\sqrt p\,n,-p\lambda n)-F(n,-\lambda n).
\]
The derivative of the right side in \(\log p\) is
\[
                 x_p-p\lambda n\, E_p U ,
\]
where the subscript refers to the displayed ball neighbor. Here its effective coefficient is \(\lambda\sqrt p\le1\), so §2 gives a lower bound
\(\sqrt p\,n(1-\lambda\sqrt p)-\widetilde O(n^{3/4})\ge c n(1-\lambda)\)
in (1). Integrate from p to 1. For smaller p enlarge H inside B to volume fraction \(1/2\), for example by Minkowski interpolation. This proves the first inequality of (2) throughout, including empty H by the same upper bound. The smooth dent of T3 §5 now gives (3) with the extra factor \(1-\lambda\) in the exponent. The cap net of that section gives \(K\supset(1-l_0)B\) at the required precision, with \(l_0=(\log n)^{C_0}/\sqrt n\). Fix \(C_0\) before the final mesh exponent.

## 4. Local comparisons without changing the mean count

In the chart \(X=(r y,1)/(1+r^2 z')\) of V123, suppose the original list satisfies the shell just obtained. Delete all sites with bases in a prescribed union \(U_0\subset D_4=\{|y|\le4\}\) of its squares. For the retained hull \(K_0\), any hull \(K'\) obtained by reinserting sites over \(U_0\) inside B satisfies
\[
  K_0\supset (1-C(l_0+r^2))B,\qquad
          \mu(K'\setminus K_0)\le C(l_0+r^2)^2 .                       \tag{6}
\]
Indeed a direction at chord distance greater than \(4r+2\sqrt{l_0}\) from the chart axis retains a supporting site of value at least \(1-l_0\), since a deleted site of that support would have direction within \(\sqrt{2l_0}\) of it. For every other direction use such a neighboring support direction at distance \(O(r+\sqrt{l_0})\). Its retained site has radius at least \(1-l_0\) and gives support at least \(1-C(l_0+r^2)\) in the desired direction. This proves inclusion. A point of \(K'\setminus K_0\) is strictly separated from \(K_0\) by a unit normal. It and some reinserted site have scalar products greater than \(1-C(l_0+r^2)\) with that normal. Thus the change is confined to a disk of radius \(O(r+\sqrt{l_0})\) and a shell of thickness \(O(l_0+r^2)\), proving (6).

Use the dyadic frames and scales of T3 §3 with some fixed \(0<\tau<1/20\), tolerance \(\eta=(\log n)^{-B_0}\) as there and \(N=nr^2\). With the final mesh exponent sufficiently large, V123 (2) holds and
\[
          n(l_0+r^2)^2=o(N\eta^4),\qquad
          (\log n)^d+\log n=o(N\eta^3).
\]
The same choice absorbs any fixed polynomial in \(\eta^{-1}\) required for record counts. To use the implication V123 (3)–(4), apply its integrated mass estimates at activity \(w n^2\) per unit volume. At failure of the gain bound (9) there, for each record including \(U_0\) and the rounded integral \(a'_0\), the total unweighted mass of possible deleted lists is at most
\(\exp\{N(c_0a'_0+C\eta^4)\}\), \(c_0=1/(2\pi)\). The shorter list permits insertions in \(U_0\) with unweighted mass at least
\(\exp\{N(c_0a'_0+2\eta^3)\}\). These are V123 (10)–(12), summing all counts for the upper estimate. All completions in the insertion test remain successful.

The original weight is at most \(W_b(K_0)\), while the inserted weight is at least \(W_b(K_0)\exp(-Cn(l_0+r^2)^2)\) by (6). In applying that test retain also the measurable lower inclusion in (6) on \(K_0\), which suffices for its second inequality. With the region recorded, factorials split over its two parts. Thus after integrating the kept lists the failed mass divided by the full grand sum is at most \(\exp(-N\eta^3)\) per record. In particular every completion used on the lower side is integrated at its actual count. One needs no comparison at a shifted count or uniform insertion test for arbitrary exteriors. The simultaneous test argument and deterministic linearization in V123, followed by H124 §§2–4 as in T3 §3, prove the mesh and face bounds. The shell here implies H124 (3).

For the final disk count test with p marked sites, the probability per chart and record is at most \((C n r^2/p)^{2p}\) by the sheared-box integration in T3 §3. Indeed the marked volume bound \((C r^4/p)^p\) uses U382, the site intensities supply \((w n^2)^p/p!\), and the rest integrates to at most the full grand sum since deletion only increases the weight. Choosing \(p=\lceil C' n r^2\rceil\) and covering larger disks proves the count claim. Separated deletions now follow deterministically as in T3 §4 using the absolute log ratio. For close pairs remove one site, count its possible mates on the shorter list and integrate it over an angular cap. The cost is at most \(C z x u^2=O(n^3u^2)\) for chord threshold u, even without the mesh exception.

## 5. Closing the height and allocation estimates

Here are the changes in T5 and T6, including the order of the bootstrap. On adjoining the independent interior Poisson list of intensity \({\bf1}_K\Lambda\), \(\Lambda=w n^2\,dy\), the likelihood relative to the Poisson reference is still T5 (4), with
\[
           \beta=b/z,\qquad c=w(1-\beta)=w+O(1/n)>0 .
\]
Consequently insertion decreases it and all factorial moment bounds in T5 §2 hold. Use the count band of §2 here and the shell and geometry of §§3–4 for the event of T5 §2, enlarging the mesh power for its exception budget. T5 §§3–4 require the count band and these estimates, independently of any sharper estimate for F or x. Specifically the likelihood entropy comparison (6) there subtracts F twice against the same normalizer, leaving the positive factor c. The fourth-site witness bound uses separated deletion, here with no positive loss. Hidden intensity and the physical radial clock are unchanged. This gives T5 (5). The actual list derivative of the log likelihood is still \(1-\beta\) times the geometric derivative. Thus T5 (7)–(9) hold since \(c\tau\) is bounded below for the same mean tensor reason.

In T5 §5 the estimate through (10) uses only those bounds. For \(p_0=\lceil(\log n)^{d+3}\rceil\), \(l=R(\log n)^{-2}\), (3) now gives for the local minimum h
\[
        \|h^2\|_{p_0}\le C\big(p_0 n/((1-\lambda)l^2)\big)^2
                        =\widetilde O(R^2).
\]
The truncation error is negligible since \((1-\lambda)l^4/n\) dominates every fixed logarithmic power. In the energy absorption following T5 (10) this affects only the additive term. The coefficient \(C(\log n)^{-2}\) of the energy comes from \(l^2/R^2\) and the deterministic gradient estimate, independently of (3). The final net and gradient absorption are unchanged since the same minimum is \(\widetilde O(R)\) simultaneously at the net centers. This proves T5 (2)–(3).

We now have \(E Z=\widetilde O(R)\) by radial integration, uniformly on the entire segment from zero to the specified charge. Integrate \(\partial_\lambda F(n,-\lambda n)=E Z\) and use U382 to obtain the F bound in (2). Apply the convex secants of T5 §2 at fixed b with parameters \(ne^{\pm n^{-1/3}}\), using the just-proved estimate for \(L+1\) at the neighbors. This proves the estimate of x.

Finally the radial divergence of T6 (4) retains its signed value, with \(|b|\) in its estimate (5). The derivative for ties on the constant radial continuation is zero and other radial ties are null. At a facet contact the weight is exactly that of the shorter hull. Hence the centered contact and allocation argument of T6 §3 holds with the present x. In T6 §4, \(M/n=1+\widetilde O(n^{-1/3})\) suffices when multiplying \(\sup f=\widetilde O(R)\). The global radial field still costs \(\widetilde O(R)\) in expected charge derivative. This gives the stated T6 bounds and finishes (4).

The cost in (6) is useful even for replacement windows below the angular scale \(\sqrt{l_0}\). A global change of measure by \(e^{\lambda Z}\) would lose far more than the precision of the unweighted geometry tests. Neither the confinement argument nor (3) gives a positive linear bound at \(\lambda=1\). No inverse power integrability at that point is asserted.

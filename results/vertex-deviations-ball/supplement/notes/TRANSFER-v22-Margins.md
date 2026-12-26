# TRANSFER T22 · Inserting a vertex under a volume power and a volume ceiling

26 December 2026. Fix \(d\ge2\) and a compact convex body K with interior. Let \(\mu\) be normalized volume on K. For a list of k sites write H for its hull, \(U=|H|/|K|\), \(\mathcal V\) for all k distinct sites being vertices, and
\[
  I_{k,m}(u)=\int {\bf1}_{\mathcal V,\ U\le u} U^m\,d\mu^k,\qquad
       k\ge d+1,\quad m\ge0\ \text{real},\quad 0<u\le1,\quad N=k+m .
\]
Use \(\mathbb P_{k,m,u}\) for the corresponding normalized law. For integer m this is precisely the vertex-list law conditioned on \(V_N=k,\ U_N\le u\), ordering the vertices by label.

## 1. Uniform bounds

Put \(a=2/(d-1),\ p=1+a,\ l=(3d+2)(2d+3),\ A=2d(2l+1)+1\). There are dimension-only constants such that
\[
 \boxed{
 c u N^{-A}\le \frac{I_{k+1,m}(u)}{I_{k,m}(u)}
       \le C u k^{-a}\exp(C m/k^p) .
 }                                                                    \tag{1}
\]
The lower bound holds with \(k^{-A}\) in place of \(N^{-A}\) for \(0<u\le u_0(d)\). In particular for the intrinsic weights of T21,
\[
                     c k^{-A}\le H_{k+1}^*/H_k^*\le C k^{-a}.          \tag{2}
\]
In coordinates with \(\beta B\subseteq K\subseteq R_0B\) for fixed \(\beta>0,\ R_0<\infty\), put
\[
  \Delta_i=\operatorname{dist}(x_i,\operatorname{conv}\{x_j:j\ne i\}).
\]
Then with constants also allowed to depend on these two radii,
\[
 \boxed{
 \begin{split}
 \mathbb P_{k,m,u}\{\min_i\Delta_i\le s\}&\le C N^{A+1}s/u,\\
 \mathbb P_{k,m,u}\{U\le t\}&\le C(t/(c_0 u))^{N-d}
 \end{split}}                                                         \tag{3}
\]
for all \(s,t\ge0\), some \(0<c_0<1\). In fact the second line is affine invariant. The constants for the lower bound in (1) and for (3) can be bounded effectively for given rational inner and outer bounds. Sharp polynomial exponents are not intended.

We use the exact finite disintegration of T21 §§2–3, and for the upper estimate the deterministic deletion and shell bound T12 §1. The independent-set step below is the small-margin argument of A1-v2-Nests (N6), also in GRID-U1 §3. We give it directly in ordinary volume without any lattice estimate. The key additional steps are comparison relative to a volume maximizer even at very large m, splitting just one exposed vertex strictly inside the original hull, and using the resulting lower ratio to control *every* small margin under the weight. No bound on \(m/k\) is imposed.

## 2. Small volumes and the upper bound

We may first normalize K as in T21. The exact T21 (5)–(7) with the exponent increased by m, without the binomial factor, gives
\[
           I_{k,m}(u)=H_k^*\int_0^u t^{N-d-1}
                              E_{\nu_k^*}\rho_{C,K}(t)\,dt.            \tag{4}
\]
In particular this holds for nonintegral m. The slice density is bounded by a dimensional constant by T21 (8) and **uniformly** bounded below by a positive constant for \(0\le t\le u_0\) for all normalized C, for some \(0<u_0<1\). Indeed in T21 (7) take the first columns in small fixed neighborhoods of \(\lambda e_1,\ldots,\lambda e_{d-1}\), with \(\lambda>0\) sufficiently small compared with the inner radius of K divided by the outer radius of C. Their column volume is bounded below, so small fixed tangential coordinates y, small translation b and t sufficiently small work, including either sign. This proves
\[
    I_{k,m}(u)\asymp_d H_k^* u^{N-d}/(N-d),\qquad 0<u\le u_0 .           \tag{5}
\]
The associated upper bound holds up to one. Using \(\min(u,u_0)\ge u_0u\) in the denominator proves the second line of (3) with \(c_0=u_0\).

For the upper side of (1) let \(j=k+1\) be large. T12 §1 supplies at least \(j/2\) deletions with
\[
         U\le(1+C j^{-p})U_{-i},
\]
whose removed sites must lie, given the remaining list, in an exterior shell of \(\mu\)-mass at most \(C j^{-a}U_{-i}\). The remaining hull is full dimensional off null sets, the remaining list is successful and \(U_{-i}\le u\). Summing those choices and using symmetry bounds the numerator by
\(C j^{-a} u e^{C m/j^p}I_{k,m}(u)\).
For bounded k, the same statement with a larger constant follows as follows. In (4) the numerator is at most \(C H_{k+1}^* u^{N+1-d}/(N+1-d)\), the denominator at least \(c H_k^*(u_0u)^{N-d}/(N-d)\). The finitely many shape ratios are finite and positive, and \(u_0^{-m}\) is absorbed by the exponential in (1).

## 3. A list with nearly maximal volume and robust exposure

First let \(u_0\le u\le1\) and normalize K between the two fixed balls. Put
\[
     b_k=\min\{u,\ \max_{x\in K^k} U(x)\}.
\]
It is bounded below by a positive constant, by the inner ball simplex. A polytope L in K with at most k vertices and fraction exactly \(b_k\) exists by compactness, volume continuity and contraction if needed. It has an inscribed ball of radius bounded below by a fixed constant. More generally, any convex body in the outer ball with volume bounded below has this property. A maximum-volume simplex inside it has volume at least a dimensional constant times that of the body by the barycentric box argument of T21 §2. Its edge matrix has norm bounded above and determinant bounded below, giving the inradius bound by mapping the standard simplex.

We show
\[
                  I_{k,m}(u)\ge (c N^{-3d})^k b_k^m .                 \tag{6}
\]
Take the center of the inner ball of L as temporary origin. Let G be the gauge of L about that origin, so G has fixed positive upper and lower bounds on the sphere and is uniformly Lipschitz by subadditivity. Put \(\delta=c_1/N\) with \(c_1>0\) small. Select a maximal \(\delta\)-separated subset of the directions of vertices of L, then complete to k directions still separated in chord distance by \(\delta\). This is possible, for example by considering a fixed great circle. Any chord ball of radius \(\delta\) cuts out circle length at most \(C\delta\), and \(k\delta\) is small. Use the points
\[
                            y_w=w/(G(w)+\delta)
\]
on the chosen directions w. They have clearance at least \(c\delta\) in L by the Lipschitz bound for G. For a supporting covector \(P_w\) with \(P_w\cdot w=G(w)\) and \(P_w\cdot z\le G(z)\) for all z, the new covector \(P_w+\delta w\) gives value one at \(y_w\) and gap at least
\[
       \frac{\delta |w-w'|^2}{2(G(w')+\delta)}\ge c\delta^3
\]
at every other site. Supporting covectors exist by separation and have bounded norm by the inner ball. This construction is related to the reciprocal-radius perturbation of T4 §5. Here the reference body can be the arbitrary polytope L.

Perturb independently in balls of radius \(c_2\delta^3\) for \(c_2\) small. All sites stay in L, with strict exposure. Their hull is within \(C\delta\) of L in Hausdorff distance, since every vertex of L has a retained direction within \(\delta\), and reciprocal radii are uniformly Lipschitz. Volume changes by at most \(C\delta\). In general, in a bounded box increasing a compact convex set by \(sB\) costs \(O(s)\) in volume for \(0<s\le1\), by adding the coordinate intervals of the enclosing cube one at a time and using Fubini, also for thin sets. Thus the new volume fraction is at least \(b_k(1-C\delta)\). Taking \(c_1\) sufficiently small gives \((1-C\delta)^m\ge c>0\). The k perturbation balls have individual \(\mu\)-mass at least \(cN^{-3d}\), proving (6).
## 4. Paying for an insertion at one exposed vertex

Still assume \(u\ge u_0\). There is probability at least \(1/2\) under \(\mathbb P_{k,m,u}\) to have simultaneously \(U\ge c_3'>0\) and some \(\Delta_i\ge\tau=c_4 N^{-l}\). Here \(c_3',c_4\) are sufficiently small constants independent of k,m. For the volume use (3) already proved. If every margin is at most \(\tau\), for each i choose at most \(d+1\) other sites whose convex hull is within \(\tau\) of \(x_i\) by Carathéodory. Join each i to its witnesses. The undirected graph induced by any q indices has at most \((d+1)q\) edges. Repeatedly keep a vertex of degree at most \(2d+2\) and discard it and its neighbors. This gives an independent subset of size at least \(k/(2d+3)\). Each of the selected sites is outside but within \(\tau\) of the convex hull of all unselected sites. Conditional integration with the latter fixed therefore costs at most \(C\tau\) per selected site by the volume layer bound. We may sum over all subsets and bound the weight of the entire list by \(b_k^m\) before discarding constraints. The exceptional probability by (6) is at most
\[
           (C N^{3d})^k(C\tau)^{k/(2d+3)}\le1/4
\]
after taking \(c_4\) small. This proves the assertion even for \(k=d+1\). In this argument the retained hull need not span.

Fix an index i for which the simultaneous event with that index has probability at least \(1/(2k)\). Relabel i last. Write x for its point and n for a unit vector with
\(n\cdot(x-x_j)\ge\tau\) for the other points, obtained by metric projection. By the volume lower bound there is a ball \(b+r_0 B\subseteq H\) with \(r_0\) fixed positive. Choose a unit vector w perpendicular to n, put \(s=c_5\tau/N\), and replace x by two points near
\[
                  (1-s)x+s b \ \pm\ (s r_0/2)w .
\]
Use independent perturbation balls of radius \(c_6 s\tau\) about these centers. With \(c_5,c_6\) sufficiently small both balls are strictly inside H by convexity and the inner ball. Hence every other old vertex remains exposed by its old strict support. The two new sites are exposed respectively by \(n\pm c_7\tau w\) with \(c_7>0\) sufficiently small. In fact against the retained old sites the loss from tilting is at most \(2R_0c_7\tau\), and that from the displacement is at most \(Cs\). Between the new centers the signed gap is \(c_7\tau s r_0\), which dominates the perturbations by taking \(c_6\) last. Thus all \(k+1\) sites are vertices. The volume fraction \(U'\) satisfies
\[
                       U(1-C s)\le U'\le U\le u
\]
by Hausdorff comparison and \(U\ge c_3'\). In particular \((U')^m\ge c U^m\).

For each fixed tuple of the other \(k-1\) points, the two-site integral defining the numerator of (1) is therefore at least
\(c(s\tau)^{2d} U^m\)
for **each** admissible x. Integrating this pointwise inequality over those x against \(\mu\) counts the same two-site integral with total multiplier at most one. No injectivity of the replacements or measurability of a selection of their centers is required. Integrating the other points yields
\[
               I_{k+1,m}(u)\ge c k^{-1}(\tau^2/N)^{2d} I_{k,m}(u).
\]
This proves the lower side of (1) for \(u\ge u_0\). Apply both sides at \(m=0,\ u=u_0\) and use (5) to obtain (2). For the bounded k in the upper bound of (2) one may just absorb the finitely many fixed ratios. For \(u\le u_0\) apply (5) again with arbitrary m, using \((N-d)/(N+1-d)\ge1/2\), to give the remaining claim of (1).

## 5. All margins

For a fixed i with \(\Delta_i\le s\le1\) write \(U_-\) for the remaining volume fraction. Then \(U_-\le U\le U_-+C_1 s\) by the layer bound. The contribution with \(U\le 2C_1(1+m)s\) has probability at most \(C(1+m)s/u\) by the second line of (3), using \(N-d\ge1\) when the base of its power is below one and the trivial bound otherwise. This event is common to all indices.

On the rest \(U^m\le C U_-^m\), since \(U_-/U\ge1-1/(2(1+m))\). This part is empty for \(k=d+1\), where \(U_-=0\). Otherwise the removed site costs at most \(Cs\) in \(\mu\)-mass conditional on the other sites, by the exterior layer estimate, while the other sites must be successful with \(U_-\le u\). Summing over i gives probability at most
\[
                 C k s I_{k-1,m}(u)/I_{k,m}(u)
                         \le C N^{A+1}s/u
\]
by (1). Larger s are covered by increasing C. This proves (3).

All constants for these lower and margin estimates use finite geometric bounds. To see effectiveness in detail, in the affine normalization use a maximal simplex with edge matrix S. In standard coordinates the box is \([-1,1]^d\), the simplex contains the ball about its centroid of radius \(1/((d+1)\sqrt d)\), and a ball of radius r in that box gives a covariance lower bound \(v r^{d+2}/((d+2)2^d)\) by integration. A centroid distance lower bound is \(v r^{d+1}/2^d\), and \(2\sqrt d\) bounds the diameter. These give explicit inner and outer constants after the linear normalization. In (7) of T21 the upper integration uses bounded coordinate boxes and products of powers \(a_i^{d-i-1}\), and for the lower neighborhoods one can use \(\|Q-\lambda[e_1,\ldots,e_{d-1}]\|\le\lambda/2\), giving singular values at least \(\lambda/2\). The choice of \(\lambda\), the bounds on y,b and \(u_0\) can be decreased successively by factors two to ensure \(|b|+\|A\|C_0\) is less than the inner radius using \(\|A\|\le3\lambda/2+|y|+u_0(2/\lambda)^{d-1}\). For the inradii in §§3–4 use \(|\det S|\ge |L|/2^d,\ \|S\|\le 2R_0\sqrt d\) with L the relevant hull. The layer enlargement costs at most \(2d s(2R_0+2)^{d-1}\). All remaining choices use strict inequalities between elementary positive bounds in a fixed order. The upper side of (1) and the upper side of (2) are unnecessary for effectiveness of (3).

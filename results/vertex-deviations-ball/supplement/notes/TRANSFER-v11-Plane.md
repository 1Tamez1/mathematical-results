# TRANSFER T11 · Planar hulls conditioned on a proportional number of vertices

26 December 2026. We consider the planar question in [J.-F. Marckert and L. Morin, Conjectures 1.20 and 1.21, p. 11](https://arxiv.org/pdf/2510.26330#page=11). Our proof uses the vertex-label separation of TRANSFER T1 §§2–3, which is dimension independent for absolutely continuous sampling. The contact triangles and the chain count have classical antecedents in [I. Bárány, Sylvester's question, §§4–6](https://doi.org/10.1214/aop/1022874826) and [Marckert and Morin, §5.2](https://arxiv.org/pdf/2510.26330#page=47). We integrate all interior sites on the actual polygon. This avoids uniform estimates for triangles with prescribed interior counts. We give the geometric and counting arguments, including the chain formula, below. These references also identify the unweighted case and the affine-length convention. External priority is separate.

## 1. Results

Let K be any compact convex planar set of area one. Draw \(k+m\) independent uniform points in K. Write H for their hull and V for its number of vertices. Take \(k\to\infty\), \(m/k\to\lambda\in(0,\infty)\), at the actual integers. For a nonempty compact convex \(C\subseteq K\), use area \(|C|\) and affine perimeter \(L(C)=\int_{\partial C}\kappa^{1/3}\,ds\) with almost everywhere curvature, zero on thin sets. Define
\[
  \Phi_\lambda(C)=L(C)^3|C|^\lambda,\qquad
  c_\lambda=2-\log4+(1+\lambda)\log(1+\lambda)-\lambda\log\lambda.
\]
There is a unique maximizer \(C_\lambda\). We have
\[
 \boxed{
 \begin{split}
 \lim_{k\to\infty}\frac{\log\Pr(V=k)+2k\log k}{k}
                        &= c_\lambda+\log\Phi_\lambda(C_\lambda),\\
 \Pr(d_H(H,C_\lambda)\ge\delta\mid V=k)&\le e^{-c_\delta k}
                              \qquad(\delta>0,\ k\ \text{large})
 \end{split}}                                                         \tag{1}
\]
with \(c_\delta>0\). In particular this gives the two asserted limits at \(m=\lfloor\lambda k\rfloor\) and removes the single-maximizer hypothesis for positive \(\lambda\).

There is a joint version. At \(V=k\) write \(\pi_k\) for the empirical probability of k unit outer normals, choosing the midpoint of each vertex normal arc. Write \(\nu_m\) for the empirical probability of the m interior sites. Let \(R_C\) be the length measure of \(\partial C\) as a function of outer normal angle \(\theta\), \(r_C\) the density of its absolutely continuous part with respect to \(d\theta\), and
\[
       \omega_C=r_C^{2/3}\,d\theta,\qquad \ell_C={\bf1}_C\,dy .
\]
Use zero \(\omega_C\) on thin bodies. For a probability P and finite positive measure M write \(D(P\Vert M)=\int\log(dP/dM)\,dP\), infinite without absolute continuity. This may be negative for unnormalized M. On the compact product of nonempty convex subsets of K in Hausdorff distance and the weak probability spaces on the circle and K, put
\[
    \mathcal S(C,\pi,\nu)
              =c_\lambda-3D(\pi\Vert\omega_C)-\lambda D(\nu\Vert\ell_C).
\]
For a closed set B and an open set G in this product, putting \(Z=(H,\pi_k,\nu_m)\) on \(V=k\),
\[
 \boxed{
 \begin{split}
 \limsup k^{-1}\log\big(k^{2k}\Pr(V=k,\ Z\in B)\big)&\le\sup_B\mathcal S,\\
 \liminf k^{-1}\log\big(k^{2k}\Pr(V=k,\ Z\in G)\big)&\ge\sup_G\mathcal S .
 \end{split}}                                                         \tag{2}
\]
Use \(\log 0=\sup\emptyset=-\infty\). Thus the conditional good rate function is \(\max\mathcal S-\mathcal S\). The limiting two measures at the optimal hull are \(\omega_{C_\lambda}/L(C_\lambda)\) and \(\ell_{C_\lambda}/|C_\lambda|\). The first measure describes normals, with the position law obtained by putting each normal at its contact point, unique almost everywhere for this measure.

## 2. Angular measure and maximization

Write \(n(\theta)=(\cos\theta,\sin\theta)\) and \(t(\theta)=n'(\theta)\). For support h of C, its circular distribution \(h''+h=R_C\) is a positive finite measure. Indeed for a polygon h is the active linear support between edge normals, with derivative jump at an edge normal equal to the edge length. Uniform convergence of supports under polygon approximation and the mass formula \(\int h\,d\theta\) give the assertion and weak continuity, including segments. The contact position is \(h n+h' t\) at differentiability points of h. Its measure derivative is \(t\,dR_C\), so its variation measure is \(R_C\), filling jumps by straight segments along t. In fact the one-sided derivatives of h are the extreme tangent projections on the supporting face, by taking one-sided maxima of the active linear functions. Hence the contact path with those segments traverses the convex boundary once in positive order, allowing stops at corners. This proves the asserted length interpretation.

For clarity, \(\omega_C\) has mass \(L(C)\) even in the presence of singular length. Parameterize a full-dimensional boundary by arclength and order the normal angles monotonically starting off a jump and a flat side. The increasing angle map \(\Theta(s)\) has derivative \(\kappa(s)\) almost everywhere and pushes length to \(R_C\). Its generalized inverse is cumulative length as a function of angle, up to the origin and jump conventions. At angles where this inverse is differentiable with finite positive derivative \(r_C\) and has a unique contact, the derivative of \(\Theta\) at the corresponding arclength is \(1/r_C\). This follows by sandwiching the arclength between the two one-sided inverse values at neighboring angles, using differentiability at the given angle. The singular part of \(R_C\) is carried on an angular null set whose preimage has \(\Theta'=0\) almost everywhere. Indeed the integral of the derivative of an increasing function over the preimage of any interval is at most that interval's length, and one can cover a null set by intervals of arbitrarily small total length. The remaining exceptional angles where the inverse derivative fails or vanishes are null for the absolutely continuous part. Integrating \((\Theta')^{1/3}\) against length now gives \(\int r_C^{2/3}d\theta\). For segments the support measure is atomic, giving zero as required.

For every continuous nonnegative test w the functional \(C\mapsto\omega_C(w)\) is upper semicontinuous. Subdivide the circle into equal intervals of length d with endpoints not atoms of \(R_C\). By Hölder, for \(C'\to C\),
\[
   \limsup\omega_{C'}(w)\le\sum_i \sup_{I_i}w\,d^{1/3}R_C(I_i)^{2/3}.
\]
As \(d\downarrow0\) the right side tends to \(\omega_C(w)\). Indeed the piecewise averages \(R_C(I_i)/d\) tend almost everywhere to \(r_C\) by measure differentiation, also on the indicated varying intervals by comparison with centered intervals. Their \(2/3\) powers are uniformly integrable by the total mass bound. For smooth approximation, rotate-average C with a smooth nonnegative circular approximate identity, then add a small disk. The support measure is the corresponding convolution plus a positive constant times angle measure, giving smooth support with strictly positive radius. The \(2/3\) powers converge in \(L^1\) by the same reasoning, taking standard kernels bounded by a constant divided by their support radius. One may first contract toward an interior point of K, then smooth within the clearance, to approximate any C by such bodies strictly inside K with \(\omega\) converging in variation. Area measures converge in variation by boundary nullity and Hausdorff convergence, also at thin sets.

Now \(L\) is concave under Minkowski combinations by linearity of the support measure and concavity of the \(2/3\) power. Area to the half power is concave by Brunn–Minkowski, with equality for positive areas only for homothetic bodies. One quick planar verification uses
\[
                 |C|=\tfrac12\int(h^2-(h')^2)\,d\theta .
\]
This follows from the smooth boundary area integral and approximation as above, since convolution converges in the first Sobolev norm. The quadratic form has a single positive mode, the constants, zero first harmonics and negative higher modes by Fourier expansion. On positive area supports the constant mode is positive. For two vectors \((a,x),(b,y)\) in the positive cone of \(a^2-\|x\|^2\), their bilinear pairing is at least \(ab-\|x\|\|y\|\ge\sqrt{(a^2-\|x\|^2)(b^2-\|y\|^2)}\) by squaring. Equality forces \(x/a=y/b\), giving the stated equality case modulo translations.

A maximizer exists by compactness and upper semicontinuity and the maximum is positive by a disk. Two maximizers would have equal areas, since the Minkowski midpoint improves the geometric mean strictly when the areas differ. The same argument forces equality in the area inequality, so the two are translates. If distinct, their convex hull is one plus a nontrivial segment, increasing area strictly by slicing along that segment. Its affine perimeter is unchanged by the atomic support measure of the segment. This contradicts optimality inside K. This argument uses \(\lambda>0\).

## 3. Contact triangles

Fix a cyclic angular subdivision of equal step \(d<\pi/2\), and a polygon P with unique support points \(p_i\) at its nodes. These points need not be distinct. For successive nodes take the triangle formed by \(p_i,p_{i+1}\) and the intersection of their supporting lines. Put its area equal to \(a_i\), zero for repeated points. The edge vectors between the two contacts in positive order have directions in the cone spanned by \(t_i,t_{i+1}\), where \(t_i=t(\theta_i)\). In this basis
\[
   p_{i+1}-p_i=A_i t_i+B_i t_{i+1},\quad
   A_i=\int_{I_i}\frac{\sin(\theta_{i+1}-\theta)}{\sin d}\,dR_P,\quad
   B_i=\int_{I_i}\frac{\sin(\theta-\theta_i)}{\sin d}\,dR_P .
\]
The tangent intersection is \(p_i+A_i t_i\), hence
\[
          a_i=\tfrac12 A_i B_i\sin d
                  \le \tfrac14\tan(d/2)\,R_P(I_i)^2 .                  \tag{3}
\]
Indeed \(A_i+B_i\le R_P(I_i)/\cos(d/2)\). The same identities hold for a smooth strictly convex C, for which \(a_i=r_C(\theta_i)^2d^3(1+o(1))/8\) uniformly as \(d\downarrow0\).

For prescribed distinct contacts the Lebesgue volume of j labelled intermediate sites forming the chain in this triangle is
\[
                         \frac{(2a_i)^j}{j!(j+1)!}.                  \tag{4}
\]
Pass to coordinates where the contacts are \((0,0),(1,1)\) and tangent intersection \((1,0)\), with physical Jacobian \(2a_i\). For each ordering the j internal sites correspond to \(j+1\) positive increments in each coordinate, totaling one in each, with strictly increasing slopes. In either coordinate the Jacobian for the first j increments is one and their simplex volume is \(1/j!\). Under the independent simplex measures the pairs are exchangeable and slopes tie with probability zero. The specified slope order therefore has fraction \(1/(j+1)!\). Increasing slopes put each interior site below the diagonal and give exactly the chain. Multiply by \(j!\) label orders to obtain (4). For repeated contacts allow zero intermediate sites only, and use unit volume at j zero.

For a circumscribed tangent polygon to a smooth positively curved C the triangles have disjoint interiors and lie outside the contact polygon. Concatenating chains of (4) and retaining all contact points gives a convex polygon. In fact the tangent directions increase throughout the circuit with every successive turn strictly between zero and \(\pi\) off null sets, using \(2d<\pi\) at a contact. Equivalently projection onto the normal to each edge increases then decreases on the appropriate arcs, proving support. Removing the artificial contacts preserves extremality of every sampled site. Only the first and last site in each chain can have a chosen normal outside its interval after removal.

## 4. Local upper estimate

Separate vertex labels as in T1. For a fixed choice of k labels integrate over k-site convex lists with hull P, and integrate the remaining m iid sites over \(P^m\) with the required restrictions. Multiply by \(\binom{k+m}k\), whose log divided by k tends to \((1+\lambda)\log(1+\lambda)-\lambda\log\lambda\). Equalities on edges have probability zero.

Fix a target \((C,\pi,\nu)\). For continuous tests f on the circle and g on K, restrict to a shrinking neighborhood of the target and use the weights
\[
    \exp\left(\sum_{\rm vertices} f(\theta)+
                         \sum_{\rm interiors} g(y)\right)
\]
paying \(-\pi(f)-\lambda\nu(g)\) in the limiting log divided by k. The interior factor is at most \((\int_{(C+\varepsilon\mathbb B)\cap K}e^g\,dy)^m\) when the Hausdorff error is at most \(\varepsilon\). Its limiting upper contribution as the neighborhood shrinks is \(\lambda\log\ell_C(e^g)\), with the usual infinite convention.

Choose subdivision nodes off the atoms of \(R_C\). The random polygon has unique contacts there almost surely. With M fixed intervals, choose their distinct contact labels and repetitions in at most \(k^M\) ways. Their number j satisfies \(1\le j\le M\). Integrate their coordinates over K with total volume at most one for each choice. All other vertices are on successive chains, with their chosen normals inside the corresponding intervals. If the counts are \(k_i\), \(\sum k_i=k-j\), the remaining weighted integral is bounded by the supremum over admissible contacts of
\[
       e^{M\|f\|_\infty}(k-j)!
                 \prod_i\frac{(2a_i e^{\sup_{I_i}f})^{k_i}}
                                     {(k_i!)^2(k_i+1)!}.              \tag{5}
\]
This uses the multinomial allocation and (4). In (3) the masses \(R_P(I_i)\) are uniformly within \(o(1)\) of \(R_C(I_i)\) as the neighborhood shrinks by weak continuity at the chosen nodes. Thus each \(a_i\) can be bounded by \(a_i^+=\tfrac14\tan(d/2)(R_C(I_i)+\varepsilon')^2\) for any \(\varepsilon'>0\) by restricting sufficiently.

Stirling's formula with a total \(O_M(\log(k+1))\) log error, including the polynomially many count vectors and labels and the bounded j, gives for the vertex integral after multiplying by \(k^{2k}\) a log upper bound per k of
\[
           2+3\log\sum_i (2a_i^+)^{1/3}\exp(\sup_{I_i} f/3)+o(1).
\]
Indeed maximizing \(\sum p_i(\log w_i-3\log p_i)\) on a simplex yields \(3\log\sum w_i^{1/3}\). Take the k limit first, then shrink the neighborhood, send \(\varepsilon'\) to zero and send the mesh to zero. By §2 and (3) the sum tends to \(4^{-1/3}\omega_C(e^{f/3})\). Thus the local upper bound is
\[
 c_\lambda+3\log\omega_C(e^{f/3})-\pi(f)
              +\lambda(\log\ell_C(e^g)-\nu(g)).
\]
Taking the infimum gives \(\mathcal S\) by the entropy variational formula for finite measures. This formula follows by Jensen in one direction, and approximation of the truncated log density by continuous bounded functions in first moment of both measures in the other. On a singular part take increasingly large tests there, approximated similarly. Zero reference gives the infinite cost directly. The same formula and §2 show upper semicontinuity of \(\mathcal S\). A finite subcover of each closed set now gives the first line of (2).

## 5. Lower estimate

First take smooth strictly positively curved C strictly inside K, a continuous strictly positive probability density h relative to \(\omega_C\) for \(\pi\), and any \(\nu\) with finite entropy relative to \(\ell_C\). Fix a product neighborhood of \((C,\pi,\nu)\) in G. Use the triangles of §3 with fine fixed subdivision, taking positive counts \(k_i\) summing to k and \(k_i/k\to p_i=\pi(I_i)>0\). For all large k every triangle is used. As the mesh is made fine the outer tangent polygon fits in K, each triangle has diameter tending uniformly to zero, and every resulting hull approaches C uniformly in the lists. Indeed there is a site near each contact, and the contacts sample the boundary densely. The normal measures approach \(\pi\) in the same order of limits by the last assertion of §3 and the specified proportions.

The vertex integral is bounded below by
\[
                    k!\prod_i\frac{(2a_i)^{k_i}}
                                      {(k_i!)^2(k_i+1)!} .             \tag{6}
\]
All label allocations here are disjoint up to null sets. The scaled log contribution after multiplying by \(k^{2k}\), first taking k large, is \(2+\sum p_i\log(2a_i/p_i^3)\). As \(d\downarrow0\), \(2a_i=\omega_C(I_i)^3(1+o(1))/4\) uniformly by smooth positivity. Therefore this contribution tends to \(2-\log4-3D(\pi\Vert\omega_C)\).

For the m interior labels fix a slightly shrunken homothet \(C'\) about an interior point, contained in every resulting hull for sufficiently small mesh by support comparison. Normalize the restriction of \(\nu\) to \(C'\), obtaining \(\nu'\). As the shrinkage tends to zero this tends to \(\nu\) in variation, and \(D(\nu'\Vert\ell_{C'})\to D(\nu\Vert\ell_C)\) by integrability of the log density under \(\nu\). Under \(m\) independent draws from \(\nu'\), the empirical measure is in the required neighborhood with probability tending to one. The average log density against \(\ell_{C'}\) is at most its expectation plus any fixed positive error with the same probability by the law of large numbers. Changing measure gives the interior log lower bound per k of \(-\lambda D(\nu'\Vert\ell_{C'})\) after removing this error. Choose the shrinkage first, then the mesh. Combining with (6) and the vertex label choice proves the lower estimate at these targets.

Finally for any target of finite cost one can approximate each density relative to \(\omega_C,\ell_C\) by bounded continuous strictly positive densities with convergence of entropy and of the measures. Clip the density between \(1/L,L\), normalize, then use continuous approximation in first moment at fixed L with the same clipping. Integrability of the positive entropy part and boundedness of the negative part justify the limit. Keeping the continuous functions fixed, approximate C by the smooth inner approximations of §2 and normalize against their measures. The two reference measures converge in variation, and the two entropies therefore converge at each fixed approximation of the densities. Openness of G permits this procedure inside G. This proves (2).

For each C the maximizing probabilities are the normalized reference measures whenever both masses are positive, by the entropy inequality. Compactness, uniqueness in §2 and the closed-set upper estimate give (1) and exponential concentration of the two empirical laws at the stated pair. The asserted weak position limit follows as well. Any subsequential joint limit of normals and vertex positions lies on the contact relation of the limiting body by convergence of supports. Its angular marginal gives no mass to the at most countable directions with positive-length supporting face. Thus the joint limit is the graph measure of the unique contact almost everywhere.

For the disk of area one \(L^3=8\pi^2\), and its rotation symmetry and uniqueness force the optimal body to be the disk itself, in agreement with the all-vertices coefficient \(2e^2\pi^2\) before the combinatorial factor. For a polygon the affine perimeter is zero, so using the containing polygon itself as the optimizing hull would fail even when \(\lambda\) is positive and large. No relative error for the planar point probability is claimed in (1).

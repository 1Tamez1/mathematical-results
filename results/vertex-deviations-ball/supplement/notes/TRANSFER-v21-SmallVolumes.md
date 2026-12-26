# TRANSFER T21 · Vertex counts and random ellipsoids under small hull volume

26 December 2026. Take \(N\ge d+1\) independent uniform volume sites in a compact convex body K with interior in fixed dimension \(d\ge2\). Denote the hull by H, the vertex count by V and the volume fraction by \(U=|H|/|K|\). Put \(B=B^d_2,\ v=|B|\). Use affine coordinates with \(|K|=v\), centroid zero and scalar covariance. In particular \(cB\subset K\subset C_0 B\) for dimensional constants, as recalled below. Define
\[
 j_K=\max\{|\det A|: b+A B\subseteq K\},\qquad
 p=\frac{d+1}{d-1},\qquad
 D_2=2\pi^2 e^2,\quad D_d=c_d(d v^{2/(d+1)})^p\quad(d\ge3)
\]
with labelled \(c_d\) in CELL F15. Write \(r=(D_d e^{1-p}N)^{1/p}\).

## 1. Statements

There are explicitly specified positive numbers \(H_k^*\) and probability laws \(\nu_k^*\), depending only on \(k\ge d+1\) and d, defined in (5) below. They reduce in dimension three to CELL I180 (6). Put
\[
     Z_N=\sum_{k=d+1}^N\binom Nk H_k^*,\qquad
     \pi_N(k)=\binom Nk H_k^*/Z_N .
\]
Let \(\rho_K(u)\) be the density of \(|\det A|\) under unnormalized Lebesgue measure \(dA\,db\) on all real matrix and translation pairs fitting \(b+A B\subseteq K\), in the continuous version (7). It is bounded, strictly positive on \(0\le u<j_K\), and \(\rho_K(u)\ge c(j_K-u)^D\) there with \(D=d^2+d-1\).

Uniformly over K, \(0<u<j_K\) and \(d+1\le k\le N\), for some dimensional \(\eta>0\),
\[
 \boxed{
 \begin{split}
 \Pr(V=k,\ U\le u)
  &=\binom Nk H_k^*\frac{u^{N-d}}{N-d}
      \big[\rho_K(u)+O_d(k^{-\eta})\big],\\
 f_{N,k}(u)&=\binom Nk H_k^*\, u^{N-d-1}
      \big[\rho_K(u)+O_d(k^{-\eta})\big],\\
 \Pr(U\le u)&=Z_N\frac{u^{N-d}}{N-d}
      \big[\rho_K(u)+O_d(r^{-\eta})\big].
 \end{split}}                                                       \tag{1}
\]
Here \(f_{N,k}\) is the continuous density of the joint event with \(V=k\) in the U coordinate. The absolute bracket bounds extend to \(0<u<1\). With the same summed bracket the density of U is \(Z_N u^{N-d-1}[\rho_K(u)+O_d(r^{-\eta})]\).

More strongly, given \(U\le u\), the joint law of
* V and the standardized anchored vertex data Y of §2,
* the excess \(W=(N-d)\log(u/U)\), and
* the placement coordinates \(\xi\) of §3, retaining the determinant sign and omitting only the unsigned last perpendicular component,

has total variation distance at most
\[
                 \min\{1,C_d r^{-\eta}/\rho_K(u)\}                     \tag{2}
\]
from the following product. Draw \(k\sim\pi_N\), then \(Y\sim\nu_k^*\). Independently take a rate-one exponential W and an independent \(\xi\) with the normalized slice law (7) for B at u. The analogous joint approximation given \(V=k,\ U\le u\) fixes k and has \(k^{-\eta}\) in place of \(r^{-\eta}\). For conditioning by density at \(U=u\), omit W and use the same bounds wherever the conditioning density is positive. Use the versions of §4. In particular these estimates are relative or tend to zero on every range \(0<u\le j_K-\epsilon\) with \(\epsilon>0\) fixed, as the relevant count scale diverges. No lower cutoff in u is required. The bounds also allow a sufficiently slow power approach to \(j_K\).

For fixed K, if \(0<u=u_N\to u_0<j_K\), the hull under \(U\le u\) converges in law in Hausdorff distance to
\[
                       b+A(u_0,\xi) B,                               \tag{3}
\]
where the complementary placement coordinates, including b, have the slice law for B at \(u_0\). At zero this is a random ellipsoid of rank \(d-1\). The excess is asymptotically independent. Freezing the **whole** matrix at determinant magnitude u in (2) would have total variation distance one.

For some \(\gamma>0\) depending only on d,
\[
 \boxed{
 \begin{split}
 \log H_k^*&=k\log(D_d/k^{p-1})+O_d(k^{1-\gamma}),\\
 \log Z_N&=p r+O_d(r^{1-\gamma}),\\
 \log\Pr(U\le u)&=(N-d)\log u+p r+O_d(r^{1-\gamma})
                               \qquad(0<u\le j_K-r^{-\eta/(2D)}).
 \end{split}}                                                        \tag{4}
\]
On that last range \(V/r\), under \(U\le u\) or conditioned by density at u, satisfies a large deviation principle of speed r and good rate \(p(1-x+x\log x)\) for \(x\ge0\), \(0\log0=0\), and infinite rate for negative x. In particular \(V/r\to1\) in probability, uniformly even over varying bodies and arbitrarily small positive thresholds. These estimates specify a finite reference law for relative errors. The last line of (4) alone gives logarithmic precision.

Use CELL G167 (7), I180 §§2–4 as the three-dimensional precursor, F15 (F16) and A18 (A19) for \(d\ge3\), B16 (B17) at \(d=2\), and the elementary planar chain volume and triangle geometry from TRANSFER T11 §3. The angular argument below gives a quantitative bound for the plane without applying a positive-ratio limit at ratio zero. The thin-volume conditioning of ordinary lists and the count law require summing over the actual number of vertices. A comparison of inverse moments at a small positive exponent would leave the large exponent N in that step uncontrolled.
## 2. Affine coordinates

Use the maximal-simplex coordinates of I180 in dimension d. Order the k vertices by their original labels. Choose the unique simplex of largest volume among their \((d+1)\)-subsets, placing its entries first in increasing label order, and leave the other entries in label order. Ties and rank deficiencies are null by the determinant polynomial tests, since distinct subsets give different squared determinant polynomials. Write
\[
  Y=(0,e_1,\ldots,e_d,y_{d+2},\ldots,y_k),\qquad L=\operatorname{conv}Y .
\]
Let \(\mathcal D_k\) require all k entries to be distinct vertices, and the indicated simplex to be strictly largest. Let \(dY\) denote product Lebesgue measure on the free entries, with the empty product of mass one. Write \(m_L,\Sigma_L\) for the centroid and covariance of uniform volume in L and put
\[
 \begin{split}
 T&=(|L|/v)^{1/d}\Sigma_L^{1/2}/(\det\Sigma_L)^{1/(2d)},\qquad
 C=T^{-1}(L-m_L),\\
 H_k^*&=v^{-k}\binom{k}{d+1}\int_{\mathcal D_k}(v/|L|)^{k-1}\,dY,\qquad
 d\nu_k^*(Y)=\frac{v^{-k}\binom{k}{d+1}}{H_k^*}
                     {\bf1}_{\mathcal D_k}(v/|L|)^{k-1}\,dY .
 \end{split}                                                         \tag{5}
\]
The shape C has volume v, centroid zero and scalar covariance. Throughout the domain \(cB\subset C\subset C_0 B\). Indeed all barycentric coordinates with respect to the simplex have absolute value at most one by replacing an anchor. Thus L lies in a fixed box and contains a fixed simplex. Its covariance eigenvalues have a positive lower bound by integrating squared distances from planes over the simplex, and its centroid has a positive distance from every supporting plane by the analogous first-power integral. This proves the bounds after the normalization. The argument works for arbitrary K using a maximal inscribed simplex, since centroid, volume and scalar covariance fix the position up to an orthogonal map. In particular K itself has the uniform bounds stipulated in §1.

For the physical coordinates \(c'+S Y_i\), the absolute Jacobian is \(|\det S|^{k-d-1}\), since the first sites give the translation and d columns with unit Jacobian. Put \(A=S T,\ b=c'+S m_L\). For fixed Y this gives \(dS\,dc'=(\det T)^{-d}\,dA\,db\) and \(|H|/v=|\det A|\). Summing over the anchor labels therefore gives \(H_k^*d\nu_k^*\,|\det A|^{k-d-1}dA\,db\) for the successful k-site product volume divided by \(v^k\), on the indicated coordinates, with arbitrary body constraints inserted via H. This is valid for site lists in all of \(\mathbb R^d\), by restriction to bounded sets and nonnegative integration. In (5) finiteness follows from the fixed box and simplex, positivity by perturbing distinct spherical sites in an open ball and using the change of variables.

Now separate the k vertex labels in the original sample, as in G167 (7). The other \(N-k\) sites integrate exactly to \((|H|/v)^{N-k}\) since K is convex. Conditional on the hull and the labels of its vertices these interior sites are independent and uniform in H. We obtain the unnormalized joint law at \(V=k\),
\[
 \binom Nk H_k^*\,d\nu_k^*(Y)\,{\bf1}_{b+A C\subset K}
                     |\det A|^{N-d-1}\,dA\,db .                       \tag{6}
\]
The data Y omit the original labels. Keeping the two subsets of indices adds only their uniform choices at the prescribed sizes.

## 3. Uniform control of the placement slices

Write the first \(d-1\) columns as a full-rank matrix Q, with column volume \(\Delta=(\det Q^\top Q)^{1/2}\). The excluded set is null. Use the orthonormal frame \(P_Q\) obtained by Gram–Schmidt on these columns, and write \(e_Q\) for the positively oriented perpendicular unit vector. For \(t\ge0\), \(\xi=(Q,y,b,\varsigma)\) with \(y\in\mathbb R^{d-1},\ \varsigma=\pm1\), set
\[
 \begin{split}
 A(t,\xi)&=[Q,\ P_Q y+\varsigma t e_Q/\Delta],\\
 G_{C,K}(t,\xi)&=\Delta^{-1}{\bf1}_{b+A(t,\xi)C\subseteq K},\\
 \rho_{C,K}(t)&=\int G_{C,K}(t,\xi)\,d\xi,\qquad
 \rho_K(t)=\rho_{B,K}(t).
 \end{split}                                                         \tag{7}
\]
Use Lebesgue measure and counting measure on the two signs, retaining both copies at zero. The slice law of §1 is \(G_{B,K}(u,\xi)d\xi/\rho_K(u)\). In (6) one has \(dA\,db=\Delta^{-1}\,dt\,d\xi\) at \(t=|\det A|>0\). Each fitting pair has \(\|A\|+|b|\le C_d\) by the inner ball in C and the outer one in K. In particular all \((Q,y,b)\) are in a fixed bounded box on the support. We prove uniformly for these normalized bodies and \(s,t\in[0,1]\)
\[
 \begin{split}
 \int G_{C,K}(t,\xi)\,d\xi&\le C_d,\\
 \int |G_{C,K}(t,\xi)-G_{C',K}(s,\xi)|\,d\xi
   &\le C_d\left[d_H(C,C')+h\log(2/h)\right],\qquad h=|s-t| ,
 \end{split}                                                         \tag{8}
\]
where the second term is zero at \(h=0\).

For the first line integrate in Q by resolving each column i into coordinates along the preceding span and a perpendicular vector of length \(a_i\), using ordinary polar coordinates on the latter. The volume factor is \(\prod_{i=1}^{d-1} a_i^{d-i}\) and \(\Delta=\prod a_i\). All lengths are bounded, so division by \(\Delta\) is integrable. For the second line consider the two convex sets of feasible b at fixed \(Q,y,\varsigma\). If at least one is nonempty, the corresponding A is bounded. Consequently the two images before translation have Hausdorff distance at most
\(\tau=C_d(d_H(C,C')+h/\Delta)\), by changing first the body at the bounded matrix and then the matrix. Every b whose closed \(\tau\)-ball lies in the first feasible set belongs to the second, and conversely. In any convex set F in a fixed ball the volume lost by this erosion is \(O_d(\min(1,\tau))\). In fact if all \(b\pm\sqrt d\,\tau e_i\) belong to F then their convex hull contains the ball. For each displacement the lost volume is \(O_d(\tau)\) by slicing F along that coordinate. The same bound holds for the symmetric difference, including empty sets. Integrate with \(1/\Delta\). The extra term requires bounding the integral of
\[
      \prod_{i=1}^{d-1}a_i^{d-i-1}
                           \min(1,h/\textstyle\prod_i a_i).
\]
On \(a_{d-1}\le h\) it costs \(O_d(h)\). Else use the second argument of the minimum. Only \(a_{d-1}\) carries a reciprocal power and contributes the logarithm in (8).

For the lower bound on \(\rho_K(u)\) take a maximizing placement \((A_0,b_0)\), which exists by compactness, with determinant magnitude \(j_K\ge c^d\). Its singular values have uniform positive lower and finite upper bounds. Choose \(s^d=(1+u/j_K)/2\). Use \(b=s b_0\), the first columns of \(s A_0\) and the last column of \(A_0\) multiplied by \(u/(j_K s^{d-1})\le s\). This has determinant magnitude u and its translated ellipsoid lies in \(sK\), with clearance at least \(c(1-s)\ge c'(j_K-u)\). In a fixed neighborhood of these Q the quantity \(\Delta\) stays bounded away from zero and all frame maps have uniformly bounded derivatives. Keeping the corresponding sign, also at zero, change \((Q,y,b)\) within radius \(c''(j_K-u)\). With sufficiently small \(c''\) the placements still fit, by the Lipschitz bound in these coordinates. Their D-dimensional volume gives the claimed lower bound. Conversely there are no fitting nonsingular placements of B above \(j_K\). Continuity from (8) gives the density including at all interior thresholds.
## 4. Separating volume and shape

We will prove in §§5–6 that the first line of (4) holds, and, for some \(\eta_0>0\),
\[
                  E_{\nu_k^*}d_H(C,B)\le C_d k^{-\eta_0}.              \tag{9}
\]
In (6) insert (7). The density in t at \(V=k\) is
\(\binom Nk H_k^* t^{N-d-1} E_{\nu_k^*}\rho_{C,K}(t)\), continuous by (8), and the corresponding unnormalized density in \(Y,\xi\) uses \(d\nu_k^* G_{C,K}(t,\xi)d\xi\) in place of the expectation. This defines the versions used for exact conditioning. On \(0<t\le u\) make the substitution \(t=u e^{-w/(N-d)}\). Then
\[
 t^{N-d-1}|dt|=\frac{u^{N-d}}{N-d}\,e^{-w}dw .
\]
Under \(d\nu_k^*\,d\xi\, e^{-w}dw\) on \(w\ge0\), replacing \(G_{C,K}(t,\xi)\) by \(G_{B,K}(u,\xi)\) costs in \(L^1\) at most \(C_d(k^{-\eta_0}+N^{-1/2})\). Indeed use (8)–(9), \(h\le w/(N-d)\) and \(h\log(2/h)\le C\sqrt h\). At the single threshold t=u the same comparison holds without W. This proves both single-count estimates of (1). Normalizing costs at most the unnormalized \(L^1\) error divided by \(\rho_K(u)\) in TV, by adding and subtracting the first measure normalized by the second mass.

For the summed estimates apply the same comparison first under \(k\sim\pi_N\). As shown in §7 the probability of \(k<r/2\) there is exponentially small in r. The averaged error is thus \(O_d(r^{-\eta})\) for \(0<\eta\le\min(1/2,\eta_0)\), proving the rest of (1) and (2).

To verify (3), the reference law of \(\xi\) converges in TV by (8), including when \(u_0=0\). Under that law \(\Delta>0\) almost surely. Under the product in (2), \(d_H(C,B)\to0\) in probability by (9) and the count estimate. Reconstruct the physical hull as \(b+A(u e^{-W/(N-d)},\xi)C\). In the product law this converges in distribution to (3) jointly with the independent exponential, by first replacing \(\xi\) by its limiting law and using continuity at each full-rank Q. The TV error transfers the statement. In contrast, the actual t is strictly below u almost surely under inequality conditioning. A full placement with t frozen at u gives a disjoint event.
## 5. The intrinsic estimate in dimensions at least three

Let \(P_k(E)\) denote the all-vertex probability for k iid uniform sites in a convex body E. In every dimension, (6) at \(N=k,\ K=B\) implies \(P_k(B)\le C_d H_k^*\) since fitting pairs are bounded and \(0\le|\det A|\le1\). There is also a useful reverse test for any measurable restriction \(\mathcal R\) on Y. Let \(\mathcal M_k(\mathcal R)\) be the product volume divided by \(v^k\) of successful k-lists in the full space with those data and
\[
                        \|A-I\|+|b|\le1/k .
\]
Then
\[
     \mathcal M_k(\mathcal R)\ \ge\ c_d' k^{-(d^2+d)}H_k^*
                                                   \nu_k^*(\mathcal R), \tag{10}
\]
by the Jacobian of §2 and the uniform lower bound on \(|\det A|^{k-d-1}\) in that neighborhood. Every physical hull P in this test has \(d_H(P,C)\le C_d/k\). In particular all these lists are in a fixed bounded set.

For \(d\ge3\), CELL F15 (F16) and A18 (A19) imply
\[
 \begin{split}
 \log P_k(B)&=k\log(D_d/k^{p-1})+O_d(k^{1-\gamma_0}),\\
 \log P_k(E)&\le k\log(D_d/k^{p-1})+C_d k^{1-\gamma_0}
                 -c_d' k(d_{\rm BM}(E,B)-1)^{(d+1)/2},               \tag{11}
 \end{split}
\]
uniformly for compact convex E with interior and some \(\gamma_0>0\). Indeed the enclosed affine area divided by \(d v^{2/(d+1)}|E|^{1/p}\) equals one at the ball, and one minus that quotient dominates a constant times the indicated power of Banach–Mazur excess. We use the convention allowing translations with minimum distance one.

Take \(a=k^{-1/(2d)}\). Record the cubes of a fixed grid of side a meeting the normalized C. There are at most \(\exp(C_d a^{-d})\) records by boundedness. For each record take E the closed convex hull of those cubes enlarged by a ball of radius \(C_d/k\). For any contributing C, \(C\subseteq E\subseteq C+C_d' aB\), and E contains every corresponding physical hull in (10). Thus \(|E|/v=1+O_d(a)\), and the record contribution to \(\mathcal M_k\) is at most \((|E|/v)^k P_k(E)\). Using (11), summing and paying the polynomial loss of (10) gives the upper estimate on \(H_k^*\) in (4) with some \(\gamma>0\). The ball test gives the other direction.

For the exceptional records use
\[
       d_H(C,B)\le C_d\{a+d_{\rm BM}(E,B)-1\}.                         \tag{12}
\]
Here is the detail, as in I180 §4. If the excess is less than a small t, sandwich E between an ellipsoid and a translated \(1+t\) dilate. By containment and bounded axes the two are within \(C_dt\) in Hausdorff distance, comparing opposite support functions to bound the shift. The inner ellipsoid has symmetric difference from C of volume \(O_d(a+t)\), since both it and C are in E and have volume within \(O_d(a+t)\) of \(|E|\). Consequently the centroid and covariance differ by \(O_d(a+t)\) by integration on the common bounded box. Scalar covariance of C, its uniform inner bound and the volume now force the ellipsoid to have center \(O_d(a+t)\) and all radii \(1+O_d(a+t)\), since covariance eigenvalues are proportional to squared radii. Let t decrease to the excess. For large excess boundedness suffices.

Choose \(\eta_0>0\) so small that \(\eta_0(d+1)/2<\min(1/(2d),\gamma_0,1/2)\). On records meeting \(d_H(C,B)\ge k^{-\eta_0}\), (12) gives excess at least \(c_d' k^{-\eta_0}\) for large k. By (10)–(11) after summation and division by the ball lower bound,
\[
  \nu_k^*\{d_H(C,B)\ge k^{-\eta_0}\}\le
                    \exp(-c_d' k^{1-\eta_0(d+1)/2}).
\]
This proves (9).

## 6. The planar estimate

In dimension two use (10) directly. Partition the normal circle into \(M=\lceil k^{1/2}\rceil\) arcs of length \(h=2\pi/M\), taking k large. Work off the null sets of nonunique supporting vertices at the nodes. Let P be a physical polygon in (10) and \(R_i\) its edge-length mass in the ith normal arc. For the contact triangles of successive supporting vertices, of areas \(a_i\), TRANSFER T11 §3 (3) gives
\[
             \sum_i(2a_i)^{1/3}\le
           4^{-1/3}(1+O(h^2))\sum_i h^{1/3} R_i^{2/3}.
\]
Repeated contacts have zero area. These are cyclic arcs with one-sided endpoint conventions. Write \(s_i\) for the value of the support function \(h_P\) at the left endpoint. It is uniformly positive and \(h_P\) uniformly Lipschitz for these P. Hölder gives
\[
 \left(\sum_i h^{1/3}R_i^{2/3}\right)^3
 \le\left(\sum_i s_i R_i\right)^2\sum_i h s_i^{-2}
 =8|P|^2|P^\circ|+O(h).
\]
Indeed \(\sum_i s_i R_i=2|P|+O(h)\) by the edge triangle formula and bounded perimeter, and the other sum equals \(2|P^\circ|+O(h)\) by polar integration. A bounded convex polygon has bounded perimeter here, for example by summing the variations of the two coordinates around it. Both areas differ by \(O(1/k)\) from those for C by the support bounds in (10). Since \(|C|=\pi\), CELL B16 (B17) at centroid zero with scalar inertia shows
\[
             \left(\sum_i(2a_i)^{1/3}\right)^3
             \le 2\pi^3\big[1-c d_H(C,B)^2+O(h)\big].                \tag{13}
\]
We may decrease c so the bracket has a uniform positive lower bound.

To count, fix the j distinct contact labels and their assignment to the nodes, at most \(k^M\) choices, and integrate their positions in the fixed bounded region. For \(l=k-j\) and fixed counts \(k_i\) of intervening vertices, \(\sum k_i=l\), T11 §3 (4) gives the upper volume
\[
             l!\prod_i\frac{(2a_i)^{k_i}}{(k_i!)^2(k_i+1)!}
                \le \frac{(\sum_i(2a_i)^{1/3})^{3l}}{(l!)^2}.
\]
The bound uses the multinomial identity. It drops constraints between triangles but uses the contact positions of one polygon. More explicitly, for any restriction on the data, if there is an admissible polygon with those contacts, the left side uses only the contacts and hence the right side is bounded by (13) for **that** polygon. If there is none the actual integral is zero. This also handles a restriction \(d_H(C,B)\ge z\). There are at most \((k+1)^M\) count vectors. After division by \(\pi^k\) and Stirling, \(0\le k-l\le M\) gives
\[
  \log\mathcal M_k\{d_H(C,B)\ge z\}
       \le k\log(D_2/k^2)-c' k z^2+O(\sqrt k\log k)                   \tag{14}
\]
for z in the bounded attainable range.

For the lower bound on \(P_k(B)\), take a centered circle of radius \(\cos(h/2)\) with supports at the M nodes. Its contact triangles have equal area a with \(2a=h^3(1+O(h^2))/4\) and lie in B, since the tangent intersections have radius one. Allocate \(k_i=k/M+O(1)>0\) sites to each, with total k. By the chain construction of T11 §3, joining the chains and removing all contacts gives convex position. Label allocations have disjoint interiors. Thus
\[
         P_k(B)\ge \pi^{-k} k!\prod_i
                     \frac{(2a)^{k_i}}{(k_i!)^2(k_i+1)!}.
\]
Its logarithm is at least \(k\log(D_2/k^2)-O(\sqrt k\log k)\) by Stirling, since \((2a)M^3=2\pi^3(1+O(h^2))\). This and (10),(14) prove the first line of (4), and give (9) with any fixed \(0<\eta_0<1/4\) by using \(z=k^{-\eta_0}\).
## 7. Count selection

By Stirling and (4) for \(H_k^*\), with \(w_N(k)=\binom Nk H_k^*\),
\[
 \log w_N(k)\le p k(1-\log(k/r))+O_d(k^{1-\gamma}+\log(k+1))
\]
for all \(d+1\le k\le N\), using \(\binom Nk\le N^k/k!\). For \(k\le C r\) this is an equality with an additional \(O_C(k^2/N)\) error by the falling product. Since \(p>1\), this is \(O_{C,d}(r^{1-\gamma})\) upon decreasing \(\gamma\). The function \(x(1-\log x)\), extended by zero at x=0, has its strict maximum one at x=1 and tends to minus infinity at infinity. The upper bound for \(k>C r\) is at most \(-c k\log(k/r)\) for sufficiently large C. Taking an integer nearest r for the lower bound and summing gives (4) for \(Z_N\) and an exponentially small \(\pi_N\) tail below \(r/2\), as used in §4.

For \(u\le j_K-r^{-\eta/(2D)}\) we have \(\rho_K(u)\ge c r^{-\eta/2}\). Thus the summed bracket of (1) is comparable to \(\rho_K(u)\) and has logarithm \(O_d(\log r)\) in absolute value. This proves the last line of (4). For the large deviation upper bound on a closed set, use the uniformly bounded individual brackets and this lower bound on the denominator, then the weight estimates on compact intervals and the upper tail outside. The number of terms has log \(O_d(\log r)\). For an open set and any positive x in it, take an integer nearest \(r x\). Its single bracket is also comparable to \(\rho_K(u)\). The weight lower bound at this count gives exponent at least \(-p(1-x+x\log x)\) after normalization by \(Z_N\) and division of the logarithm by r. Taking the supremum also gives the lower bound if the set contains zero, by right continuity. This proves the principle for both kinds of conditioning. In particular we used pointwise comparison on the chosen counts, since a polynomial total variation error by itself would not imply this principle.

At \(k=d+1\) the shape domain is a single point and (6) is the simplex determinant formula. For \(N=k\) there is no interior factor. The bracket in (1) may be uninformative for fixed k and at or above \(j_K\). A body may have feasible nonequivalent shapes above its maximum inscribed ellipsoid fraction. No assertion of a universal relative law there is made.

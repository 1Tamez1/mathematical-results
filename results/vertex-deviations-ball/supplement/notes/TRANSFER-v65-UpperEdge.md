# TRANSFER T65 · Matching the two upper count scales in the solid ball

26 December 2026. A prescribed-count patch construction places convex lists in a thin strip and ensures coverage of every direction. This gives a uniform log estimate up to the all-vertex count, identifies the linear term in the upper end of the count rate and gives the compressed-volume law for a list conditioned on convex position.

## 1. Statements

Fix \(d\ge2,\ m=d-1,\ p=1+2/m\). Let \(v=|B|\) for the unit Euclidean ball B, \(\sigma=dv\). Let \(P_k\) be the probability that k iid uniform volume sites in B are all vertices. Write \(Q_k\) for the law given this event, U for their hull volume fraction and
\[
  D_2=2\pi^2 e^2,\qquad
  D_d=c_d\,\sigma^p/v\quad(d\ge3),\qquad R_0=-1-\log D_d .
\]
Here \(c_d\) has the labelled convention of CELL-N1 (N2). These are the constants of T21 since \(p-1=2p/(d+1)\).

There are \(C,\gamma>0\) depending only on d, with \(0<\gamma<1\). Uniformly for large integer k and real \(M\ge0\), with \(s=M/k^p\), one has
\[
 \begin{split}
 \log P_k&=k\log(D_d/k^{p-1})+O(k^{1-\gamma}),\\
 M\Delta_k
    &\le -\log E_{Q_k} e^{-M(1-U)}
     \le -\log E_{Q_k} U^M
     \le Ck\big(k^{-\gamma}+s^\gamma+s\big),
 \end{split}                                                           \tag{1}
\]
where \(\Delta_k\) is the smallest missing fraction at k sites.

Use \(V\) for the hull vertex count from N independent uniform volume sites or Poisson input of mean N and the same position law. In the first case take integer \(N\ge k,\ M=N-k,\ B_{N,k}=\binom Nk\). In the second take \(N>0,\ M=N,\ B_{N,k}=N^k/k!\). For \(s\le1\),
\[
 \boxed{\quad
   \log\Pr(V=k)=\log B_{N,k}+k\log(D_d/k^{p-1})
                   +O_d\big(k(k^{-\gamma}+s^\gamma)\big).
 \quad}                                                               \tag{2}
\]
For \(s=o(1)\), \(\Pr(V\ge k)/\Pr(V=k)=1+O_d(s)\). In particular (2) retains the full linear term for every \(k\gg N^{1/p}\), even where the ratio \(N/k\) diverges. Its error can be large on the scale of the volume correction itself.

For \(T=N^{1/p}\) let I be the rate at speed T for \(V/T\) in T60 and use
\(R(x)=I(x)/x-p\log x,\ H(y)=\sup_{x>0}(R(x)-y/x^p)\).
Then
\[
 \begin{split}
       R_\infty&=R_0,\\
       a_- x^{-p}\ \le\ R(x)-R_0&\ \le\ C x^{-p\gamma}\qquad(x\ge1)
 \end{split}                                                           \tag{3}
\]
with \(a_-=\lim k^{p-1}\Delta_k>0\) from T61. For all fixed \(s>0\),
\[
 \boxed{\quad
  \lim_{k\to\infty} -\frac1k\log E_{Q_k} U^{s k^p}
   =\lim_{k\to\infty} -\frac1k\log E_{Q_k} e^{-s k^p(1-U)}
   = R(s^{-1/p})-R_0 .
 \quad}                                                               \tag{4}
\]
The two limits are locally uniform for \(0\le s<\infty\), taking value zero at 0. In particular this is a single function for both transforms. The limiting function is strictly increasing and strictly concave on \(s>0\), with derivative \(a(s^{-1/p})\) in T60 notation.

Finally \(Y_k=k^{p-1}(1-U)\) under \(Q_k\) has a large deviation principle at speed k on the compactified interval \([0,+\infty]\), with good rate
\[
         \mathcal H(y)=H(y)-R_0\quad(y<+\infty),\qquad
         \mathcal H(+\infty)=0 .                                      \tag{5}
\]
On compact subsets of \(y>a_-\) with finite y, a specified version of its density has logarithm \(-k\mathcal H(y)+o(k)\) uniformly. There is no density estimate at the lower endpoint, and (5) allows zero rate at finite y. In particular \(\mathcal H(y)\to0\) as \(y\to+\infty\), with \(\mathcal H(y)\le C y^{-\gamma/(1-\gamma)}\) for large y.

Use CELL-N1 (N2), T12 (1)–(2) and (5), T21 (4),(6)–(8) and §6, T59 (4), T60 (1)–(6) and its density convention, T61 (3)–(4). The estimates in (2) are logarithmic. No relative formula for the individual probability or precise adjacent-count equivalent follows here.

## 2. A thin occupied cover

The lower bound we need is uniform in
\[
 H_0\le L\le k^{1/(2m)},\qquad h=L k^{-1/m}.
\]
In this section \(H_0\) is a sufficiently large dimensional constant. We will prove for some \(\delta>0\)
\[
 \Pr\big(\text{all k vertices and } U\ge 1-C h^2\big)
        \ge (D_d/k^{p-1})^k \exp(-C k L^{-\delta}) .                   \tag{6}
\]
The probability on the left uses the unconditioned k-list.

First take \(d\ge3\). Partition the sphere by radial projection of the \(2d\) faces of the cube \([-1,1]^d\). Partition each face further into cubes of common side between \(\sqrt h/2\) and \(\sqrt h\). For each resulting spherical block let e be the image of its center. Use orthogonal projection onto \(e^\perp\), with an orthonormal frame. Keep the open cubes of an h-grid whose closures are contained in the interior of this projected block. Call their inverse images on the sphere the tiles. Boundary assignments on the original blocks do not affect these open sets. If n tiles are kept, then
\[
       n h^m=\sigma(1+O(\sqrt h)),
 \quad\text{and every direction is within }C h\text{ of a tile center}. \tag{7}
\]
Indeed, radial projection on each cube face and its inverse are uniformly Lipschitz, as are orthogonal projection and its inverse on the indicated blocks of diameter \(O(\sqrt h)\). The latter projection has spherical area factor \(1+O(h)\), given by the cosine of the angle to e. The omitted projected area per block lies in a boundary strip of width \(O(h)\), of relative volume \(O(\sqrt h)\) by pulling back to the original face cube. From any point of that cube one can move \(O(h)\) toward its interior to get distance at least \(C_1 h\) from the boundary, with \(C_1\) a chosen large constant. The projected point has a grid cube with closure in the interior by the inverse Lipschitz bound, using continuity also at grid edges. This proves both estimates. Distances between directions here and below are Euclidean chord distances.

Write \(c\) for the direction corresponding to the projected tile center. Let \(R_e:\mathbb R^m\to e^\perp\) be the block frame and \(R_c\) its image under the rotation of smallest angle sending e to c in their plane, using the identity if they coincide. Thus \(\|R_c-R_e\|=O(\sqrt h)\). Define
\[
       \xi=L^{-1/2},\qquad h'=(1-A\xi)h ,
\]
where A is a sufficiently large constant, and then choose \(H_0\) so \(A\xi<1/2\). We have \(h\le L^{-1}\), hence \(\sqrt h\le\xi\).

Assign each tile a count j equal to the floor or ceiling of \(k/n\), with sum k. Thus \(j\asymp L^m\) and \(j\xi^m\gg L^{m/2}\). In every tile take the labelled patch of CELL-N1 (N2), with coordinates \(y\in(-1/2,1/2)^m\), \(|z-|y|^2/2|<\xi^2\) and a strict lower support of slope w satisfying \(|w-y|<\xi\) at each site. Place a site by the affine rule
\[
       X=\big(1-(h')^2(z+2\xi^2)\big)c+h'R_c y .
\]
This has absolute Jacobian \((h')^{m+2}\). The site satisfies
\[
       1-C h^2\xi^2\le |X|\le1 .
\]
In fact the square of its norm is \(1-2(h')^2(z+2\xi^2-|y|^2/2)+O(h^4)\). The term in parentheses is between \(\xi^2\) and \(3\xi^2\), and \(h^2\le\xi^4\).

The normal \(b=c+h'R_c w\) exposes X strictly among its own tile by the lower support. Moreover
\[
   0\le |b|-b\cdot X
       \le (h')^2\big(z+2\xi^2-|y|^2/2+|w-y|^2/2\big)\le C h^2\xi^2 .
\]
Every site of the unit ball with dot product at least \(b\cdot X\) has direction within \(C h\xi\) of \(b/|b|\), as follows by dividing the positive dot product by its radius. These directions, including that of X, lie in the same open tile. Indeed their projections, relative to the projected center in the e frame, are \(h' y+O(h\xi)\), by \(\|R_c-R_e\|=O(\sqrt h)\), \(|w-y|<\xi\) and normalization of b. All implied constants can be fixed independently of A for \(h/2\le h'\le h\). Taking A larger than twice the coordinate error constant puts the directions strictly inside the grid cube. The directions are in the hemisphere of e, where the inverse projection is unique. This proves strict exposure across the entire list and shows that each site direction identifies its own tile. As every tile is occupied, (7) gives support at least \(1-C h^2\) in every direction. The list therefore contains this concentric ball in its hull, giving the asserted volume bound after changing C.
Write \(V_j(\xi)\) for the patch volume. Label assignments to tiles are disjoint, and the support slopes introduce no multiplicity. By (N2) their combined probability is at least
\[
 \begin{split}
 \frac{k!}{v^k}(h')^{(m+2)k}
           \prod_{\rm tiles}\frac{V_j(\xi)}{j!}
   &\ge\frac{k!}{v^k}(h')^{(m+2)k}
           \prod_{\rm tiles}\left(\frac{e c_d}{j^p}\right)^j
                            \exp(-C k L^{-m\theta/2}) ,
 \end{split}
\]
where \(\theta>0\) is the exponent in (N2). Here \(j/(k/n)=1+O(L^{-m})\) and \(n(h')^m=\sigma(1+O(\xi))\). Inserting \(k!\ge(k/e)^k\) proves (6) with \(\delta=\min(1/2,m\theta/2)\).

In dimension two take \(n=\lceil k/L\rceil\) arcs of angular length \(r=2\pi/n\), with j per arc rounded the same way. Use the triangles at consecutive contacts of the circle of radius \(\cos(r/2)\) with supports normal to the arc endpoints, as at the end of T21 §6. The tangent intersections have radius one. All sites in a triangle have projection on its middle radius at least \(\cos^2(r/2)\). With every triangle occupied, the deficit is \(O(r^2)=O(h^2)\). Denoting triangle area by a, the unconditioned probability is at least
\[
             \pi^{-k} k!\prod_{\rm arcs}
                     \frac{(2a)^j}{(j!)^2(j+1)!},\qquad
             2a=r^3(1+O(r^2))/4 .
\]
This construction uses strict convex chains and no labels for the artificial contacts, exactly as in T21. Stirling and \(j=(k/n)(1+O(1/L))\) give logarithm at least
\(k\log(2\pi^2 e^2/k^2)-O(k(r^2+\log(2L)/L))\). This proves (6) with \(\delta=1/2\) in the plane.

## 3. Exact masses and the volume weights

For the unweighted upper bound, T21 (6) with \(N=k,\ K=B\) has placement integral at most C, by the uniform upper bound for the slice integral (7) there and \(0\le|\det A|\le1\). Hence \(P_k\le C H_k^*\) with \(H_k^*\) from T21 (4). This proves the first line of (1) with (6) at \(L=k^{1/(2m)}\), possibly decreasing \(\gamma\). For any admissible L the same argument gives the stronger bound
\[
        Q_k(U\ge1-C h^2)\ge
                     \exp(-C k(L^{-\delta}+k^{-\gamma_0}))
\]
where \(\gamma_0>0\) is the exponent of the upper estimate from T21. On this event \(-\log U\le C' h^2\) for large k. Thus for \(s=M/k^p\),
\[
         -k^{-1}\log E_{Q_k} U^M
                 \le C\big(L^{-\delta}+k^{-\gamma_0}+s L^2\big).
\]
Choose \(L=\min(k^{1/(2m)},s^{-1/(2+\delta)})\), with the second argument infinite at zero. If this gives \(L<H_0\), use \(H_0\) instead, since then s is bounded below. This proves the last bound of (1) for \(\gamma\le\min(\gamma_0,\delta/(2m),\delta/(2+\delta))\). The deterministic inequalities \(U\le 1-\Delta_k\) and \(\log U\le -(1-U)\) give the rest.

The exact unweighted vertex-list integral factors into \(B_{N,k}P_k\) times the corresponding normalized volume transform, by label separation in T12 and the Poisson formula T59 (4). This gives (2). For iid input the tail comparison is T12 (2). For Poisson input repeat T12 §2 with the weight \(e^{-N(1-U)}\). On a deletion from T12 (5), \(U-U_{-i}\le C j^{-p}\) and the insertion region has probability at most \(C j^{1-p} U_{-i}\le Cj^{1-p}\). Averaging over the at least \(j/2\) admissible deletions and applying the factorial ratio \(N/j\) gives
\[
       \frac{\Pr(V=j)}{\Pr(V=j-1)}
                  \le C N j^{-p}\exp(CNj^{-p})\qquad(j\ge j_0).
\]
It is uniform for all \(j>k\) when summing the geometric bound for small s. This also covers a Poisson mean smaller than k.

## 4. Joining the rate and recovering the volume law

Fix \(s>0\) and take Poisson \(N=s k^p\), so \(x=k/T=s^{-1/p}\). By T60 (5) at zero,
\[
 -k^{-1}\log\Pr(V=k)\longrightarrow I(x)/x=-\log s+R(x).
\]
On the other hand Stirling and (1) give
\(k^{-1}\log((N^k/k!)P_k)=\log s-R_0+o(1)\).
This proves (4) for the exponential transform. To transfer to powers one can use the iid law with \(N=k+\lfloor sk^p\rfloor\) or \(k+\lceil sk^p\rceil\). Both have \(k/T\to x\) and
\[
        k^{-1}\log\bigg(\binom Nk P_k\bigg)=\log s-R_0+o(1)
\]
since \(k/N\to0\). The squeeze by monotonicity gives the same limit for real powers. Applying (1) with \(s\le1\) and T61 (3) proves (3), including the exact limit at infinity. Continuity of the limiting function, now including zero, and monotonicity of the finite transforms give uniform convergence on compact s intervals by a finite partition. Differentiating the limit on \(s>0\) by T60 (6) gives \(a(s^{-1/p})\), strictly positive and strictly decreasing by T60 (1).

For the density in (5), take Poisson mean \(N=k^p\), so \(T=k\). For the density version \(f_{N,k}\) of T60, the measure identity of T59 (4) gives the version
\[
   \frac{d Q_k(Y_k\in dy)}{dy}
      =\frac{k!}{N^k P_k}e^{ky} f_{N,k}(y)\qquad(0<y<k^{p-1}).
\]
Since \(J(1,y)=y+H(y)\), T60 (4) proves the stated local estimate. The endpoints have no atoms for \(k\ge d+1\).

By the definition of H,
\[
       \mathcal H(y)=\sup_{s>0}
                   \{R(s^{-1/p})-R_0-sy\},\qquad y<\infty .
\]
It is nonnegative, lower semicontinuous and decreasing in the weak sense. It tends to zero at infinity with the claimed bound. Indeed for \(s\ge1\) concavity and value zero at zero bound \(R(s^{-1/p})-R_0\) by \(C s\). For \(0<s\le1\) maximize \(Cs^\gamma-sy\) using (3). At \(a_-\) the right limit is the value there, possibly infinite, by lower semicontinuity and monotonicity. Below that level the rate is infinite by T60. This proves goodness on the compactified space.

A closed set containing \(+\infty\) has the trivial upper bound. Any nonempty closed set excluding it has a finite maximum y. The exponential Markov bound on \(Y_k\le y\) with any \(s>0\) and (4) gives the upper bound \(-\mathcal H(y)\), as needed. For the lower bound on open sets use small intervals at finite \(y>a_-\) with the uniform density estimate. These suffice by continuity there, the right limit at \(a_-\), and the limit at infinity. This completes the proof of (5).

The distinction between the two sample types in (2) matters when the count is proportional. For example \(N=k\) in the iid model has no volume penalty and the upper tail is exactly the point probability. The Poisson model with the same mean retains an exponential volume transform. Replacing the iid label factor by the Poisson one throughout would even change the leading linear term at this endpoint.

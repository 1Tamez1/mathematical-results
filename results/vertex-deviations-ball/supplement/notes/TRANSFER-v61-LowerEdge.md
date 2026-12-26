# TRANSFER T61 · The lower edge and volume-optimal vertex configurations

26 December 2026. The coefficient at the small-count end of the ball rate is the constant for best volume approximation by inscribed polytopes. We give bounds at finite sample sizes that continue down to arbitrarily slowly growing counts. A simultaneous perturbation of many directions pays only a first-order fraction of the volume approximation error.

## 1. Statements

Fix \(d\ge2,\ m=d-1,\ p=1+2/m,\ T=N^{1/p}\). Use the solid unit ball B with volume probability \(\mu_B\) and denote by \(\Delta_j\) the least missing fraction \(1-\mu_B(K)\) for a hull K of at most j sites in B. Let \(V,U\) be vertex count and hull probability volume for N iid positions or Poisson input of mean N and common law \(\mu_B\). Use \(U=V=0\) on the empty sample. Define
\[
 q_j=\Pr(V=j),\qquad A_j=N/j^p,\qquad
 B_j=\begin{cases}
     (N-j)\log(1-\Delta_j)&\text{for iid input},\\
     -N\Delta_j&\text{for Poisson input}.
 \end{cases}
\]
Uniformly for \(j_0(d)\le j\le T\),
\[
 \boxed{\quad
       \log q_j=B_j+O_d(j\log(e A_j)),\qquad
       \log\Pr(V\le j)=B_j+O_d(j\log(e A_j)).
 \quad}                                                               \tag{1}
\]
Moreover for \(v\ge0\), in the same range,
\[
   \Pr(1-U\ge\Delta_j+v\mid V=j)
                     \le\exp(C_d j\log(eA_j)-c_d N v)                 \tag{2}
\]
and the same bound holds given \(V\le j\).

With I and \(a_-\) of T51 and T60,
\[
 \boxed{\begin{split}
     \lim_{j\to\infty} j^{p-1}\Delta_j &=a_-,\\
     I(x)&=a_- x^{1-p}+O_d(x\log(e/x))\qquad(x\downarrow0).
 \end{split}}                                                         \tag{3}
\]
In particular \(a_-=2\pi^2/3\) for the disk and \(a_-=\sqrt3\,\pi\) for the three-ball. Thus for \(j\to\infty,\ j=o(T)\),
\[
       \log\Pr(V=j)\sim\log\Pr(V\le j)\sim -a_- N/j^{p-1}.
\]
Under either event \(j^{p-1}(1-U)\to a_-\) in probability with all fixed positive moments.

The best inscribed approximation problem has a classical literature. See for example [Glasauer and Gruber, Asymptotic estimates for best and stepwise approximation of convex bodies III](https://www.tha.de/~glasauer/publ/glasgrub.pdf#page=1) for background. The identification with the vertex-count rate is our purpose. We prove the required geometric estimates here, using the three-dimensional Fejes Tóth upper bound from T32 (4). Further inputs are CELL G167 (7), T12 (3), T51 (4) and T60 (1). No prefactor is inferred from (1).

## 2. Simultaneous perturbation

Write \(\ell=j^{-1/m}\), so \(\ell^2=j^{1-p}\). In this section constants may depend on d and on any fixed bound in a volume assumption. Compactness gives a volume maximizer. For \(j\ge d+1\) every selected point in a maximizer is an extreme point on the sphere. Indeed a redundant point can be moved outside the hull to gain volume, and an interior vertex can be extended along the ray from an interior hull point to that vertex while strictly increasing volume. Cover the sphere by j directions of covering radius at most \(C\ell\) by successive farthest-point selection and packing. Their hull contains \((1-C'\ell^2)B\) by its support function. Conversely small spherical caps of chord radius \(c\ell\) about j directions leave at least half the sphere uncovered. On those remaining directions the support after adjoining zero is at most \(1-c'\ell^2\). Polar integration gives
\[
                            c\ell^2\le\Delta_j\le C\ell^2.              \tag{4}
\]

Here is the simultaneous perturbation estimate. Let K be the hull of j nonzero sites \(r_i u_i\) with unit directions \(u_i\), radii \(0<r_i\le1\), and missing fraction \(\delta_K\le C_0\ell^2\). Suppose a polytope L inside B has for every i a site \(r_i' u_i'\) satisfying
\[
       |u_i'-u_i|\le \gamma\ell,\qquad
       r_i'\ge r_i-\gamma^2\ell^2,\qquad 0<\gamma\le 1 .
\]
The same site of L may serve many indices. For all sufficiently large j,
\[
                          \delta_L\le\delta_K+C\gamma\ell^2 .          \tag{5}
\]
Indeed \(h_K\ge3/4\) for large j since otherwise a fixed volume cap is missed, using \(h_K\) for the support function. If \(r_i u_i\) realizes the support at n, then \(n\cdot u_i\ge3/4\). The corresponding direction \(u_i'\) has positive dot product with n for large j. Comparing the support and using \(|n-u_i|\le\sqrt{2(1-h_K(n))}\) gives
\[
             h_K(n)-h_L(n)
               \le C\gamma\ell\sqrt{1-h_K(n)}+C\gamma^2\ell^2
\]
from the identity \(1-n\cdot u=|n-u|^2/2\). It follows that \(L\supset B/2\). For the positive part of the left side one may replace \(1-h_K\) by \(1-h_L\) on the right.

Let \(r_L(w)\) be the radial function in a unit direction w. Almost every ray strikes a facet with outward normal n. There \(n\cdot w=h_L(n)/r_L(w)\ge1/2\), so
\[
                    (r_K(w)-r_L(w))_+
                                \le 2(h_K(n)-h_L(n))_+ .
\]
A facet F corresponds to spherical area at most \(2^d |F|\), where \(|F|\) is its \((d-1)\)-area, by the radial projection Jacobian \(h_L(n)/|x|^d\). Also
\[
      \sum_F |F|(1-h_L(n_F))
                      = |\partial L|-d|L|\le d |B|\delta_L .
\]
The identity follows by summing pyramid volumes. For the upper bound on area, project to the orthogonal complement of a unit direction v. The projected volume equals \(\sum_F |F||v\cdot n_F|/2\) by counting the two sides over almost every ray parallel to v. It is at most the projection volume of B. Integrate in v, using the same two-sided projection formula on the sphere, to obtain \(|\partial L|\le|\partial B|=d|B|\).

Integrating the radial bound with Cauchy–Schwarz, and using radii at most one, now gives
\[
                 \delta_L-\delta_K\le
                    C\gamma\ell\sqrt{\delta_L}+C\gamma^2\ell^2 .
\]
First this bounds \(\sqrt{\delta_L}\le C'\ell\) by the quadratic formula. Reinsert this to prove (5). This estimate uses spherical averages, so it remains valid even when the worst empty cap has a larger height than a constant times \(\ell^2\).
## 3. Realizing a large volume with positive mass

For any small \(0<\gamma\le\gamma_0(d)\) select a maximal \(\gamma\ell\)-separated subset of an optimal j-point configuration on the sphere and then complete to j directions preserving that separation. This is possible since fewer than j caps of that radius cannot cover the sphere. Every original direction has a retained direction within \(\gamma\ell\). Around the new directions take disjoint boxes of angular chord radius \(\gamma\ell/10\) and radial thickness \(c_0\gamma^2\ell^2\) adjacent to the sphere. Every choice of one site per box is in convex position. Indeed each site is uniquely maximal in its own radial direction by angular separation, taking \(c_0\) sufficiently small. Estimate (5) with \(2\gamma\) gives missing fraction at most \(\Delta_j+C\gamma\ell^2\) for the chosen hull. Each box has probability content at least
\[
                               c\gamma^{m+2} j^{-p}.
\]

Put \(\gamma=\gamma_0/A_j\). With \(U_j\) the volume fraction of a candidate j-list, label separation in CELL G167 (7) gives
\[
   q_j=\binom Nj E[{\bf1}_{\rm convex}U_j^{N-j}]
     \quad\text{or}\quad
   q_j=\frac{N^j}{j!}E[{\bf1}_{\rm convex}e^{-N(1-U_j)}]                \tag{6}
\]
in the iid or Poisson cases respectively, the second by summing the first identity. These expectations concern j ordinary iid points. Integrate over the \(j!\) assignments to the boxes. The shared content bound gives a contribution to the logarithm from the volume weight at least \(B_j-C N\gamma\ell^2\ge B_j-C' j\), since the volume is bounded below by \(1/2\) for large j. For iid input \((N)_j\ge(N/e)^j\) by the geometric mean of the largest j factors of \(N!\). With the box sizes this proves
\[
                            \log q_j\ge B_j-Cj\log(e A_j).
\]

Conversely T12 (3) at the all-vertex count i gives convex position probability at most \((C/i^{p-1})^i\). Use (6) at \(1\le i\le j\) and \(\Delta_i\ge\Delta_j\). When also requiring \(1-U\ge\Delta_j+v\), the volume factor is at most \(\exp(B_j-cNv)\) for \(0\le v\le1-\Delta_j\), since \(N-j\ge N/2\) for all large j here. Lower dimensional cases with zero volume are included, and the empty Poisson case has mass \(e^{-N}\). The remaining logarithmic cost is at most \(i\log(CN/i^p)\le C'j\log(e A_j)\) by maximizing \(s\log(1/s)\) for \(s=i/j\). Summing at most \(j+1\) bounds proves the two upper estimates of (1) at \(v=0\). Division by the single mass lower bound proves (2). For larger v the event is impossible.

## 4. The variational constant

Fix \(0<x\le1\) and in the Poisson estimate take \(N=(j/x)^p\), so \(T=j/x\). Use T51 (4) and (1) above. This gives
\[
     \limsup_{j\to\infty}
       |j^{p-1}\Delta_j-x^{p-1}I(x)|
                                      \le C x^p\log(e/x).
\]
Since \(x^{p-1}I(x)\to a_-\) by T60 (1), let x decrease to zero to prove the first line of (3). Substitute that limit back into the display at fixed x to give the second line. Thus the small-count coefficient and the deterministic volume approximation constant agree.

For \(j\to\infty,\ j=o(T)\) the error in (1) divided by \(N\ell^2\) is \(O(\log(e A_j)/A_j)=o(1)\). Also \(B_j=-(1+o(1))N\Delta_j\) in both models, proving the log equivalent. For (2) substitute \(v=w\ell^2\); the bound is \(\exp(Cj\log(eA_j)-c w j A_j)\). Every fixed positive w then gives exponential decay, uniformly integrable with every fixed polynomial weight above any positive w. Since \(1-U\ge\Delta_j\) under either conditioning, this proves the convergence of the rescaled deficits including all fixed positive moments.

## 5. Values in dimensions two and three

For \(d=2\) the optimum area is \((j/2)\sin(2\pi/j)\). Indeed the optimizer has vertices on the circle and contains the origin for large j by (4). The successive angular gaps are at most \(\pi\), so sum the triangle areas and use concavity of sine. Equality is attained by equal gaps. Taylor expansion gives the stated \(a_-\).

For \(d=3\) the T32 (4) upper bound for **unnormalized** volume is \(2(j-2)\varphi(1/(j-2))\), where
\[
       \varphi(e)=
          \frac{\sin(\pi e)}{12\cos^3(\pi(1-e)/3)}
                   =\frac{2\pi}{3}e
                               \left(1-\sqrt3\,\pi e+O(e^2)\right).
\]
Dividing by \(4\pi/3\) gives \(\liminf j\Delta_j\ge\sqrt3\,\pi\).

We give details of a matching inscribed construction because the normalization is relevant to probabilities. Partition the sphere into finitely many patches by radial projection of small squares on the faces of \([-1,1]^3\). Take their maximum diameter at most \(\epsilon\), with \(\epsilon>0\) fixed small. On each patch choose a central direction as pole and parameterize by orthogonal projection to the tangent coordinate plane, so the upper surface is \((x,\sqrt{1-|x|^2})\) in that frame. The planar domains have piecewise smooth boundary and \(|x|\le C\epsilon\). The surface Jacobian is \(1+O(\epsilon^2)\) and the negative Hessian of the height function lies between the identity and \((1+C\epsilon^2)\) times the identity in quadratic form. The constants here are absolute.

In each domain take the vertices of a planar equilateral triangular grid of side l lying inside it, lifting them to the sphere. Keep every whole triangle in the domain. The uncovered planar strips have area \(O_\epsilon(l)\) in total. The number of grid vertices selected is at most
\[
          \frac{8\pi}{\sqrt3\,l^2}+O_\epsilon(1/l)
\]
because each fundamental parallelogram has area \(\sqrt3 l^2/2\), the total planar area is at most \(4\pi\), and boundary cells are within \(O(l)\) of the boundaries. Counting boundary cells here and below follows by covering each fixed finite-length boundary by \(O_\epsilon(1/l)\) disks of radius \(O(l)\). Insert \(O_\epsilon(1/l)\) additional sphere points covering all omitted strips at distance \(O(l)\), for instance by lifting a boundary net. The resulting sphere directions cover the whole sphere with chord radius \(C l\), since the graph maps are uniformly Lipschitz. Their hull contains \((1-C' l^2)B\) by support comparison.

Above any point x of a retained planar triangle the hull contains the point with height given by affine interpolation of the three spherical heights. The vertical segment from that point down to height zero is also in the hull, since the base point at height zero is in the contained ball. The missing region near the curved graph thus has vertical thickness bounded by the interpolation error. To localize the integral, divide the outer shell \(B\setminus (1-C'l^2)B\) according to its radial direction patch. Its projection into the corresponding planar coordinates lies in the original domain enlarged by \(O(l^2)\) at the boundary, and in these coordinates the shell has vertical thickness \(O(l^2)\) on the positive side. This follows by subtraction of the two sphere heights at the same x, where \(|x|\le C\epsilon+O(l^2)\). Hence the omitted strips, including possible enlargement outside the domains, contribute only \(O_\epsilon(l^3)\) in volume.

For each whole triangle the graph interpolation error is at most \(1+C\epsilon^2\) times the interpolation error of \(-|x|^2/2\), by the Hessian bound and concavity of the difference with the appropriate sign. In barycentric coordinates the latter error is \((l^2/2)\sum_{i<j}\lambda_i\lambda_j\), of average \(l^2/8\) since each pair has average \(1/12\). Summing over total planar area at most \(4\pi\) gives a volume loss at most
\[
                   4\pi(1+C\epsilon^2)l^2/8+O_\epsilon(l^3).
\]
Choose \(l^2=(1+\epsilon)8\pi/(\sqrt3\, j)\). The construction uses at most j sites for all sufficiently large j, with \(\epsilon\) fixed. After dividing by \(4\pi/3\), multiplying by j and letting j tend to infinity and then \(\epsilon\downarrow0\), this gives \(\limsup j\Delta_j\le\sqrt3\,\pi\), as required.

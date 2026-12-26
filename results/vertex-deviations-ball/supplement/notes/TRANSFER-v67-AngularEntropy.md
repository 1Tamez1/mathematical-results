# TRANSFER T67 · The angular volume of near-optimal inscribed three-polytopes

26 December 2026. A second variation on most vertices gives the coefficient of the logarithmic correction at the small-count end of the three-ball law. The proof allows isolated defects and arbitrarily small volume tolerances. The signed volume comparison uses a triangulated sphere, without assuming that interpolated surfaces remain convex.

## 1. Statements

Use the solid unit ball in dimension three with volume \(v=4\pi/3\). Take N independent uniform volume sites, or Poisson input of mean N and the same location law. Write V for the number of hull vertices and \(\Delta_k\) for the least missing fraction for hulls with at most k sites. Put
\[
  \ell=k^{-1/2},\qquad A=N/k^2,\qquad
  B_k=\begin{cases}(N-k)\log(1-\Delta_k)&\text{for iid input},\\
                 -N\Delta_k&\text{for Poisson input}.
     \end{cases}
\]
Uniformly for \(k\ge k_0,\ A\ge A_0\),
\[
 \boxed{\quad
     \log q=B_k-k\log A+O(k+k^{2/3}\log A),\qquad
            q=\Pr(V=k)\ \text{or}\ \Pr(V\le k).
 \quad}                                                               \tag{1}
\]
Thus for \(k\to\infty\) and \(k=o(\sqrt N)\), the next term after the exact optimum term is \(-(1+o(1))k\log(N/k^2)\). The geometric constant alone may be too coarse to replace \(\Delta_k\) at this precision.

Using the rate functions I,H of T60, we obtain
\[
 \begin{split}
          I(x)&=\sqrt3\,\pi/x+2 x\log(1/x)+O(x)
                               &&(x\downarrow0),\\
          H(\sqrt3\,\pi+u)&=2\log(1/u)+O(1)
                               &&(u\downarrow0).
 \end{split}                                                          \tag{2}
\]
These are logarithmic results, with no prefactor or exact adjacent asymptotic.

The angular estimate is as follows. Fix \(r\le k\) distinct unit directions, and add \(k-r\) independent uniform sphere sites. Let \(G_{k,r}(u)\) be the supremum over those fixed choices of the probability of missing fraction at most \(\Delta_k+u/k\). With absolute positive constants, for large k and \(0<u\le u_0\),
\[
 \boxed{\quad
        G_{k,r}(u)\le C^k u^{\,k-r-C k^{2/3}} .
 \quad}                                                               \tag{3}
\]
It is enough to prove this when \(r\le k/2\) for use below, but we give the general estimate. In particular with \(F_k\) of T66 for the iid **volume** law, the joint probability of k vertices and missing fraction at most \(\Delta_k+u/k\) satisfies
\[
             (c/k)^k u^{2k}\le F_k(u)\le(C/k)^k u^{2k-C k^{2/3}}.       \tag{4}
\]

The regularity of typical faces of volume-maximizing three-polytopes has an existing literature, including [Böröczky, Tick and Wintsche, Theorem 1.2 and §5](https://www.renyi.hu/~carlos/approxface.pdf#page=1). We give the geometric estimates needed here directly. The use of a uniform bound in u in (3) will be essential. Inputs are T61 (3),(6),§5, T62 (2), T66 (1) and §5 including (9), T60 (1),(2),(5). No assumption is made on uniqueness of a maximizing configuration.

## 2. Most vertices lie in regular triangular patches

We first record a quantitative version of the construction at the end of T61. It yields
\[
                k\Delta_k\le\sqrt3\,\pi+C k^{-1/3}.                    \tag{5}
\]
For detail use radial images of a partition of the six cube faces into squares of side comparable to \(b=k^{-1/6}\), followed within each patch by orthogonal projection to the tangent coordinate plane at its center. The charts and their inverses have uniformly bounded Lipschitz constants. There are \(O(b^{-2})\) patches and the total boundary length counted with multiplicity is \(O(b^{-1})\). Use equilateral grids of side
\[
               l^2=(1+C_1 k^{-1/3})\,8\pi/(\sqrt3\,k).
\]
For \(l\le b\), boundary nets of mesh l in all the charts use \(O(1/(bl))\) points by the length bound including the number of patches. The boundary strips of width \(O(l)\) have combined area \(O(l/b)\). Therefore the count of selected grid vertices, including extra points covering the strips, is at most \(8\pi/(\sqrt3\,l^2)+C/(bl)\), using the planar fundamental area \(\sqrt3 l^2/2\) and projected area at most \(4\pi\). This is at most k for large k when \(C_1\) is sufficiently large, by first taking k large enough that \(C_1 k^{-1/3}\le1\) for the uniform strip estimates. Covering gives a concentric ball of radius \(1-O(l^2)\). In each chart the negative Hessian of the upper graph is between the identity and \((1+C b^2)\) times the identity. Over a retained triangle its interpolation loss averages at most \((1+C b^2)l^2/8\) by T61 §5. In integrating the shell according to the chart of the radial direction, projection moves the boundary by at most \(O(l^2)\), and outside the retained triangles the vertical thickness is at most \(C l^2\). Thus total volume loss is at most \(4\pi (1+C b^2)l^2/8+C l^3/b\). Division by v proves (5).

For any k distinct directions with hull attaining the bound of (3), its minimum support is at least \(1-C k^{-1/2}\) since a missing cap of height h has probability volume at least \(c h^2\) for \(0<h\le1\). Triangulate its facets with the given vertices, orient outward and project radially. The resulting sphere has \(f=2k-4\) triangles. For each plane triangle F write \(S_F\) for its area and \(L_F\) for the sum of squared edge lengths. If its plane has distance b from the origin, the volume loss in its spherical cone is exactly
\[
      \frac b3\int_F(|x|^{-3}-1)\,dx
                =(1+O(k^{-1/2}))\,\frac{S_F L_F}{24}.                \tag{6}
\]
Indeed radial projection has area Jacobian \(b/|x|^3\). Use \(|x|\ge b\), the Taylor expansion with relative error \(O(k^{-1/2})\) and \(1-|x|^2=\sum_{i<j}\lambda_i\lambda_j |v_i-v_j|^2\) in barycentric coordinates. Each pair of coordinates has average \(1/12\). The same Jacobian gives \(\sum_F S_F=4\pi(1+O(k^{-1/2}))\).

For every plane triangle \(L_F\ge4\sqrt3\, S_F\) with equality only if equilateral. For instance take the affine map from an equilateral triangle, use that the sum of the three edge outer products is scalar, and compare the squared singular values to twice their product. Set \(s_F=k S_F,\ t_F=k L_F\). By (5),(6), writing \(a_-=\sqrt3\pi\),
\[
 \frac1k\sum_F s_F t_F\le24 v\big(a_-+u+O(k^{-1/3})\big),\qquad
 \frac1k\sum_F s_F=4\pi+O(k^{-1/2}).
\]
As \(24v a_-=4\sqrt3\cdot 2(2\pi)^2\), subtraction gives
\[
   \frac1k\sum_F\left[(s_F-2\pi)^2+
                        s_F(t_F-4\sqrt3\,s_F)\right]
                            \le C(u+k^{-1/3}).                        \tag{7}
\]
Fix a small absolute \(\delta>0\) to be chosen. Call a face good if all three chord lengths divided by \(\ell\) are within \(\delta\) of
\[
                          a=\sqrt{8\pi/\sqrt3}.
\]
Every other triangle contributes a positive amount bounded away from zero in (7) for this fixed \(\delta\). Indeed any sequence of contributions tending to zero has \(s_F\to2\pi\), bounded scaled edges, and every limiting triangle is equilateral of area \(2\pi\) in scaled coordinates. There are thus at most \(C_\delta (u+k^{-1/3})k\) bad triangles.

A vertex incident only to good triangles has bounded degree, and distance at least \(c\ell\) from every other vertex. The angles of these radially projected triangles are uniformly close to \(\pi/3\) for small \(\delta\) and large k, by comparison of chord and tangent directions. The spherical star of the vertex covers an entire cap of chord radius \(c\ell\) about it. Indeed each opposite chord has distance at least \(c'\ell\) from the vertex by regularity, and radial normalization of points of that chord changes their position by \(O(\ell^2)\). Incident edges have length at least \(c'\ell\) as well. A distinct vertex cannot be in the interior of a face or an edge of the triangulation.

Partition the sphere now into finitely many fixed patches of diameter at most \(\rho\), a sufficiently small constant, by the same cube construction. In each choose a unit pole in its interior. Freeze all r given vertices, all vertices incident to a bad triangle, and all remaining vertices within \(C_2\ell\) of the patch boundaries. Here \(C_2\) is sufficiently large compared with a. The last group has \(O_\rho(\sqrt k)\) members by packing the separated vertices in the strip. Call the other vertices mobile. Their number n satisfies
\[
                       n\ge k-r-C(u+k^{-1/3})k .                      \tag{8}
\]
Every triangle meeting a mobile vertex has all its vertices in the same patch. Use its assigned chart regardless of any small subsequent movement.
## 3. Second variation with frozen neighbors

Fix the positions of all frozen vertices and a triangulation as above at an initial choice of mobile vertices. In each patch write the local site in orthonormal coordinates as
\[
            (\ell x,h(x)),\qquad h(x)=\sqrt{1-\ell^2|x|^2}.
\]
Take straight paths \(x_i(t)=x_i(0)+t w_i\), \(0\le t\le1\), where \(w_i=0\) at frozen vertices, \(|w_i|\le\tau\) elsewhere, \(\tau\) sufficiently small. Only triangles incident to mobile vertices change. On each such triangle F use the patch coordinates of its three vertices and let \(A_F(t)\) be its area in the x plane. The planar triangles stay positively oriented and have side lengths within \(C(\delta+\rho^2+\tau)\) of a. To see the orientation initially, the outward normal of a face has dot product at least \(1-C k^{-1/2}\) with each of its vertices, hence is close to the pole of its chart for small \(\rho\). The metric distortion of the chart after scaling is \(1+O(\rho^2)\). The perturbed triangles stay nondegenerate by the small displacement. Their lifted normals are within \(C\rho\) of the pole for large k, since the gradient of the graph in unscaled coordinates is \(O(\rho)\) and the triangles have bounded shapes. In particular every oriented determinant of a face triple remains strictly positive.

Let \(W(t)\) be the sum of those oriented determinants over **all** triangles, with cyclically ordered vertices and factor \(1/6\). We have
\[
           W(t)\le v(1-\Delta_k),\qquad
           -W''(t)\ \ge\ c\ell^4\sum_{\{i,j\}} |w_i-w_j|^2,            \tag{9}
\]
where the sum uses edges incident to a mobile vertex, in the coordinates of the corresponding patch. A zero value at a frozen site is used in each chart where it is needed.

For the first part, the radial triangles keep covering the sphere with multiplicity one almost everywhere. At each parameter the count of triangles covering a generic direction is constant across the sphere, since across oriented arcs the jumps from the two incident faces are opposite. For rigor, split all arcs at intersections and endpoints, including endpoints of coincident portions. Along the interior of a resulting arc the contributions cancel edge by edge, and paths transverse to these finitely many arcs avoiding their endpoints connect generic regions. Positivity of the determinants makes all spherical orientations positive. The constant integer multiplicity is continuous in t by integrating it over the sphere, using continuity of the spherical areas of nondegenerate triangles in open hemispheres. It is initially one. Thus the cones from zero have disjoint interiors and radial coverage, implying that zero belongs to the convex hull of the perturbed sites by separation. The sum of cone volumes cannot exceed the hull volume, proving the upper bound.

For the second part we compute a planar interpolation error. In each patch take only triangles meeting mobile vertices, so every boundary edge of this subcollection has frozen endpoints. Up to additive constants independent of t, their contribution to W is
\[
            \ell^2\sum_F \int_{F(t)} (I_F h(x)-h(x))\,dx,              \tag{10}
\]
where \(F(t)\) denotes the x-plane triangle and \(I_F\) its affine interpolant using the three heights. Indeed the integral of the affine interpolant times \(\ell^2\) differs from its determinant volume by
\(\ell^2\sum_{(i,j)}(h_i+h_j)(x_i\times x_j)/6\), using oriented edges and the planar scalar cross product. These terms cancel on shared edges and are fixed on boundary edges. The integrals of h itself also sum to a constant by Green's formula, using a single primitive in the patch disk. This computation needs only the oriented edge cancellations.

On \(F(t)\) let G be the gradient matrix of the vector-valued affine interpolant of the velocities w. Under a further time increment s the triangle changes by the linear part \(I+sG\) and a translation. The function \(Q(x)=|x|^2/2\) has integrated interpolation error
\[
     E_F(Q)=\int_{F(t)} (I_F Q-Q)=\frac{A_F}{24}
                        \sum_{\text{edges}}|x_i-x_j|^2 .
\]
Define \(D_F=\sum_{\text{edges}}(x_i-x_j)(x_i-x_j)^\mathsf T\). The error of Q at the perturbed positions is exactly
\[
        \frac{A_F}{24}
        \det(I+sG)\operatorname{tr}\big((I+sG)D_F(I+sG)^\mathsf T\big).
\]
Here \(D_F=(3a^2/2)I+O(\delta+\rho^2+\tau)\). Consequently the coefficient of \(s^2\), divided by \(A_F(3a^2/2)/24\), is
\[
      |G|^2+2(\operatorname{tr}G)^2+2\det G
                 +O\big((\delta+\rho^2+\tau)|G|^2\big),              \tag{11}
\]
with Frobenius norm. In each patch \(\sum A_F\det G=0\). In fact each summand is the signed area of the velocity triangle, and the shared velocity edges cancel while all boundary values vanish. This cancellation is necessary because the pointwise expression alone need not control a general shear.

Here are bounds for the curved part. Write
\[
        h=1-\ell^2(Q+R),\qquad
        |D^2 R|\le C\rho^2,\quad |D^3 R|\le C\rho\ell,\quad
        |D^4 R|\le C\ell^2
\]
on the chart disk \(\ell|x|\le 2\rho\), by differentiating the square root for small \(\rho\). The second time derivative of \(E_F(R)\) has absolute value at most
\[
           C A_F\big(\rho^2 |G|^2+\rho\ell |G| b_F+\ell^2 b_F^2\big),
              \qquad b_F=\max_{i\in F}|w_i|.                          \tag{12}
\]
Indeed use barycentric coordinates with \(x=\sum\lambda_i x_i\) and integrate the exact remainder
\[
 \sum_i\lambda_i\int_0^1(1-z)
    D^2 R(x+z(x_i-x))[x_i-x,x_i-x]\,dz .
\]
Edge differences have bounded size and derivative \(G(x_i-x)\). Evaluation positions have velocity of size at most \(b_F\), and the area factor has first and second derivatives bounded by \(C A_F|G|\) and \(C A_F|G|^2\). This proves (12).

For each patch,
\[
           \ell^2\sum_F A_F b_F^2\le C\rho^2\sum_F A_F |G|^2 .          \tag{13}
\]
One can always prove this on the initial triangulation. Use the central projection centered at zero to the plane through the pole, in coordinates \(x/h(x)\) at time zero. Now the spherical edges are straight, the triangles have disjoint interiors, and the subcollection lies in a disk of radius \(2\rho/\ell\). The triangle shapes and areas are uniformly comparable to the ones at time t since the projection has derivative \(I+O(\rho^2)\) in x and the positions have moved by at most \(\tau\). On this planar mesh interpolate the nodal velocities affinely and extend by zero, continuously, using the zero boundary values. On each triangle the squared integral of the function is comparable to area times \(b_F^2\) by the barycentric mass matrix, and its gradient norm squared integrates to a quantity comparable to \(A_F |G|^2\) by uniform shape bounds. The ordinary Poincaré inequality on a disk of radius \(3\rho/\ell\) proves (13). Equivalently integrate its first coordinate derivative along each horizontal line from the zero boundary and use Cauchy–Schwarz. This does not require the subcollection to be connected.

Summing (12) and using (13) bounds the error by \(C\rho^2\sum A_F |G|^2\). Equations (10)–(11) now give the second assertion of (9) by choosing \(\rho,\delta,\tau\) sufficiently small, using that \(\sum A_F |G|^2\) is comparable to the edge sum by the shape bounds. All the constants in these comparisons may be taken uniform below fixed small upper bounds on these three parameters.
## 4. Integrating the mobile coordinates

Use a Borel partition of the sphere into \(O(k)\) bins of diameter at most \(\tau\ell\), refining the fixed patches. For example take nearest points of a maximal \(\tau\ell/3\)-separated set, break ties by index and split at patch boundaries. The number of bins meeting any cap of radius \(C\ell\) is bounded by a constant depending on the fixed parameters, by packing. Take \(\tau\) smaller than the separation constant of §2. Thus each mobile vertex occupies a distinct bin.

Choose the mobile labels in at most \(2^k\) ways and condition on all nonmobile positions. Given these positions we upper-bound the section in the remaining n labels. Designate an occupied subset of bins in at most \(2^{Ck}\) ways and assign the n labels in at most \(k^n\) ways. We claim the record of all oriented faces incident to a mobile vertex has at most \(C^k\) possible values for these data. Indeed for any mobile bin i every possible neighbor lies within \(C\ell\) of a representative of that bin. There are at most C candidate mobile neighbors and say \(b_i'\) frozen labels in that cap. Since each frozen label can occur near only boundedly many bins, \(\sum_i b_i'\le Ck\). The list of faces at i has bounded length, so the possible records are bounded by
\[
                        \prod_i(C+b_i')^{C}\le C_3^k
\]
using \(\log(C+b)\le C'+b\). No record of triangles involving only frozen vertices is needed. All these estimates are union bounds for sections. One can take any triangulation of nonsimplicial faces, or use a deterministic choice by labels, since the finite tests are measurable.

For a fixed record and two possible sets of the n mobile positions, interpolate their scaled chart positions. The displacements satisfy the bounds in §3. Choose the initial endpoint to have the larger total determinant volume among its entirely frozen triangles, and keep that triangulation throughout. At time zero \(W(0)\ge v(1-\Delta_k-u/k)\). At time one, the terms of W on mobile triangles are exactly those in the second endpoint's actual triangulation by the record, and the remaining constant sum is at least the corresponding one there. Thus \(W(1)\) satisfies the same lower bound. Combining (9) with the midpoint inequality for a function with second derivative bounded above by a negative constant gives
\[
                      \sum_{\{i,j\}} |w_i-w_j|^2
                                    \le C u/(k\ell^4)=C u k .         \tag{14}
\]
This is a diameter bound in the fixed record's quadratic form.

For a single scalar coordinate the matrix of the edge sum, fixing all frozen values to zero, is an integer positive definite matrix. Indeed a component without any edge to a frozen vertex would be a whole component of the original triangulation, which is connected. There is a frozen vertex since otherwise every vertex of this connected graph would lie away from the patch boundaries and all would be in a single small patch, inconsistent with the inner ball. It follows the determinant is at least one, and the two-coordinate form is the direct sum of two copies, using a common frame for every mobile adjacency. Starting at any one point of the section, the \(2n\)-dimensional ellipsoid in (14) has volume at most \((C u k/n)^n\) for \(n>0\). The sphere density in each x chart is at most \(C\ell^2\). The contribution for these data after summing assignments is therefore at most
\[
                         C^k k^n \ell^{2n} (C u k/n)^n
                                                \le C_4^k u^n ,
\]
where \((k/n)^n\le e^{C k}\). At \(n=0\) the bound uses only total probability. Including the other record and subset choices, and integrating the frozen random positions, leaves the same type of bound with the smallest allowed n. By (8) and \(u^{-C u k}\le e^{C' k}\) this proves (3). The proof applies to arbitrary distinct fixed directions including those producing nonsimplicial faces.

## 5. Integrating the volume weight

Apply T66 (1) with \(r=\lfloor C_0 u k\rfloor\) to (3). Absorb \(u^{-r}\le e^{C k}\), and use the simultaneous perturbation lower bound from T66 to obtain (4). In T66 §5 take \(b_k=2k-C k^{2/3}\) for the upper estimate and \(b'_k=2k\) for the lower estimate. These are between k and \(2k\) for large k. The label factor, volume maximum and integration at scale \(1/A\) give
\[
      B_k-k\log A-C'k
         \le \log\Pr(V=k)
         \le B_k-k\log A+C k^{2/3}\log A+C' k .
\]
T62 (2) gives the same bounds after enlarging \(C'\) for the lower tail. This proves (1).

For fixed small \(x>0\), take Poisson \(N=(k/x)^2\). Then \(A=x^{-2}\) and \(T=k/x\). Divide (1) by T, taking k to infinity first. T60 (5) at zero and T61 (3) give \(I(x)=\sqrt3\,\pi/x+2x\log(1/x)+O(x)\). Hence
\[
                   R(s^{-1/2})=\sqrt3\,\pi s+2\log s+O(1)
                                  \qquad(s\to\infty).
\]
Optimizing after subtracting \((\sqrt3\,\pi+u)s\) gives the second line of (2) as in T66 §5. In particular no passage with x varying in the fixed-x rate theorem is needed.

At very small u an estimate based on absolute deviations of triangle shapes from a single equilateral pattern could lose the entire angular logarithm below the finite-k geometric error in (5). The diameter argument uses that estimate only to select the moving coordinates. Its curvature bound measures distance between two actual configurations against their excess over the exact optimum.

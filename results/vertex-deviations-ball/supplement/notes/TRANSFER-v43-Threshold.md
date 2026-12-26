# TRANSFER T43 · Removing a blur at a single threshold in a projected vertex observation

26 December 2026. A uniform height displacement only needs to have a small effect on the *gaps* between competing minima. Using this fact with an inward displacement gives a weighted concentration bound under the actual volume charge. We combine it with the event estimate for small angular patches. We allow a discontinuous cutoff at a specified level, including zero, and retain the linear blur cost for Lipschitz tests.

## 1. Statement

Use the solid unit ball, \(v=4\pi/3,\ \rho=1/(4\pi)\), \(w=e/(v\,12\pi c_3)\) in the labelled convention, \(t\to\infty\) real, \(R=t^{1/3}\). Use the successful grand law with count factorials at intensity \(w t^2\,dy\) against ordinary volume, hull K and additional weight \(\exp(-at(1-|K|/v))\) for
\[
                   -1+(\log t)^{-B}\le a\le A_0
\]
with fixed positive B and \(A_0\). Include the unmarked conditionally independent Poisson filling with intensity \({\bf1}_K w t^2\,dy\). Write \(Y=t(G_K-1)\) on directions with \(G_K\) the gauge, zero off half-ball inclusion. Put
\[
        \mathcal J(g)=\sum_{y\ {\rm vertex}}g(\theta_y)
                -\rho\int g\,dA-\frac{\rho}{4}\int Y\Delta g\,dA
\]
using directions \(\theta_y=y/|y|\) omitting null origins, area and Laplacian on the sphere scaled to radius \(\sqrt t\). Take a deterministic frame and
\[
     L\asymp R,\quad 10\le S=t^{o(1)},\quad
     x(u)=(Lu/\sqrt t,\sqrt{1-L^2|u|^2/t}),\qquad h(u)=Y(x(u))/L
\]
on \(D_{S+2}\), \(D_d=\{|u|\le d\}\). Use deterministic smooth g supported inside \(x(D_{S/10})\), with planar derivatives through order five including zero bounded by subpowers.

For a fixed \(0<\delta<1/3\), take \(1/R\le l\le t^{-\delta}\). On \(D_S\) put
\[
        V=\chi_l*h+e_l,\qquad
        \chi_l(u)=l^{-2}\chi(u/l)
\]
for a real bounded measurable kernel of integral one supported in \(D_2\), with common subpower supremum bound. It may be signed. The continuous path \(e_l\) is deterministic with \(\|e_l\|_\infty\le l t^{o(1)}\). Independent random paths obeying this bound off negligible exceptions are allowed for bounded tests.

Use \(n=t^{o(1)}\) nonempty compact deterministic subsets \(\mathcal A_i\subset D_S\times\mathbb R\), signs \(\sigma_i=\pm1\), and define for real continuous profiles v
\[
 m_i(v)=\min_{(u,b)\in \mathcal A_i}(\sigma_i v(u)+b),\qquad
                 I_i(v)={\bf1}_{m_i(v)\ge0}.
\]
Write \(m,I\) for the corresponding vectors. The offsets need no size bound. Arbitrary thresholds are included by changing the offsets. Allow a real function F on the bit vectors of subpower supremum and a real bounded Lipschitz function G of m with subpower bound and Lipschitz constant for the maximum norm.

Let O be the unmarked lift outside \(x(D_{S/3})\) without vertex flags or global count labels. Take any real measurable \(H(h,O)\) of subpower absolute bound with
\[
      |H(h,O)-H(h',O)|\le\int_{D_{S+2}}|h-h'|\,d\mu                  \tag{1}
\]
for a deterministic positive measure of subpower mass, for all continuous profile arguments. Then
\[
 \boxed{
 \begin{split}
 \left|E[\mathcal J(g)H(h,O) F(I(h))]\right|&\le t^{o(1)},\\
 \left|E[\mathcal J(g)H(h,O)\{F(I(V))-F(I(h))\}]\right|
                                                &\le l^{2/3}t^{o(1)},\\
 \left|E[\mathcal J(g)H(h,O)\{G(m(V))-G(m(h))\}]\right|
                                                &\le l t^{o(1)} .
 \end{split}}                                                          \tag{2}
\]
These are signed comparisons. Subpower errors allow any fixed positive power loss with corresponding onset under the common bounds. Negligible means smaller than every inverse polynomial. Uniformity is per deterministic test, in the grand law.

Use T5 (1)–(4) with §2, T6 (1)–(2), T16 (2)–(4), T17 (1) and §2, T34 §§2–6 for the partition argument, T35 (1),(4),(6) with §§2–5 and T42 (1)–(2). CELL P416 §2 is the unweighted threshold precedent. J589 (1)–(2) is the high exterior estimate used in T34, which would require an additional height condition on the patches. We replace this by T42 and change the observation in each excluded disk. In particular we use T35 (4) itself, making the mesh comparison explicitly below.
## 2. A weighted threshold estimate

Throughout the proof good lists have the geometry of T5, T6, T16, T17 and T35 (6). In particular h has subpower supremum and Lipschitz bounds on the enlarged disk, incident facets have logarithmic scaled diameter, vertex counts are bounded by subpowers times squared radii on scaled disks of radius at least one, and Y and the count have polynomial moments. These properties hold off negligible failures. Outside good geometry use polynomial bounds for the tests and count, with Cauchy–Schwarz as necessary. First fix any allowed error path. Constants in all estimates are common for the specified bounds.

Take any sufficiently small fixed \(\epsilon>0\). Consider a plane lattice of mesh d with
\[
 t^\epsilon/R\le d\le t^{-\epsilon}.
\]
Only centers z in \(D_{S/8}\) are needed, possibly with bounded repetitions. For a fixed i take a radius \(d\le b_0\le t^{-\epsilon}\) and put
\[
 m=m_i(h),\qquad m_z=\min_{\substack{(u,b)\in\mathcal A_i\\|u-z|\le C_* b_0}}
                       (\sigma_i h(u)+b),\qquad
             w_z=\exp(-(m_z-m)/D)
\]
for a sufficiently large fixed \(C_*\) and \(D=b_0 t^{o(1)}\ge b_0\), taking \(w_z=0\) for the empty set. These are weights only on the **raw** gaps. Then
\[
                 E\sum_z w_z\le t^{o(1)}(b_0/d)^2 .                   \tag{3}
\]
Indeed use T35 (4) at order one in its R chart, mapping \(u\mapsto Lu/R\) and taking coefficient \(\sigma_i R/L\). Use square mesh \(2D\), eventually admissible with a smaller lower exponent. A minimizing label for \(m_z\) belongs to such a square whose weight in T35 is at least \(w_z\). Each square can be used by at most \(O((1+D/d)^2)\) centers. This proves (3), including all deterministic subpower enlargements in D. Bounds analogous to those below with the single weight one also hold, taking its sum bound to be one.

For each z let \(M_z\) be the minimum for some fixed index j, possibly different from i, of the scores \(\sigma_j h_z(u)+b\). Here \(h_z\) may be h or a deterministic linear operator on h mapping continuous functions on \(D_{S+2}\) to continuous functions on \(D_S\), preserving constants with sup norm operator bound \(t^{o(1)}\), plus an arbitrary fixed continuous function. The operators may vary with z. For each fixed \(C>0\), \(t^{-C}\le\lambda\le1\), and deterministic real \(v_z\),
\[
 \boxed{
        E\sum_z w_z {\bf1}_{|M_z-v_z|\le\lambda}
                           \le \lambda\,t^{o(1)}(b_0/d)^2 .
 }                                                                      \tag{4}
\]
For a single weight one replace the last factor by one. This includes a single shifted minimum of a smoothed profile.

To prove (4) take T35 (1) with its scaled velocity at scale L, using a smooth **nonnegative** horizontal profile \(\psi\) equal to one throughout \(D_{S+3}\) and zero off \(D_{2S+8}\), with subpower derivatives. In the coordinates \(x'=\sqrt t P y,\ d'=t(1-e\cdot y)\) at the pole e, the velocity is \((-\nabla p,2p-x'\cdot\nabla p)\) with \(p=L\psi(x'/L)\) and the axial cutoff of T35. Its score \(S_a\) is bounded by \(t^{o(1)}\) off negligible exceptions. In detail the interpolation estimate and volume derivative of T35 §3 at \(L\asymp R\) already give these bounds for the facet and volume terms. In the divergence calculation there use support radius \(L t^{o(1)}\), still \(o(\sqrt t)\), scaling the derivative test by \(L t^{-o(1)}\). The T6 discrepancy costs \(t^{o(1)}\) after scaling back. The integral of \(\Delta p\) on the plane vanishes, and the area density error costs \(O((L^3/t)t^{o(1)})\). Replacing positions by projected directions costs \(O(Lt^{-2/3+o(1)})\). At every ray of \(D_{S+2}\) the height speed of h is
\[
                           2+O(t^{-1/3+o(1)}).                       \tag{5}
\]
Indeed each relevant incident vertex sees the constant plateau. The multiplier of 2 from T35 §3 is \(e\cdot n_K/(r^2 n_K\cdot\theta)\) with r the radial value and \(\theta\) the ray. Its difference from one is \(O(L^2(S+3)^2/t)+O(t^{-2/3+o(1)})\) by the normal bound. The common one-sided difference-quotient bounds of T35 §3 apply on the enlarged disk, since there is still a fixed scaled chart margin and only finitely many faces at fixed list size.

Consequently the change of \(M_z\) has speed \(2\sigma_j+O(t^{-1/3+o(1)})\) in the sense of one-sided difference bounds, by preservation of constants. The absolute speed of \(w_z\) is at most \(w_z t^{-1/3+o(1)}/D\le w_z t^{o(1)}\), because the two minima in its gap both have speed \(2\sigma_i\) to the precision of (5). Use the bounded nonnegative hull test
\[
                  T=\sum_z w_z\,\Phi(\sigma_j(M_z-v_z)/\lambda),
\]
where \(\Phi\) is smooth nondecreasing from zero to one with derivative bounded below positively on \([-1,1]\). For applying T35 (1) compute the heights with the half ball adjoined, which agrees locally on good lists. The resulting bound and Lipschitz constant are polynomial at fixed C, independent of the offsets. Thus
\[
         D_V T\ \ge\ c\lambda^{-1}
                  \sum_z w_z{\bf1}_{|M_z-v_z|\le\lambda}
                               - t^{o(1)}\sum_z w_z
\]
on good lists where the derivative exists. The same computation for the single constant weight omits the gap derivative.

For the boundary term let \(r_*\) be the largest radius, evaluating the divided test at the list scaled by \(1/r_*\). On good lists this changes h by at most \(t^{o(1)}/R\) uniformly by T35 (6). Hence the divided weights are at most twice their undivided values for large t. At a sphere point z' on the active upper patch put \(z_3=e\cdot z'\) and \(X'=\sqrt t Pz'/L\). The exact velocity there has
\[
      -t V_\partial(z')=L\{2z_3\psi(X')+(1-z_3)X'\cdot\nabla\psi(X')\}.
\]
Thus \(t(V_\partial)_+\le t^{o(1)}\), using \(1-z_3\le t^{o(1)} L^2/t\). The boundary multiplier \(M+at|K|/v\) with M the vertex count is nonnegative and \(O(t)\) on good lists by T35 (6). Nonnegativity of T now bounds the boundary term from above by \(t^{o(1)}E\sum_z w_z+{\rm negl}\), including for \(\sigma_j=-1\) since the motion itself is unchanged. The score term has the same absolute bound. This proves (4) by T35 (1) and (3). No derivative of the individual minimizer was used.
## 3. Reading through a deleted patch

Choose \(\epsilon<\min(1/30,\delta/10)\). Use smooth partitions \(\phi_{j,z}\) as in T34 §4 with mesh \(d=d_j\) ranging dyadically from \(d_0=t^\epsilon/R\) to \(d_b\in(t^{-\epsilon}/2,t^{-\epsilon}]\). They are supported within \(3d\) of lattice centers, derivative bounds \(O_k(d^{-k})\), with bounded overlaps on each level and between neighbors. Retain patches meeting the support of g. For large t all centers lie in \(D_{S/8}\). The tests \(g\phi_{j,z}\), also after multiplication by an overlapping \(\phi_{j+1,y}\), meet T42 at pole \(x(z)\) and scale \(L d\) with subpower constants, by the scaled chart derivatives and a smaller fixed lower exponent. Indeed the metric in chart coordinates divided by \(L^2\) is uniformly comparable with the flat one through the needed orders, since \(L^2(S+2)^2/t=o(1)\). For these patches the exterior O of §1 is contained in the data available to T42.

For each patch replace h on \(D_{S+2}\) by
\[
  h_{j,z}(u)=(1-\eta_{j,z}(u))h(u)+\eta_{j,z}(u)h(u_z),\qquad
                   u_z=z+4K'd\,e_1 ,
\]
where \(K'\) is fixed sufficiently large compared with the exterior radius factor of T42, and the smooth cutoff in \([0,1]\) equals one through distance \(K'd\) from z and zero from \(2K'd\), with derivative \(O(1/d)\). On good lists this profile can be read using only the T42 exterior. Indeed read every required ray using the hull of the half ball and the exterior positions. The ray is separated from the inner disk by a fixed multiple of \(Ld\) in scaled distance, exceeding the scaled diameters of the incident facets. Thus all incident vertices are retained. The same applies to the replacement at the parent y for any overlapping pair after choosing \(K'\) with sufficient margin. Although the exterior readings are used for testing, on good lists they agree with the displayed deterministic linear operators on h. For the innermost terminal comparison the true profile itself serves as an additional finer choice, with no change made.

For every neighboring pair of replacements, including the terminal comparison, denote the profiles by \(h_1,h_2\) and put \(V_i=\chi_l*h_i+e_l\), \(i=1,2\), in this section only. On good lists both raw replacements have subpower supremum and Lipschitz bounds, and
\[
 \begin{split}
 \|h_i-h\|_\infty&\le d t^{o(1)},&
                   h_i&=h\quad\text{outside }|u-z|\le C_*' d,\\
 \|V_i-h_i\|_{\infty,D_S}&\le l t^{o(1)},&
 \|V_i-V\|_{\infty,D_S}&\le t^{o(1)}\min(d,d^3/l^2),\\
 V_i&=V\quad\text{outside }|u-z|\le C_*'d+2l .
 \end{split}                                                            \tag{6}
\]
The Lipschitz estimate uses the \(O(1/d)\) cutoff derivative only where the two interpolated values differ by \(d t^{o(1)}\). The cubic bound follows by the area of the replaced disk and the \(t^{o(1)}/l^2\) kernel supremum. All these maps of the original h meet the operator assumptions in (4), including the continuous additive path.

Hereafter use i for a label family. If the two values \(m_i(h_1),m_i(h_2)\) differ, one of their minimizers lies inside the changed disk and has **raw original** score within \(d t^{o(1)}\) of \(m_i(h)\), by (6). In particular \(w_z\ge e^{-1}\) for family i with \(b_0=d\) and with \(C_*,D/d\) sufficiently large in §2. If the two values \(m_i(V_1),m_i(V_2)\) differ, the same statement holds with \(b_0=\max(d,l)\) and width \(b_0 t^{o(1)}\). These weight implications are deterministic on good lists. Only the events of changed readings themselves need to be exterior measurable.

For each of the three left sides in (2), denote its bit or Lipschitz factor after H by \(T(h)\), keeping the same kernel and path for every evaluation. Let \(T_{j,z}\) denote that factor computed on the replaced profile. As in T34 (6),
\[
 \begin{split}
 \mathcal J(g) T(h)
   ={}&\sum_z\mathcal J(g\phi_{b,z})T_{b,z}\\
     &+\sum_{j=0}^{b-1}\sum_{z,y}
          \mathcal J(g\phi_{j,z}\phi_{j+1,y})(T_{j,z}-T_{j+1,y})\\
     &+\sum_z\mathcal J(g\phi_{0,z})(T(h)-T_{0,z}).
 \end{split}                                                            \tag{7}
\]
The middle sum uses overlapping pairs only. Throughout keep \(H(h,O)\) evaluated at the true h. At the T42 patch scale \(Ld\) this observation satisfies the required sensitivity by (1), since \(h(u)=d\,[Y(x(u))/(Ld)]\). The exterior versions of the other factors in the first two lines of (7) are measurable in the same patch exterior. Thus if a summand coefficient there has amplitude at most A on an exterior event E, zero off E, up to negligible exceptions, its contribution in absolute expectation after multiplying by H costs
\[
         A t^{o(1)}(p_z+d\,p_z^{2/3})+{\rm negl},\qquad p_z=\Pr(E),     \tag{8}
\]
by clipping to this amplitude, dividing by A and applying T42. Amplitudes used below are polynomially bounded with inverse polynomial lower bounds when nonzero, ignoring overall subpower factors. The negligible failures are uniform. For the terminal line use instead \(A t^{2\epsilon+o(1)}p_z+{\rm negl}\), with no measurability constraint on E. Indeed \(|\mathcal J(g\phi_{0,z})|\le t^{2\epsilon+o(1)}\) on good lists by the count and area bounds. For the Laplacian integral subtract the central value of Y using zero integral of the Laplacian and the \(O(t^{o(1)})\) bound on its \(L^1\) norm. The oscillation costs \(t^{\epsilon+o(1)}\).

At a given level, including the overlap multiplicities, write \(P=\sum p_z\). With at most \(d^{-2}t^{o(1)}\) terms, (8) sums at a common amplitude to
\[
                  A t^{o(1)}(P+d^{1/3}P^{2/3})+{\rm negl}.            \tag{9}
\]
## 4. Costs of the three observations

In the first line of (7) there are at most \(t^{2\epsilon+o(1)}\) terms. For the raw bit test use (8) on the sure event. For the Lipschitz difference use amplitude \(l t^{o(1)}\) by (6). For the bit difference, a change requires some raw replaced minimum within \(l t^{o(1)}\) of zero by (6). This event has probability at most \(l t^{o(1)}\) by the single-weight case of (4), including the subpower number of labels. Thus the costs of the first line in absolute expectation, up to \(t^{2\epsilon+o(1)}\), are \(1,l^{2/3},l\) respectively.

For the other lines, use (6) and the weights for each changed reading, with \(C_*,D/b_0\) large enough for all uses, including the bounded overlaps. These implications are applied to estimate probabilities only. When applying (8) use events defined by the replaced readings in the patch exterior. Their probabilities differ from those computed with the true linear operators by negligible errors.

* For the raw bit test, change requires a different raw minimum for some i. Hence by (3), \(P\le t^{o(1)}\) with \(b_0=d\). Equations (8)–(9) and the terminal bound give the first line of (2) after taking arbitrarily small \(\epsilon\).

* For the bit difference, suppose first \(d\ge l\). Change between the two coefficients requires a change between replacements in a raw or blurred minimum, giving \(w_z\ge e^{-1}\) for some i with \(b_0=d\). It also requires one replacement on which the blurred and raw bit vectors differ. On that replacement a raw minimum, for a possibly different j, lies within \(l t^{o(1)}\) of zero. Apply (4) with weight from i and that replaced minimum from j. Summing over choices gives \(P\le l t^{o(1)}\). At \(d<l\), a change requires a crossing between replacements in a raw or a blurred bit. For a raw crossing use (4) with \(b_0=d\), \(\lambda=d t^{o(1)}\), and the corresponding original minimum. For a blurred crossing use \(b_0=l\), \(\lambda=(d^3/l^2)t^{o(1)}\), and the corresponding original blurred minimum, which is within this tolerance by (6). The respective contributions to P are at most
\[
           d t^{o(1)},\qquad (d^3/l^2)t^{o(1)}(l/d)^2=d t^{o(1)} .
\]
All tolerances may be chosen at least \(t^{-2}\) and at most one for large t. Thus \(P\le l t^{o(1)}\) at every level. Equations (8)–(9) with subpower amplitude give cost \(l^{2/3}t^{o(1)}\) per middle level. The terminal bound costs \(l t^{2\epsilon+o(1)}\).

* For the Lipschitz difference at \(d\ge l\), use amplitude \(l t^{o(1)}\) and (3) at \(b_0=d\) for the union of raw and blurred changes, giving \(P\le t^{o(1)}\). At \(d<l\) split the coefficient difference into the two separate differences between replacements, one on raw and one on blurred minima. By (6), the raw term has amplitude \(d t^{o(1)}\) with \(P\le t^{o(1)}\) by (3). The blurred term has amplitude \((d^3/l^2)t^{o(1)}\) and \(P\le(l/d)^2t^{o(1)}\) by (3) with \(b_0=l\). Thus (9) gives \(d t^{o(1)}\) and the terminal estimate gives \(d t^{2\epsilon+o(1)}\) at such a level.

The number of levels is logarithmic. Since \(\epsilon\) is arbitrarily small, this proves all of (2). For independent errors as in §1 first condition on a good path. The complement costs negligibly by boundedness of the tests and polynomial count moments.

## 5. A height reading with the threshold

As an example let \(P(v)=\int p v\,du\) for a deterministic smooth signed density supported inside \(D_1\) with subpower bounds through order one, and take a subpower constant c. With H as in (1),
\[
 \left|E\mathcal J(g)H(h,O)
         \left[F(I(V))(P(V)-c)-F(I(h))(P(h)-c)\right]\right|
                                            \le l^{2/3}t^{o(1)}.       \tag{10}
\]
For random errors here additionally require polynomial supremum moments of every fixed order. The part with \(P(h)-c\) uses the second line of (2) after multiplying H by that reading clipped at a sufficiently large subpower. The difference \((P(V)-P(h))/l\) is a constant plus an integral of h against a density of subpower \(L^1\) norm by translating p in the convolution and using its derivative bound. After clipping, multiply H by this factor and use the first two lines of (2) to test \(F(I(V))\). Clipping exceptions are negligible by the height and moment bounds. This gives (10). The same proof gives \(l t^{o(1)}\) for \(G(m(\cdot))\) in place of \(F(I(\cdot))\), since for the base raw G the proof of the first line of (2) uses only boundedness and the necessity of a changed reading. None of these estimates supplies a pathwise bound, a prescribed-count result or a comparison after replacing the original height by a different random surface.

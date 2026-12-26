# TRANSFER T34 · Removing a blur from a positive minimum against a projected count

26 December 2026. A uniform path error \(l\) in a minimum test could cost order \(t^{1/3}l\) in a raw comparison. We give a signed bound \(t^{o(1)}l\) even though the count in this observation is unnormalized. We will need this with a small fixed power of smoothing. The proof uses the same domains for both tests and changes the region visible to the minimum at a sequence of scales.

## 1. Statement

Use the solid unit three-ball grand law of CELL J560 and J589 on lists of vertices with count factorials at intensity \(w t^2\,dy\), \(w=e/[(4\pi/3)12\pi c_3]\) in the labelled convention, \(t\) large real. The unmarked lift is the union with independent Poisson filling of the hull K at this intensity given the vertices. Use
\[
 R=t^{1/3},\quad \rho=1/(4\pi),\quad Y=t(G_K-1),\qquad
 \mathcal J(g)=\sum_{y\ {\rm vertex}}g(\theta_y)
                 -\rho\int g\,dA-\frac{\rho}{4}\int Y\Delta_S g\,dA .
\]
Here \(G_K\) is the hull gauge on directions, Y is set to zero unless K contains the half ball, \(\theta_y=y/|y|\) omitting null zero sites, and the area and Laplacian use the sphere scaled to radius \(\sqrt t\). Take a deterministic frame and
\[
 L\asymp R,\qquad x(u)=(Lu/\sqrt t,\sqrt{1-L^2|u|^2/t}),\qquad
 h(u)=Y(x(u))/L.
\]
Use disks \(D_b=\{|u|\le b\}\), \(10\le S=t^{o(1)}\). Let g be a deterministic smooth real test supported inside \(x(D_{S/10})\), with planar derivatives including order zero through order five bounded by subpowers. Let A be a real multiplier bounded by a subpower and measurable in the unmarked lift outside \(x(D_{S/3})\). One may take A equal to one. No vertex flags are used in this exterior.

Fix \(0<\delta<1/3\), \(1/R\le l\le t^{-\delta}\). Let \(\chi\) be a bounded real kernel of mass one supported in \(D_2\), using planar Lebesgue measure. Take
\[
       V=\chi_l*h+e_l,\qquad \chi_l(u)=l^{-2}\chi(u/l)
\]
on \(D_S\), with an independent continuous error satisfying \(\|e_l\|_\infty\le l t^{o(1)}\) off probability smaller than every inverse polynomial, and polynomial supremum moments at each fixed order. Deterministic errors are allowed. The kernel may be signed. We use only the chart enlarged by two.

Let \(P(v)=\int p v\,du\) for a deterministic smooth signed density p supported in \(D_1\) with subpower bounds through order one. Take real bounded Lipschitz \(F_0,F_1\) with subpower bounds and Lipschitz constants. Assume each is constant below some common \(\eta>0\), \(1/\eta\le t^{o(1)}\), with arbitrary values of the constants. Define
\[
              W(v)=F_0(\min_{D_S}v)+P(v) F_1(\min_{D_S}v).
\]
Then
\[
    \boxed{\quad |E[\mathcal J(g)\,A\{W(V)-W(h)\}]|
                                     \le l\,t^{o(1)} .\quad}           \tag{1}
\]
Uniform subpower bounds mean every fixed positive power loss with a corresponding onset at the common bounds. The kernel may vary with a common bounded supremum. The absolute value in (1) is outside the expectation.

Use T5 (1)–(2) with §2 and T6 (1)–(2) at zero charge, CELL N413 (1) at order one, J560 (1)–(2) at \(p=1\) and J589 (1)–(2). For the Gaussian example below use M587 (1),(5) with §2. The proof also gives (1) in any law with the same observations and the three properties in §2 below. This last assertion is conditional. In particular we do not import the unweighted J estimates under an exponential change of law.

## 2. Inputs actually needed

A negligible error is below every inverse polynomial. Polynomial costs on negligible failures are harmless here. The following three inputs suffice.

1. With negligible exceptions, h has subpower supremum and Lipschitz bounds, the hull includes the half ball and every radial face has scaled diameter at most a subpower. The number of vertices in any scaled direction disk of radius \(d\ge1\) is at most \(t^{o(1)}d^2\). The count and Y have polynomial moments at each fixed order. In the stated law these follow from T5 and T6, using the tangential derivative from T5 (2), its good geometry and the factorial bounds of §2. For the geometric localization used below, on these lists a ray at scaled distance larger than a sufficiently large subpower from the edge of an observed region has its actual Y when computed from the lift in the region with the half ball adjoined. All incident vertices are retained, and the smaller hull is contained in K.
2. For any deterministic \(t^\epsilon/R\le d\le t^{-\epsilon}\) with \(\epsilon>0\) fixed, and any subpower \(B\ge1\), the expected number of plane grid squares of side d meeting
\[
                 \{u\in D_S:h(u)\le\min_{D_S}h+Bd\}                   \tag{2}
\]
is at most \(t^{o(1)}\). To see this from N413, change coordinates to \(u'=Lu/R\) and height to \(Y/R\). Apply that result to the corresponding closed disk with unit coefficient and zero offset, using mesh \(d'=C B d\) for a fixed sufficiently large C. This is in its permitted range with a smaller fixed lower exponent for large t. Each occupied coarse square contributes at least \(e^{-1}\) to its W. Returning to the original grid costs at most \(O((1+B)^2)\) per square. Translated grids obey the same bound.
3. At a scaled patch radius \(t^\alpha\le D\le R t^{-\alpha}\) for any sufficiently small fixed \(\alpha>0\), use tests f as in J589 at any fixed support factor and with subpower derivative constants through order five at scale D. Let O be the unmarked lift outside the concentric scaled disk of radius \(C_8D\), for the corresponding sufficiently large fixed \(C_8\). For any jointly measurable \(U(Y/D,O)\) of subpower absolute bound, satisfying
\[
           |U(v,O)-U(v',O)|\le\int |v-v'|\,d\mu                        \tag{3}
\]
for a deterministic positive measure of subpower mass on directions, we need
\[
           |E[{\bf1}_E\mathcal J(f)U(Y/D,O)]|
                        \le t^{o(1)}\Pr(E)+{\rm negl}.                \tag{4}
\]
We use the sure event, by J560 at order one, and events E in O for which \(\Pr(E,\ Y(\text{center})<Dt^\xi)\) is negligible for a fixed \(\xi>0\), by J589. The exceptional errors here must be uniform when the height failure bound is common. These inputs concern expectations under the law. They do not require a bound at every exterior configuration.

## 3. Two radii at a time

Condition on a good realization of \(e_l\), paying negligible error by the moments and independence. For \(r=l,l/2,\ldots\), use \(v_r=\chi_r*h\), adding \(e_l\) at the initial scale only. Fix an arbitrarily small \(\epsilon>0\), less than \(1/30\) and \(\delta/10\). Stop at the first \(r\le d_*=t^\epsilon/R\), with \(r=l\) if already below. Compare consecutive profiles, and at the stop compare the current profile with h. In one comparison denote them by \(v_1,v_2\), with r the current, larger blur. At every such step
\[
       \|v_i-h\|_{\infty,D_S}\le r t^{o(1)}                            \tag{5}
\]
on good lists by the mass of the kernel and the Lipschitz bound. This holds also for the raw profile. Each \(P_i=P(v_i)\) is affine in h with deterministic linear density of bounded subpower first norm, and \(P_1-P_2\) has linear density of first norm at most \(r t^{o(1)}\) and constant of this size. In fact convolution acts on p by the reflected kernel, so the first derivative bound on p gives this estimate including across its support boundary. The constants for these assertions allow the fixed error path.

For compact nonempty \(Q\subset D_S\), put \(m_i(Q)=\min_Q v_i\), and set
\[
 W_Q=F_0(m_1(Q))-F_0(m_2(Q))
       +P_1\{F_1(m_1(Q))-F_1(m_2(Q))\}+(P_1-P_2)F_1(m_2(Q)).
\]
In particular \(W_{D_S}=W(v_1)-W(v_2)\). By (5) all \(W_Q\) are bounded by \(r t^{o(1)}\) on good lists. Whenever both minima in \(W_Q\) can be read in O, we can represent \(A W_Q/r\) on good lists by an observation of type (3) at any of the patch scales below, provided A is in O. Indeed compute exterior heights with the half ball adjoined, clip each coefficient difference divided by r at a large subpower bound and clip \(P_1,(P_1-P_2)/r\) there as well. In the variable \(Y/D\) these two readings have deterministic sensitivity measures of subpower mass since \(D/L\le1\). Use ordinary absolute variation of the densities, transported by the chart. The estimates hold for all continuous profile arguments after clipping. We only require agreement with the original integrand on the good lists.
## 4. Decomposing by the visible region

Put \(d_0=\max(r,d_*)\). Use increasing plane mesh sizes \(d_j=2^j d_0\) up to the last \(d_b\le t^{-\epsilon}\); in particular \(d_b>t^{-\epsilon}/2\) for large t. At each level take a partition of unity \(\phi_{j,z}\) indexed by \(z\in d_j\mathbb Z^2\), supported within \(3d_j\) of z, nonnegative with derivatives of order i bounded by \(C_i d_j^{-i}\). It can be obtained by dividing the translates of a fixed smooth bump by their sum at unit scale, then dilating. Use these in the chart. Retain only terms meeting the support of g. At a given level only a bounded number overlap at any point, and each patch meets boundedly many patches at the next level. All centers lie in \(D_{S/8}\) eventually. Each \(g\phi_{j,z}\), also when multiplied by an overlapping factor at level \(j+1\), is allowed in (4) with scaled size \(D=Ld_j\) and a fixed support factor. The metric in planar coordinates divided by L in lengths is uniformly comparable with the Euclidean metric, with bounded derivatives through order five, since \(L^2 S^2/t=o(1)\). These radii meet (4) with a fixed \(\alpha>0\) smaller than \(\epsilon/2\).

Take a large fixed K' exceeding \(10(C_8+10)\), and let
\[
           Q_{j,z}=D_S\setminus B^\circ(z,K'd_j),\qquad
           W_{j,z}=W_{Q_{j,z}} .
\]
These sets are nonempty. For adjacent overlapping centers z at level j and y at level \(j+1\), \(Q_{j+1,y}\subset Q_{j,z}\). Both minima for either region have exterior versions for the smaller patch, and A is exterior there. Indeed the convolution extends by at most \(2r\le2d_j\), and the distance in scaled chord is at least L times the plane distance in this chart. There remains a fixed multiple of \(Ld_j\) for local determination of the height by §2. Use that same exterior version for both regions when necessary.

By linearity and the two intervening partitions at each change of scale, \(\mathcal J(g) W_{D_S}\) is the sum of
\[
 \begin{split}
 &\sum_z\mathcal J(g\phi_{b,z}) W_{b,z},\\
 &\sum_{j=0}^{b-1}\sum_{z,y}
       \mathcal J(g\phi_{j,z}\phi_{j+1,y})(W_{j,z}-W_{j+1,y}),\\
 &\sum_z\mathcal J(g\phi_{0,z})(W_{D_S}-W_{0,z}).
 \end{split}                                                          \tag{6}
\]
Only overlapping pairs contribute. Multiplying by A and taking expectation, the first sum costs \(r t^{2\epsilon+o(1)}\) by §3 and (4) with the sure event, since the number of terms is \(O((1+S/d_b)^2)\). The remaining sums require exterior events.

## 5. Locating changes using only exterior heights

In either difference in (6), the smaller excluded disk has a larger visible set, called \(Q^+\), and the larger excluded disk gives \(Q^-\). For the last line the larger set is \(D_S\). Let \(d=d_j\) and z denote the tested patch, with \(j=0\) in the last line. The omitted part of \(Q^-\) is inside the disk of radius \(3K'd\) about z. Choose \(u_z=z+4K'd\,e_1\) in plane coordinates. It belongs to \(Q^-\) and is inside \(D_S\) for large t. Both \(h(u_z)\) and \(m^-=\min_{Q^-}h\) have versions read in O for this patch.

We claim that the difference in W is supported, up to negligible failures, on the following event in O using these versions, with a large enough common subpower B,
\[
                 E_z=\{ h(u_z)\ge\eta/2,\quad h(u_z)\le m^-+Bd\}.     \tag{7}
\]
Indeed if W changes then some \(F_j(m_i(Q))\) changes, so \(m_i(Q^-) \ge\eta\) and \(m_i(Q^+)<m_i(Q^-)\). The first inequality gives the lower bound in (7) by (5), since \(r\le t^{-\delta}\). A minimizer on \(Q^+\) for that profile lies in the omitted disk, so the Lipschitz bound on h and (5) give
\[
                h(u_z)\le m_i(Q^+)+d t^{o(1)}
                          \le m^-+d t^{o(1)}.
\]
This proves the claim without requiring identification of a winning position from O.

On good lists (7) implies \(h(z)\ge\eta/3\), since \(d\le t^{-\epsilon}\). Thus the height requirement in (4) holds, for example with \(\xi=\epsilon/2\). Also
\[
                     h(u_z)\le\min_{D_S} h+d t^{o(1)}.                \tag{8}
\]
If a global minimizer is in \(Q^-\), use (7). Otherwise it is within \(3K'd\) of z, so use the Lipschitz bound. The \(u_z\) have bounded multiplicity on a grid at scale d, including the bounded number of choices of y for each z. Hence §2 property 2 and a polynomial bound on the number of patches on failures give, at each level,
\[
                             \sum\Pr(E_z)\le t^{o(1)} .               \tag{9}
\]
This notation includes the y multiplicity where applicable.

The middle line of (6), tested against A, now costs \(r t^{o(1)}\) for the sum of absolute values of the separate expectations. In fact (4) applies using (7), with the clipped exterior representations in §3 for each W divided by r. Equation (9) pays for all patches at a level, and the number of levels is logarithmic. All representations and bounds use common negligible exceptions, including for the height condition in (4).

## 6. The innermost observations

First take a comparison before the stop. Then \(d_0=r\), the two blur radii are \(r,r/2\), and we can include the minimum on \(D_S\) as an observation of the profile in (3). For the part outside \(B^\circ(z,K'r)\) use the exterior version as above. Inside the closed disk use the actual variable \(Y/D\), where \(D=Lr\). A change from v to \(v'\) in that variable changes each of the two minima by at most
\[
                 C r\int_{|u-z|\le(K'+2)r}
                        |(v-v')(x(u))|\,\frac{du}{r^2}.               \tag{10}
\]
Indeed take the minimum of the fixed exterior reading and the infimum of the convolutions on the inner disk. Each integral kernel there is bounded by \(4\|\chi\|_\infty/r^2\), and \(h=r(Y/D)\) in this representation. The fixed error path causes no additional change. In particular (10) holds without any uniqueness or continuity assertion for a winning position. On the good lists these operations recover the exact desired minima.

After clipping as in §3, the differences of coefficients divided by r now satisfy (3) by (10), and the other factors have the same subpower bounds and sensitivities as before. Products satisfy (3) by summing the rescaled measures. Consequently (4), (7) and (9) bound the last line of (6) by \(r t^{o(1)}\) against A in expectation.

At the stop one of the profiles is raw. Here \(d_0=t^\epsilon/R\). On good lists
\[
                    |\mathcal J(g\phi_{0,z})|\le t^{2\epsilon+o(1)} .
\]
Indeed the vertex count and area terms cost \(D^2 t^{o(1)}\) by §2 with \(D=Ld_0\asymp t^\epsilon\). In the Laplacian integral subtract the value of Y at the center, using that the Laplacian has zero integral on the sphere. The oscillation costs \(D t^{o(1)}\), and the first norm of the Laplacian is subpower. Use the absolute bound for the difference of W from (5) and sum over the qualifying events by (9). The terminal line costs \(r t^{2\epsilon+o(1)}\) also in this comparison. The same calculation covers an initial l already at or below the stopping mesh.

Combining the three lines and summing the geometric radii gives \(l t^{2\epsilon+o(1)}\) plus negligible error. As \(\epsilon\) is arbitrarily small this proves (1).

## 7. A Gaussian example

For the normalized smooth radial wave of M587, use its kernel \(\chi\) and its independent \(G_l\), with \(e_l=G_l-\lambda l^4\) for a bounded real \(\lambda\). This meets §1. Indeed at unit scale the field has bounded variance and increment variance at distance \(d\le1\) bounded by \(C d\) by M587 §2. On the disk of radius \(S/l\), the Gaussian tail on the integer grid and on dyadic edges at refinement j, with thresholds \(\log^2 t\) and \((\log^2 t+j)2^{-j/4}\) respectively, gives negligible failure by a union bound over \(O((1+S/l)^2 4^j)\) edges. The threshold sum is logarithmically bounded, and increasing all thresholds by a common factor at least one gives the required moment bounds by integration. Use the continuous version and scale by l.

For example, for s in a fixed positive compact band and a probability density \(\omega\) of subpower supremum supported on \([\eta,2\eta]\) with both \(\eta,1/\eta\) subpower, the test
\[
 W(v)=\int\omega(y){\bf1}_{\{\min_{D_S} v\ge s y\}}
                       \{P(v)-s y-c\}\,dy
\]
is permitted for any scalar c of subpower size, using threshold \(s\eta\) in §1. This is a level average. There is no conclusion here for an individual discontinuous cutoff, a midpoint input in place of h, a prescribed count, or a conditional expectation at a specified exterior.

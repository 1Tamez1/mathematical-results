# TRANSFER T3 · Local angular control for a charged hull

26 December 2026. Use T2 notation on the solid unit three-ball B. Write n for a prescribed integer count or a real grand parameter (activity \(z_n=n^2/d_*\) against normalized volume \(\mu\), \(d_*=12\pi c_3/e\) in the labelled convention). K is the vertex hull and G its gauge when zero is interior. Use any measurable charge \(0\le b\le An\), with A fixed. The weight on successful lists is
\[
                            W_b(K)=\exp(-\textstyle\int_{B\setminus K} b\,d\mu).
\]
Use either the resulting prescribed or grand law. Put \(x_i=X_i/|X_i|\) for the site directions. Null sets such as a zero site can be discarded. For a direction x a support \(P_x\in\partial G(x)\) satisfies \(P_x\cdot x=G(x)\) and \(P_x\cdot X\le1\) for \(X\in K\).

## 1. Statements

Given fixed \(a,L>0\), use \(\delta=(\log n)^{-a}\), \(s=(\log n)^C/\sqrt n\) with C a sufficiently large fixed exponent. Except with probability at most \(\exp(-(\log n)^L)\), K contains \((1-n^{-\eta})B\) for a fixed \(\eta>0\), and simultaneously for all unit x,y and all supports,
\[
 \boxed{
 \begin{split}
 |P_x-P_y-(x-y)|&\le\delta(|x-y|+s),\\
 |G(y)-P_x\cdot y-|x-y|^2/2|&\le\delta(|x-y|^2+s^2).
 \end{split}}                                                          \tag{1}
\]
Every proper nonempty face has angular chord and physical diameters less than s. Every chord disk of radius \(s\le u\le2\) contains at most \(C_1 n u^2\) site directions. On these events, simultaneous deletion of any q sites separated pairwise by at least \(20s\) in direction leaves a hull \(K'\supset B/2\), with
\[
 \begin{split}
  0\le G_{K'}-G &\le C_1s^2\quad\text{on the unit sphere},\\
   0\le \log(W_b(K)/W_b(K'))&\le C_1 A n q s^4 .
 \end{split}                                                           \tag{2}
\]
The gauge change is supported on the union of chord disks of radius s centered at the deleted directions. In particular for any \(0<u\le1\),
\[
          \Pr(\min_{i\ne j}|x_i-x_j|\le u)
                 \le C_A n^3 u^2+\exp(-(\log n)^L).                    \tag{3}
\]
Empty minima are infinite. For the prescribed law, all the probability estimates also hold when the weight is \(\mu(K)^m\), \(0\le m\le An\) an integer.

For a **constant** charge and the **grand** law one has in addition
\[
     \Pr(K\subseteq H)\le \exp(-c_A n(1-\mu(H)))                        \tag{4}
\]
for every compact convex \(H\subseteq B\). In particular one may take \(K\supset (1-s)B\) at the same probability precision. If \(Y=n(G-1)\) on \(K\supset B/2\), zero otherwise, and \(\mathcal D\) is a geodesic disk on the sphere of radius \(\sqrt n\) with scaled radius \(l\le\sqrt n\), then
\[
        \Pr(\inf_{\mathcal D}Y\ge v)\le \exp(-c_A v l^2/n),
                 \qquad 0<v\le c_0 l^2.                               \tag{5}
\]
This distinction in (4)–(5) matters. The proof uses a monotone test of the ordinary sample volume and the normalization summed over counts.

We use T2 (1),(4)–(5),(10) and the tail argument there, CELL C107 (5), U382 (2), V123 §§1–4, H124 §§2–4 and G167 §§3–4. The local replacement bounds concern a prescribed list of angular windows and an original unweighted volume element. We verify the weighted comparison at the level of integrated list masses.

## 2. A deterministic whole-window deletion estimate

Work at the V123 scale r, \(h=r^2\), in coordinates \(X=(r y,1)/(1+h z)\) for positive last coordinate. Write \(D_j=\{|y|\le j\}\) for the base disks. Assume the hull of a successful list contains \((1-\varepsilon)B\) and for some affine function \(\ell\)
\[
 \sup_{D_8}|g-Q_h-\ell|\le\varepsilon,\quad
 g(y)=(G(r y,1)-1)/h,\quad
 Q_h(y)=(\sqrt{1+h|y|^2}-1)/h ,
\]
where \(\varepsilon,r\) are sufficiently small. Remove **any** of the sites based in \(D_4\), retaining all others. Then for the resulting hull \(K_0\)
\[
                            \mu(K\setminus K_0)\le C r^4 .              \tag{6}
\]
The bound does not use a radial height bound of order \(r^2\).

Indeed every contact on a face meeting a ray based in \(D_6\) has base within \(C\sqrt{\varepsilon}\) of that ray's base. For any support there, g is affine on the segment of contact bases to another contact. On \(D_8\) the Hessian of \(Q_h\) is bounded below by \(I/2\). The midpoint gap on the first unit length or any shorter segment therefore proves the assertion. A contact of nonpositive last coordinate would give segments of arbitrary length by taking nonnegative combinations on the supported cone and intersecting with last coordinate one. This is impossible by the same gap. The same argument starting at a removed vertex puts every ray over every facet incident to it within \(D_5\).

On a ray outside \(D_5\) the old outer boundary point remains in \(K_0\), by the retained incident facets. For all bases of norm six this in particular supplies retained boundary points. Their directions, together with all exterior rays, give support of \(K_0\) at least \(1/2\) in every unit direction since the excluded angular disk has radius \(O(r)\) and the retained points have radii at least \(1-\varepsilon\). Thus the new gauge is defined. In the chart its scaled version \(g_0\) agrees with g at the circle of radius six. By convexity \(g_0-\ell\) is bounded above inside the circle by its maximum on it. Since \(g-\ell\) is bounded below there, \(0\le g_0-g\le C\) on \(D_5\). The chart Jacobian \(r^4(1+h z)^{-4}\le r^4\) on the ball proves (6). In particular
\[
                      W_b(K)\le W_b(K_0)\exp(C A n r^4).               \tag{7}
\]
For every replacement K' obtained by adding any list to the kept sites inside B, \(W_b(K')\ge W_b(K_0)\).

## 3. Weighted chart estimates at prescribed count

Use the shell of C107 (5) with \(\tau<1/20\). Its failure probability under the charged law at count n is bounded above by \(\exp(C_A n^{1/3}-c n^{1-4\tau})\) by T2 §2. Let
\[
 \lambda=(\log n)^{-B_0},\quad B_0>\max(5,2a+2),\qquad
       r_j=2^{-j}n^{-\tau/2},\qquad s\le r_J<2s.
\]
Use the deterministic \(1/n\)-net of H124 §2, with \(O(n^2)\) centers. At each scale r and center, set \(N=nr^2\). Choose C large so V123 (2) holds at test tolerance \(\lambda\), with \(N\lambda^3\ge(\log n)^{L+4}+(\log n)^4\). We claim the same implication V123 (3)–(4) with both types of tests, at cost \(\exp(-cN\lambda^3)\) on this shell for the weighted prescribed law.

In fact the perturbations, list mass bounds and compatibility in V123 §§2–3 are for the unweighted integration against \(z_n\,d\mu\) with factorials. At a failure of its gain test (9), delete the sites in the recorded region \(U\subset D_4\). The estimates (10)–(12) there give, for the rounded record d and \(c_0=1/(2\pi)\), deleted mass at most
\(\exp(N(c_0d+C_2\lambda^4))\)
and admissible insertion mass at least
\(\exp(N(c_0d+2\lambda^3))\)
at counts at most \(C_2N\). The former has upper bound \(\exp(C_3 N)\) at doubled activity. These are simultaneous in the allowed tests by the finite records in V123. The only extra cost on the deleted side is (7), with logarithm \(O_A(Nr^2)\). The inserted side can use the kept weight as a lower bound. This comparison does not require the inserted list to satisfy the original geometry tests.

More explicitly, for deleted count \(p\le C_4 N\) the integrated failure bound per record is at most
\[
 \exp\big(N(C_2\lambda^4-2\lambda^3+C_A r^2)\big)
             \sum_{j\le C_2N} Z_{n-p+j}(n,b)/Z_n(n,b).
\]
The kept lists passing the insertion mass test are integrated against their kept weight, and the recovered completions identify both regions from the record U, with the factorials splitting. For \(p>C_4 N\) doubling costs at most
\[
    2^{-p}\exp(N(C_3+C_A r^2))\,Z_{n-p}(n,b)/Z_n(n,b).
\]
By T2 (1) the log ratios in the first estimate are \(O_A(N n^{-1/3})\) from above, and in the second at most \(C_A p n^{-1/3}\). Choose \(C_4\) large. Both \(n^{-1/3}\) and \(r^2\) are \(o(\lambda^4)\). The logarithms of the numbers of records in V123 are polynomial in \(1/\lambda\) plus \(O(\log n)\). Increasing C as necessary absorbs those and the count sums within \(o(N\lambda^3)\). The deterministic linearization in V123 §4 is unchanged. This proves the claimed implication including the signed tests away from contact.

Union over all scales and centers. H124 §§2–3 is a deterministic argument starting from the shell and these implications. In its notation the first-failure compactness uses the normalized error \(O(\lambda^{1/4})\), the sign condition and uniform approximation of the mollification. The Hessian telescoping (10)–(13) there uses \(J\lambda^{1/4}\to0\) and the signed bound when the minimum permits it, all available here. Thus every final and intermediate chart satisfies the affine comparison (5) there. H124 §4 through (14) gives (1) and the diameter bounds.

For the local counts, after rounding the affine term and shearing, any p chosen sites with bases in \(D_2\) of a last chart lie in a bounded box and remain in convex position, by the strict supporting forms in H124 §4. The p-site volume in the original coordinates is at most \((C r^4/p)^p\), since the sheared box is enclosed in a fixed ball, \(P_p\le(C/p)^p\) by U382 (2), and the Jacobian before shear is bounded by \(r^4\). The number of records of affine terms is polynomial by V123 (6). Apply (7) for these p deletions, using the final affine chart comparison. The charged probability per frame and record is at most
\[
  e^{C_A n r^4}\binom np\frac{P_{n-p}[b]}{P_n[b]}
              (C r^4/p)^p
     \le e^{C_A n r^4+C_A p n^{-1/3}}
                    (C n r^2/p)^{2p}
\]
by T2 (1), with \(r=r_J\). Choose \(p=\lceil C_5 n r^2\rceil\) for a sufficiently large constant. Summing and covering disks as in H124 §4 proves the local count assertion.
## 4. Deletion on the mesh, and the other laws

We give the deterministic argument for (2). Take a unit ray y. If its direction is farther than s from all deleted sites, the old boundary point remains by the face diameter bound. Otherwise consider four unit directions at chord distance \(4s\) from y, two opposite pairs of tangent displacements along an orthonormal tangent frame. The old radial points at these directions survive, since the four directions are each farther than s from the deleted sites by the separation assumption. Their positive cone contains y. More precisely, writing them as \(y_j\), their sum is \(4(1-8s^2)y\). Use coefficients \(\gamma_j=1/[4(1-8s^2)]\). The retained hull contains a radial point at y of radius \((\sum_j\gamma_j G(y_j))^{-1}\), by the corresponding convex combination. By (1),
\[
                \sum_j\gamma_j G(y_j)
                 \le P_y\cdot y+C s^2=G(y)+C s^2 .
\]
This construction in all directions implies the half-ball inclusion and the gauge bound. The changed directions have area fraction \(O(qs^2)\), and radial cubes differ by \(O(s^2)\). Integration gives (2).

To prove (3) at prescribed n, choose an ordered close pair and integrate the first point last. On the good event the weight is at most \(\exp(C_A n s^4)\) times the weight without this point, and the remaining list is successful. Its mate imposes a cap of \(\mu\)-mass at most \(C u^2\) on the first point. Sum over labels and use \(P_{n-1}[b]/P_n[b]\le C_A n\) by T2 (1). The bound follows since \(n s^4=o(1)\). For the prescribed weight \(\mu(K)^m\), the numerator of any event is bounded by the exponential version with \(b=m\), and the ratio of normalizers tends uniformly to one by T2 (10).

Under the grand law at real n, counts outside \([n/2,2n]\) have probability at most \(e^{-c n}\). Indeed the unweighted estimate of T2 §2 applies also at real n, by the same Stirling bounds and adjacent ratios at the two ends. Alternatively, compare \(\log Z_j(n,0)=2j(1+\log(n/j))+O(j^{1/3}+\log(2+j))\) for \(j\ge1\) by U382 (2), and sum the remote series using this upper bound. The normalizer loses at most \(O_A(n^{1/3})\) in logarithms by (4) of T2 and Jensen at \(\lfloor n\rfloor\). For each remaining count i use the prescribed estimates with charge bound \(2Ai\). Increasing the exponent C, using accuracy power \(a+1\) and failure power \(L+2\) first, and decreasing \(\eta\) below \(2\tau\), makes the shell, support, face and count conclusions uniform at the common parameters. Reapply the deterministic deletion argument on this common geometry. The same mixture proves (3). In each of the changes of law the stronger initial failure power absorbs any fixed factors.

## 5. Grand restrictions at constant charge

Use an arbitrary body H of positive volume, with normalized volume on H, and write \(Z_H(z,b)\) for the corresponding grand sum, z against this probability, \(b\ge0\) a scalar multiplying the fraction missing from H. If \(U_j\) is the hull volume fraction of j ordinary draws in H, zero for the empty list, then
\[
          Z_H(z,b)
           =e^{-b}\sum_{j\ge0}\frac{z^j}{j!}
                             E_H \exp(-(z-b)U_j).                     \tag{8}
\]
Indeed splitting labels into vertices and the remaining sites as in G167 (7) gives the interior sum \(\exp(z U)\) with U the volume fraction of the selected vertex hull, canceling the term \(\exp(-z U)\). This holds also for lower-dimensional hulls. For \(0\le b\le z\) the test in (8) is nonincreasing, so the ordinary stochastic comparison proved in G167 §4 gives \(Z_H(z,b)\le Z_B(z,b)\).

For \(H\subseteq B\) put \(p=\mu(H)\). The grand probability of confinement at \(z=z_n\) satisfies
\[
 \Pr(K\subseteq H)
   =e^{-b(1-p)}\frac{Z_H(pz,pb)}{Z_B(z,b)}
   \le e^{-b(1-p)}\frac{Z_B(pz,pb)}{Z_B(z,b)}
   \le\frac{Z_B(pz,b)}{Z_B(z,b)} .                                    \tag{9}
\]
The first step uses \(b\le An\le z\) for large n. The last uses \(1-p+pD\ge D\) for a missing fraction \(D\in[0,1]\). The final bound holds for \(p=0\) as well, since then only the empty list contributes. For activities between \(z/2\) and z the mean count is bounded below by \(c_A n\) by the grand concentration in §4 applied throughout the band. It is the derivative of \(\log Z_B\) in log activity. Integrating down to \(\max(p,1/2)z\) and using monotonicity below that gives (4).

If \(K\not\supset (1-s)B\), some cap of height \(s/2\) from a fixed chord net of mesh \(s/4\) is empty by separation. The cap has fraction at least \(c s^2\). Use (4) and sum over a net of size \(O(s^{-2})\), increasing C if needed.

Finally let \(\theta=l/\sqrt n\le1\), and take a smooth nonnegative cutoff \(\psi\le1\) supported in the corresponding unit-sphere geodesic disk of radius \(\theta\), equal to one on the half disk, with unit-metric second derivatives \(O(\theta^{-2})\). For \(v\le c_0 l^2\) the positive homogeneous extension of \(1+(v/n)\psi\) is convex. Indeed its tangent Hessian on the unit sphere is the covariant Hessian of this function plus its value times the metric, positive for small \(c_0\). The radial direction is in the Hessian kernel by homogeneity, and convexity on lines through zero follows from positivity. The sublevel body of height one is in B and loses at least \(c(v/n)\theta^2\) in volume fraction by radial integration. The event in (5) forces containment there by gauge comparison. Apply (4).

The charge comparison (7) is local even for discontinuous b. The global confinement argument instead uses scalar volume and positivity of the coefficient \(z-b\) in (8). No concentration after division by an exponentially small fixed-count mass is used to infer (1)–(3).

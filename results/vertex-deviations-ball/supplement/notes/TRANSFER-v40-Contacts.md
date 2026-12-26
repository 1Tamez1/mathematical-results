# TRANSFER T40 · A contact law for the upper tail of the vertex count

26 December 2026. A local displacement gives a sharp occupation probability, retaining a height profile, in the sample conditioned on a large vertex count. For a fixed number of vertices the facet term is an expectation one count lower. We use repeated one-step inequalities to control it, without assuming that conditioning preserves a local motion identity. We also obtain a small-height bound for the conditional force calculation.

## 1. Setting and conclusions

In the solid unit three-ball \(\mathbb B\) put \(v=4\pi/3,\ w=e/(v\,12\pi c_3)\) in the labelled convention, \(K\) the hull and \(U=|K|/v\) the volume fraction. Take \(t\to\infty,\ R=t^{1/3}\). We use any of the following laws.

* In the iid experiment take \(N\ge k\) independent uniform volume sites, \(N/k\le 1+A\), and condition either on exactly k or on at least k hull vertices. Use \(t=k,\ q=N/k\).
* At integer t condition t uniform sites on all being vertices, and weight the law by \(U^{p}\), \(p=at\), normalizing. Use \(q=1+a\).
* In the successful grand law on vertex lists with count factorials at intensity \(w t^2\,dy\) against ordinary volume, t real, use the additional weight \(e^{-at(1-U)}\), normalizing. Again \(q=1+a\).

In the last two cases \(-1+(\log t)^{-B}\le a\le A\), with A and B fixed positive. All probabilities in the conclusions refer to the indicated conditioning and normalization. Test only hulls and vertices. Let
\[
  Y(x)=t(G_{\operatorname{conv}(K,\mathbb B/2)}(x)-1),\qquad
  D_b=\{x\in\mathbb S^2:\sqrt t\,|x-o|\le b\},\qquad m_b=\min_{D_b}Y
\]
for a deterministic pole o. Here G denotes the gauge. The adjoined half ball makes Y continuous and avoids artificial zeros on exceptional lists. Write \(E_b(h)\) for existence of a vertex y with
\[
           y/|y|\in D_b,\qquad t(1/|y|-1)\le h .
\]
Ignore null zero sites. For fixed \(0<\alpha<1/3,\ C\ge1,\ \delta>0\), uniformly for
\[
             t^\alpha\le b\le C R,\qquad 0<h\le t^{-\delta} b ,
\]
there is an \(\eta>0\) such that
\[
 \boxed{
 \begin{split}
       \Pr(E_b(h))&=\frac{3q h b^2}{4t}(1+O(t^{-\eta})),\\
       \Pr(m_b\le h)&=\frac{3q h b^2}{4t}(1+O(t^{-\eta})).
 \end{split}}                                                            \tag{1}
\]
In particular at \(N=2k\) the common leading term is \(3hb^2/(2k)\). The positive h can be arbitrarily small.

Let \(r_*\) be the largest sampled radius with direction \(o_*\), assigned using only vertices, and \(\widehat Y\) the same height from \(K/r_*\) with the half ball then adjoined. On empty lists set \(r_*=0\), take a fixed default profile, and exclude these lists from \(\{o_*\in D_b\}\). For every real test \(\Phi\) on continuous functions on the whole sphere with absolute value and supremum-norm Lipschitz constant at most one, \(0\le u\le1\), one has for \(\mathcal E=E_b(h)\) or \(\{m_b\le h\}\),
\[
 \boxed{\quad
 E[\Phi(Y/b){\bf1}_{m_b\le uh}\mid\mathcal E]
           =u\,E[\Phi(\widehat Y/b)\mid o_*\in D_b]+O(t^{-\eta}).
 \quad}                                                                  \tag{2}
\]
The right hand side uses the respective original probability law and size. Thus the normalized small depth is asymptotically uniform jointly with this profile comparison. No limiting law for the divided profiles is assumed. The estimate does not count how many vertices meet the condition.

At a single deterministic direction,
\[
 \boxed{\quad
     \frac{h^3}{t(\log t)^{C'}}\le\Pr(Y(o)\le h)
                          \le \frac{h^3(\log t)^{C'}}t ,
                \qquad 1\le h\le C R .
 \quad}                                                                  \tag{3}
\]
The same bounds with enlarged powers hold for the missed-volume clock \(t(1-r_K(o)^3)/3\) and the true gauge height on half-ball inclusion, using the zero conventions of T5–T7. All subscripted constants and powers may depend on fixed parameters. Tildes permit fixed logarithmic losses, and negligible means smaller than any inverse power.

Use T1 (1) with §2, T2 (1) at zero, T5 (1)–(4) with §2, T6 (1)–(2), T16 (2)–(4), T17 (1),(3), T18 (1) with §§2–3, T35 (1),(3),(6)–(7) with §§2–4, and CELL F566 (1) with §2. For the unweighted precedents see CELL O332 (1)–(2) and H333 (1)–(2) on fixed critical disks and profiles there. We use the elementary disk inclusions and radial comparison idea of O332 §2 and the divided-list test of H333. Their laws and estimates for a fixed disk do not imply (1)–(3) with the charge. The power gap in h here does not cover every little-oh range of O332.
## 2. Motion at a fixed power

Put \(A_j(p)=E[{\bf1}_{\{\rm success\}}U^p]=P_j L_j(p)\) for j iid sites, success meaning convex position. Write \(E_{j,p}\) for the corresponding normalized law on j vertices. By the label split T1, given exactly j vertices in the N-site experiment, the vertex list has this law for \(p=N-j\). The upper count condition is its mixture over \(k\le j\le N\) with the actual conditional probabilities.

For a real \(C^1\) velocity V defined near the ball, use \(V_\partial(x)=x\cdot V(x)\) on the sphere and
\[
       C_V=w t^2\int_{\partial K}
          (V(y)-\mathcal L_K V(y))\cdot n_K(y)\,dS(y),
\]
with outer normal and affine interpolation on triangular facets, using zero off full dimension or at null degeneracies. As in F566 move all vertices with velocity V for \(D_V\). Take H bounded and Lipschitz for Hausdorff distance on nonempty hulls in the ball, with any finite value at the empty hull. Each finite random list lies strictly in the ball almost surely, so the derivative only uses those hulls. Then
\[
 \boxed{
 \begin{split}
 3(j+p)E_{j,p}[V_\partial(o_*)H(K/r_*)]
   ={}& E_{j,p}\!\left[D_V H+
         H\left(\sum_{\rm vertices}\operatorname{div} V+
                            p\,D_V U/U\right)\right]\\
      &+\frac{j A_{j-1}(p)}{w v t^2 A_j(p)}
                                   E_{j-1,p}[H C_V].
 \end{split}}                                                            \tag{4}
\]
We use (4) for \(j\ge5,\ p>4-j\). The \(p=0\) volume term is zero.

In fact apply F566 (1) with zero count factors, multiplying H by \((U+\epsilon)^p\), \(\epsilon>0\). Vary the constant w of that formula by a positive factor z, keeping V and all test data fixed. Multiply by the grand normalizing sum, then take the coefficient of \(z^j\). This is legitimate by factorial convergence for the bounded Lipschitz test at fixed parameters. All terms except \(C_V\) keep count j. Its explicit extra factor z leaves count \(j-1\), giving the prefactor in (4) after division by the mass at j and after passing to the limit. The limit follows by finiteness of \(A_{j-1}(p)\), \(A_j(p)\) and \(A_j(p-1)\) by the inverse threshold in T18, using the bounded displacement derivative of U and the product rule. The divided volume is at least U. For the left hand side let \(s=r_*^3\). Before weighting it has density \(j s^{j-1}\), independent of the divided configuration by F566 §2. The factor \(U^p=s^p U(K/r_*)^p\) changes that density to \((j+p)s^{j+p-1}\) and leaves independence under the power law. In particular integration of the *undivided* weight instead of the divided one introduces \(j/(j+p)\). This proves (4).

We use the scale t from §1, even in each iid mixture component. For all prescribed initial counts j above, \(t\le j\le(1+A)t\). We also allow successive reductions by up to \((\log t)^2\) in j, leaving t and p unchanged. For all these counts, denoting the running count still by j, we have \(j\asymp t\), \((j+p)/t\gg (\log t)^{-B}\) and \(p/j\) in the band of T18 after enlarging its fixed parameters. In particular
\[
 \frac{j A_{j-1}(p)}{w v t^2 A_j(p)}=O(1),
        \qquad
       A_j(p-1)/A_j(p)=O(1).                                           \tag{5}
\]
For the first assertion T2 (1) gives \(P_{j-1}/P_j=O(j)\). By T17 (3) and T18 (1),
\[
             \log L_j(p)=F(j,p)-F(j,0)+\widetilde O(j^{-1/3})
\]
with F the log grand sum at activity \(w v j^2\) and fixed missing-volume charge p. Between \(j-1\) and j both functions have bounded derivative in size at the indicated fixed charge, since the derivative is \(2E M/\text{size}\) with M the grand count, by T17 (1). This proves the claimed ratio bound. For the second assertion one can use the derivative estimate of T18 (1) over one unit of p.

All the geometry bounds of T5, T6 and T16 needed below hold outside negligible probability in these prescribed laws as well as in the grand law. To see the transfer, at the running count j pass first to the grand law at size j and charge p conditioned on \(M=j\) at cost \(O(\sqrt j)\) by T17 (3). On \(-j\log U\le j^{1/3}(\log j)^{C_0}\) the normalized change to \(U^p\) is bounded by T18 §§2–3. The complementary region has negligible probability for sufficiently large \(C_0\) there. This applies also at power \(p-1\), so exceptional expectations with an additional \(U^{-1}\) are negligible by (5), using the common good event for the geometry. We use the T6 allocation in the form comparing the vertex sum to M times the area probability integral, with discrepancy \(\widetilde O(1+b)\) for bounded smooth tests at scaled radius b with scaled Lipschitz constant \(O(1/b)\). This follows from its partition and the count bound on the enlarged disk, since angular distances in the two scaled metrics are comparable. The scaled Lipschitz constant of Y, face diameters and differences of incident directions from their normals in the scaled metric are logarithmically bounded, and \(\sup Y\le\widetilde O(R)\).

For grand expectations use T35 (1) without count factors. Thus in (4) replace \(j+p\) **inside** the expectation by \(M+atU\), \(p\,D_V U/U\) by \(at\,D_V U\), and the last term by \(E[H C_V]\) at the same grand law. T35 (6) gives \(M+atU=qt+\widetilde O(\sqrt t)\) except on negligible probability, with polynomial moments to dispose of such failures.
## 3. Displacing a disk

First take \(t^\alpha\le b\le CR\). Use a smooth nonnegative bump in the horizontal plane, equal to one for \(|x|\le(1+\varepsilon)b\), zero from \((1+2\varepsilon)b\), with values at most one. For clarity write it as \(\psi(x/b)\), with profile derivatives through order five bounded by \(C_i\varepsilon^{-i}\) by a fixed cutoff. Take \(\varepsilon=t^{-\kappa}\) with \(\kappa>0\) sufficiently small below. Use the T35 velocity at pole o in \(x=\sqrt t P y,\ d=t(1-o\cdot y)\), with P the orthonormal horizontal projection, \(p_0(x)=b\psi(x/b)\):
\[
            (\dot x,\dot d)=\zeta(d/t)(-\nabla p_0,\,2p_0-x\cdot\nabla p_0).
\]
Here \(\zeta\) is one through \(1/4\), zero from \(1/2\), with fixed smooth transition. The fixed bump estimates of T35 §§3–4 apply with a loss of at most \(\varepsilon^{-5}\) as follows. On the geometry of §2,
\[
 \left|\sum_{\rm vertices}\operatorname{div} V\right|
       +|C_V|+t|D_V U|\le \widetilde O(\varepsilon^{-5}).                \tag{6}
\]
Indeed on contributing upper facets of slope A in the displayed coordinates, \(|A-x|\) and projected diameters are logarithmically bounded since \(b^3/t=O(1)\). On the upper graph the normal formula for the facet term uses interpolation of \(2p_0+(A-x)\cdot\nabla p_0\), whose Hessian is \((A-x)\cdot D^3 p_0\). The error on a triangle is \(\widetilde O(\varepsilon^{-3} b^{-2})\) by affine interpolation. Integrate over scaled area \(O(b^2)\). The integrated interpolated normal term for \(tD_V U\) costs \(O(\varepsilon^{-1}b^3/t)\) up to logarithms. For the site divergences, replace \(-\Delta p_0\) by its evaluation at the projected direction at cost \(\widetilde O(\varepsilon^{-3} b t^{-2/3})\). The vertex discrepancy of §2 costs \(\widetilde O(\varepsilon^{-3})\), and the area integral costs \(O(\varepsilon^{-2} b^3/t)\) since \(\int\Delta p_0=0\). These arguments also give (6) at fixed positive transition width when \((\log t)^P\le b\le CR\) for any sufficiently large fixed P. The logarithmic powers in the bounds can be chosen independently of P and \(\varepsilon\) in these ranges.

For the narrow transition take \(\kappa<\min(\alpha/4,1/6)\). On every ray in \(D_b\) all incident vertices lie on the plateau since \(\varepsilon b\) exceeds the logarithmic diameter. The height speed there is \(2b(1+\widetilde O(t^{-1/3}))\). Indeed in the formula of T35 §3 every node contributes exactly \(2b\) multiplied after interpolation by
\((o\cdot n_K)/(r^2 n_K\cdot\theta)\)
at the ray \(\theta\) of radius r. This factor differs from one by \(\widetilde O(b^2/t+t^{-2/3})\). On the whole sphere the absolute speed is \(O(b)\), since \(|A-x||\nabla p_0|\le\widetilde O(\varepsilon^{-1})=o(b)\). The inner estimate and the global bound hold also at fixed transition width down to the logarithmic lower scale just described. The limiting one-sided difference quotients obey the same uniform bounds, by the finite face argument in T35 §3. They apply to the minimum and to any bounded one-Lipschitz observation \(\Phi(Y/b)\), whose speed is bounded by an absolute constant. The adjoined convention permits these Lipschitz tests in (4) and T35 (1).

At a sphere point z in the active patch set \(z_3=o\cdot z,\ X=\sqrt t Pz/b\). Exactly
\[
           -V_\partial(z)=\frac bt\big(2z_3\psi(X)
                              +(1-z_3)X\cdot\nabla\psi(X)\big).
\]
Consequently on \(D_b\) this is \((2b/t)(1+O(b^2/t))\). It vanishes outside \(D_{(1+3\varepsilon)b}\) for large t, with magnitude at most \(C b/t\) everywhere since \(b^2/t=o(\varepsilon)\). The angular probability of \(D_b\) is exactly \(\sigma_b=b^2/(4t)\), and the annulus has probability \(O(\varepsilon\sigma_b)\). With the fixed-width bump we only need the same size bound and support in a fixed multiple of \(D_b\).

## 4. Recursion for the contact

Fix a power lower bound \(t^{-D_0}\le h\) for now, with \(D_0>0\) arbitrary and fixed. We can replace \(\delta\) in the upper bound by any smaller positive constant, so fix \(0<\delta<\alpha/2\) by decreasing it if necessary. Choose
\[
                 0<\kappa<\min(\alpha/4,1/6,\delta/12).
\]
In each running prescribed law write \(P_j(h)=\Pr_{j,p}(m_b\le h)\) just in this section. For the grand law omit the subscript. Apply (4) to
\[
                      H=(h-m_b)_+\Phi(Y/b).
\]
Apply (4) at continuity points of the scalar distribution of \(m_b\) in every one of the finitely many running laws. On the good geometry the cap derivative just computed applies, and the derivative of H has the expansion
\[
      D_V H=-2b\,{\bf1}_{m_b<h}\Phi(Y/b)
             +O\!\left((b\,\widetilde O(t^{-1/3})+h)
                                              {\bf1}_{m_b<h}\right).
\]
This follows from the one-sided bounds even at multiple minimizers. All final inequalities extend by monotone approximation of h from above with dominated convergence for the bounded multiplier. At range endpoints enlarge the upper and lower ranges by factors two for the proof.

First use \(\Phi=1\). On the right of (4), the score times H and the facet integral times H are bounded in absolute expectation by
\(\widetilde O(\varepsilon^{-5}) h(P_j(h)+P_{j-1}(h))\)
plus negligible error, by (5)–(6), the moment transfer for exceptional lists and the bounded displacement derivative of volume. All derivative and value bounds outside the good geometry cost at most fixed polynomials with the indicated inverse-volume convention. The boundary term has magnitude at most \(C b h \sigma_b\), by rotation, since \(j+p=O(t)\). In the grand law use the formula at the end of §2, paying for the same-count probability only. Hence after absorption
\[
       P_j(h)\le C h\sigma_b+t^{-\delta/2}P_{j-1}(h)+{\rm negl},
                           \qquad P(h)\le C h\sigma_b+{\rm negl}.        \tag{7}
\]
In deriving (7) the constants are uniform throughout the reduction range. Iterating through any sufficiently large fixed number of steps depending on \(D_0,\delta\) bounds both \(P_j(h)\) at the initial count and \(P_{j-1}(h)\) by \(C' h\sigma_b\). For the grand law the displayed estimate suffices.

Restore the arbitrary test. On \(\{o_*\in D_b\}\) the divided minimum is zero. Its boundary multiplier is \(j+p=qt\) at each prescribed initial count. For the grand law use \(M+atU=qt+\widetilde O(\sqrt t)\) off negligible exceptions, including on the event \(o_*\in D_b\). The annulus cost is \(O(\varepsilon b h\sigma_b)\) by rotation against the invariant absolute multiplier, and the empty-list probability is negligible. Thus the left hand side of (4), or its grand version, equals
\[
        -6q b h\,\sigma_b E[\Phi(\widehat Y/b)\mid o_*\in D_b]
             +O\!\left((\varepsilon+\widetilde O(t^{-1/3}))
                                                     b h\sigma_b\right)
             +{\rm negl}.
\]
Insert the derivative expansion and (7). Since \(q\ge(\log t)^{-B}\), after dividing by \(-2b\) we get for some \(\eta>0\)
\[
 \left|E[\Phi(Y/b){\bf1}_{m_b\le h}]
        -3q h\,\sigma_b E[\Phi(\widehat Y/b)\mid o_*\in D_b]\right|
                      \le C' qh\sigma_b\,t^{-\eta}.                     \tag{8}
\]
One may take \(D_0=2\) for (8) below. All constant-factor changes of b in the stated scale range are permitted after enlarging its fixed parameters. In the iid mixture the probability of \(o_*\in D_b\) is \(\sigma_b\) in each component, and \(j+p=N\) throughout. Hence (8) holds directly for either iid condition.
## 5. Sites and arbitrarily small heights

For \(0<h<t\) with \(b>\sqrt{2h}\), we have the exact inclusions
\[
           E_b(h)\subseteq\{m_b\le h\}\subseteq E_{b+\sqrt{2h}}(h),
       \qquad
           \{m_{b-\sqrt{2h}}\le h\}\subseteq E_b(h).                    \tag{9}
\]
As in O332 §2 the convex support in the witnessing direction is at least \((1+h/t)^{-1}\). Since this exceeds \(1/2\), some actual vertex has at least that projection and its scaled chord from the witness is at most \(\sqrt{2h}\). This proves the nontrivial inclusions with the adjoined half ball and no geometry exception. In our range \(\sqrt{2h}/b=O(t^{-(\alpha+\delta)/2})\). Thus (8) at slightly altered radii with the constant test proves (1) down to \(h_0=t^{-1}\), decreasing \(\eta\) as needed. When adjusting b we can decrease \(\delta\) again or just allow the fixed upper factor two in §4.

Let \(0<h<h_0\). Set
\[
       D_h^*=\{o_*\in D_b,\ t(1/r_*-1)\le h\},
\]
interpreted as false on empty lists. Conditional on the nonempty divided list including its count, write \(x=t(1/r_*-1)\). For prescribed counts its density near zero is
\[
       3(j+p)t^{-1}(1+x/t)^{-3(j+p)-1}.
\]
In the grand case, with count n and divided volume \(U_0\), the conditional density \(p_*(x)\) satisfies
\[
 \frac{p_*(x)}{p_*(0)}
       =(1+x/t)^{-3n-1}
             \exp\{a t U_0[(1+x/t)^{-3}-1]\},\quad
 p_*(0)=\frac3t E[M+atU\mid\text{divided list including count}].
                                                                         \tag{10}
\]
This follows from T35 §2 by integrating the derivative of \(s^n e^{atU_0 s}\) for \(s=r_*^3\). In both laws for counts \(n\le C_0 t\) with any sufficiently large fixed \(C_0\), the density on \([0,h_0]\) equals its value at zero times \(1+O(h_0)\), uniformly even for negative a. For larger grand counts it is bounded throughout this interval by \(C(1+n/t)\) using (10) and the upper bound on the exponential factor. By T5, T6, T16, T17 and the count moments the total contribution of these counts below h is h times a negligible error. In particular
\[
         \Pr(D_h^*)=3 q h\sigma_b (1+O(t^{-\eta}))
\]
by rotation and the expectation of \(M+atU\). This estimate for the greatest direction also holds with the multiplier \(\Phi(\widehat Y/b)\) on the left and its conditional mean given \(o_*\in D_b\) on the right, with absolute error \(O(q h\sigma_b t^{-\eta})\). For the grand version, replace the conditional density at zero in the average by first using the expectation in (10), and then T35 (6). The reciprocal depth x adds at most \(2x\) to each divided height after adjoining the half ball, by the inclusions of the current augmented hull between the divided one and its \(r_*\)-dilate. Hence the same comparison holds with \(\Phi(Y/b)\) on the left.

To obtain the matching upper bound, given the divided list, \(E_b(h)\) requires
\[
      0\le x\le \frac{h-d}{1+d/t},\qquad
       d=\min_{\widehat y:\,\theta_y\in D_b}t(1/|\widehat y|-1),
       \qquad \widehat y=y/r_* ,
\]
where the minimum is over divided vertices and the event is empty if the minimum is missing or exceeds h. The allowed interval has length at most \(h/h_0\) times the corresponding length for \(h_0\), since \(d\ge0\). Thus
\[
        \Pr(E_b(h))\le(1+O(h_0))(h/h_0)\Pr(E_b(h_0))+h\,{\rm negl}.
\]
Use the preceding estimate at \(h_0\) and the lower inclusion \(D_h^*\subseteq E_b(h)\). This proves the first line of (1). Apply (9) at the enlarged b to prove the second. In particular \(\{m_b\le h\}\setminus D_h^*\) has probability \(O(qh\sigma_b t^{-\eta})\) for these small h. The multiplier comparison on \(D_h^*\) now proves (8) for all remaining h.

Apply (8) at \(uh\) for \(u>0\). At zero the corresponding event is null since all radii are strictly less than one almost surely. Under \(\mathcal E=E_b(h)\), intersecting with it instead of \(\{m_b\le h\}\) changes the numerator by at most \(O(q h\sigma_b t^{-\eta})\) by (1),(9). Dividing by the respective probability in (1) proves (2). All errors are uniform in the indicated multiplier class.
## 6. A pole rather than a disk

For \(1\le h\le CR\) take first \(b=h(\log t)^P\) with P a sufficiently large fixed power and with \(b\le R\). Use a fixed-width bump in §3 and the same test as in §4 with \(\Phi=1\). On the cap the positive height speed is at least b, and (6) costs a fixed logarithmic power independent of P once the plateau contains the required incident vertices. Equations (4)–(5) give
\[
           P_j(h)\le C h b^2/t+\tfrac12 P_{j-1}(h)+{\rm negl},
         \qquad P(h)\le C h b^2/t+{\rm negl}
\]
by choosing P larger than the fixed losses. All assertions hold at continuity points with b fixed and threshold varied slightly if necessary. Iterating through \(\lceil 10\log t\rceil\) counts absorbs the terminal remainder. Since \(Y(o)\le h\) implies \(m_b\le h\), this proves the upper bound. When \(h(\log t)^P>R\) use the trivial probability bound. This proof includes any fixed enlargement of the range to \(c_0\le h\le C R\) for \(c_0>0\).

For the lower bound first take the cap of radius R. Use the same test \((h/2-m_R)_+\), but choose the motion with \(p_0(x)=R\psi(x/R)\) supported in the half disk, \(\psi\) a fixed smooth nonnegative cutoff equal to one on the quarter disk. It has derivative bounds as in (6) and absolute height speed \(O(R)\). Its entire boundary support is in \(D_R\), where the **divided** test is \(h/2\) whenever the largest direction is there. By the exact boundary velocity in §3 the angular integral of \(-V_\partial\) is at least \(c(R/t)(R^2/t)\), since the quarter-disk plateau contributes a fixed fraction and the possible negative part is smaller by \(O(R^2/t)\). The invariant boundary multiplier has mean at least \(c q t\), in the grand case by (6) of T35. Thus the absolute boundary term is at least \(c q h\), since \(R^3=t\). The derivative and score on the right have absolute expectation at most
\[
      C R\,\Pr(m_R\le h/2)
          +\widetilde O(h)\big(\Pr(m_R\le h/2)+\Pr_{\rm prev}(m_R\le h/2)\big)
          +{\rm negl},
\]
using the preceding-count law for \(\Pr_{\rm prev}\) in (4), or the same law in the grand case.

For a lower bound it suffices to replace h in the entire argument by \(h'=h/(\log t)^{P'}\), with \(P'\) a sufficiently large fixed power. At threshold \(h'/2\) the fixed-width recursion at radius R gives
\[
             \Pr_{\rm prev}(m_R\le h'/2)+\Pr(m_R\le h'/2)
                                       \le C h'/R .
\]
Indeed \(h'\ge(\log t)^{-P'}\) still allows the same number of reduction steps, or just apply (7) with its coefficient replaced by \(1/2\). The score errors at this threshold are \(o(q h')\) by choosing \(P'\) above the score losses and the inverse gap power. This proves \(\Pr(m_R\le h'/2)\ge c q h'/R\).

On good geometry a point attaining that minimum gives a disk of scaled radius \(h'/(\log t)^{C_1}\) in \(D_{2R}\) on which all heights are at most \(h'\), by the scaled Lipschitz bound and \(h'=o(R)\). Its area is at least \(c(h')^2/(\log t)^{2C_1}\). Take the expected area in \(D_{2R}\) and use isotropy to obtain the lower bound of (3) after enlarging logarithmic powers. This holds in each mixture component with the same constants. Finally on half-ball inclusion \(t(1-r^3)/3\) and \(t(1/r-1)\) are comparable by absolute constants, so the extension of (3) follows by fixed changes of the thresholds and negligible costs on failures.

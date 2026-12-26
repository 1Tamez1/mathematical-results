# TRANSFER T1 · Conditional volume, a transition window and the entire upper tail

26 December 2026. All logs are natural. Write \(V_N\) for the number of hull vertices of \(N\) iid uniform points of the solid unit three-ball. Let \(P_k=\Pr(V_k=k)\), \(Q_k\) be the conditional law of the \(k\) points given this event, \(U=U_k\) their hull volume fraction, \(D_k=1-U_k\), \(\mu_k=E_{Q_k}U_k\), \(m=N-k\), and \(L_k(m)=E_{Q_k} U_k^m\). The extra \(m\) points are unconditioned uniform draws before imposing \(V_N=k\). The parameter \(k\) is always the actual integer. Write \(h_*>0\) for the stationary mean in CELL U382, and \(F(k)\) for the independently specified four-size equivalent of CELL G689 (4). In particular all subscripts refer to the number of vertices unless expressly stated otherwise.

## 1. Statements

Uniformly for \(k\to\infty\), \(0\le m\le A k\) for any fixed \(A>0\),
\[
 \Pr(V_N\ge k)=\Pr(V_N=k)\big(1+O_A(m k^{-5/3})\big),\qquad
 \Pr(V_N=k)=\binom Nk P_k L_k(m).                                      \tag{1}
\]
The first assertion uses a deletion estimate valid for general sampling laws. For every fixed \(A>0\) and some \(\delta>0\), uniformly for \(0\le m\le A k^{2/3}\log k\),
\[
 \log L_k(m)=-3h_*m k^{-2/3}+O_A(m k^{-2/3-\delta}),\qquad
 \Pr(V_N\ge k)\sim\Pr(V_N=k)\sim
        \binom Nk F(k)\exp(-3h_*m k^{-2/3}).                            \tag{2}
\]
Consequently the weight tends to one for \(m=o(k^{2/3})\), to \(\exp(-3h_*s)\) for \(m/k^{2/3}\to s\) finite, and to zero when \(m/k^{2/3}\to\infty\), even without bounding \(m/k\).

There is a second, distinct obstruction to replacing \(L_k(m)\) by \(\mu_k^m\). For \(m/k^{5/6}\to s\) finite,
\[
 \liminf L_k(m)/\mu_k^m\ \ge\ \exp(h_* s^2/2).
\]
For \(m/k^{5/6}\to\infty\),
\[
 \frac{\log L_k(m)-m\log\mu_k}{m k^{-5/6}}\longrightarrow+\infty,\qquad
 k^{5/6}(U-\mu_k)\longrightarrow+\infty
                      \ \text{in probability under } U^m Q_k/L_k(m).   \tag{3}
\]
For \(m=k\) in particular,
\[
 \log L_k(k)\ge -(3h_*+o(1))k^{1/3},
 \qquad \frac{\log L_k(k)}{\log k}\longrightarrow-\infty.              \tag{4}
\]
The first nonzero proportional log term is not identified here. A relative asymptotic on the smaller window does not justify extrapolation to that regime.

Use CELL V355 (2) and §4 (5), U382 §1 and (4), V404 (1) at order one and (2)–(3), P688 (2), G689 (4) and S702 (1), with the hypotheses in the result lock. In particular no exponential moment bound is assumed. The signed averages behind P688 are not differentiated.

## 2. Counting, normalization checks and exact common scale

For \(k\ge4\), the points are almost surely in general position. Each possible set of \(k\) vertex labels gives disjoint events up to null sets. For a chosen set, it must be in convex position, after which all remaining points must lie in its hull. Independence gives the second identity of (1). In particular \(m=0\) gives \(P_k\), and \(m=1\) gives \((k+1)P_k\mu_k\). At \(N=5\), any four points span a nondegenerate tetrahedron almost surely and two different omitted points cannot both lie in the respective tetrahedra, since at least four of the five points are extreme. Thus this instance gives \(5\mu_4=1-P_5\), the direct simplex test.

For an additional normalization check let \(S=\max_{i\le k}|X_i|^3\). The variables \(|X_i|^3\) are iid uniforms and directions are independent. Given the maximum and its index the other radial cubes divided by the maximum are iid uniforms, independently of the maximum value. Thus the normalized list \((X_i/S^{1/3})\) and \(S\) are independent, with \(S\) of density \(k s^{k-1}\) on \((0,1)\). The convex-position event depends only on the list after rescaling, so this independence persists under \(Q_k\). With \(U^\circ\) the volume fraction of its rescaled hull,
\[
   L_k(m)=\frac{k}{k+m}\, E_{Q_k}[(U^\circ)^m].
\]
The prefactor at \(N=2k\) is exactly \(1/2\). It accounts only for this common radial degree of freedom.

## 3. Deletion in a general sampling law

Suppose \(j\ge d+2\) in dimension \(d\), and the common sampling law \(\nu\) is absolutely continuous. Use \(U\) for \(\nu\)-content, and define the analogous \(P_j,\mu_j,Q_j,L_j\) when the conditioning is possible. Put \(p_j=\Pr(V_N=j)\), \(r=N-j\ge0\). For a configuration of \(j\) vertices let \(U_{-i}\) be the content after removing vertex i. Then
\[
 \sum_{i=1}^j(U-U_{-i})\le(d+1)U .
\]
Indeed each point of the hull belongs to the hull of some at most \(d+1\) sites by Carathéodory's theorem. Only removals from that subset can uncover it. Integrate the resulting pointwise bound.

For \(j\ge4(d+1)\), at least half the removals thus have \(U_{-i}\ge(1-2(d+1)/j)U\). For those, \(U^r\le e^{4(d+1)r/j}U_{-i}^r\), with the zeroth power interpreted as one. Sum over removals and use exchangeability. The remaining \(j-1\) sites must all be vertices and the removed point has to be outside their hull. Dropping other requirements gives
\[
 P_j L_j(r)\le 2 e^{4(d+1)r/j}
          P_{j-1} E_{Q_{j-1}}[U_{j-1}^r(1-U_{j-1})].
\]
Since \(E Z^{r+1}\ge E Z^r E Z\) for \(0\le Z\le1\) by nonnegative covariance of increasing functions,
\[
 p_j\le 2e^{4(d+1)r/j}\frac{r+1}{j}
                  \frac{1-\mu_{j-1}}{\mu_{j-1}}p_{j-1}                \tag{5}
\]
whenever the displayed denominator is positive. No rare-event estimate has been divided by \(L_j(r)\).

For the three-ball, §4 gives \(1-\mu_i=O(i^{-2/3})\). For \(k<j\le N\) the factor in (5) is bounded by \(C_A m k^{-5/3}=o(1)\). Sum the geometric majorant, taking the empty sum when \(m=0\), to obtain the first assertion of (1).

## 4. Conditional deficit and small weights

For the grand mean \(a(k)\) of the summed radial depth \(T=\sum_{i}(1-|X_i|)\) at activity \(e_{\rm Euler}k^2/(12\pi c_3)\) against uniform volume probability with count factorials, V404 (1) gives \(a(k)=k^{1/3}(h_*+O(k^{-\eta}))\) for some \(\eta>0\). In the prescribed law let \(K'\) denote the hull with the half ball adjoined. Its deficit \(D'_k\) satisfies \(kD'_k/3=\int f\,d\sigma\) in V355 by radial integration in probability area. The estimates V355 (2) and §4 (5), including the prescribed moment bound, give, for every fixed \(p\ge1\),
\[
 \|kD'_k/3-a(k)\|_p=\widetilde O_p(k^{1/6}),\qquad
 \|kD'_k/3-T\|_p=\widetilde O_p(1).
\]
A tilde permits fixed logarithmic powers. The probability of a change by adjoining the half ball is smaller than every inverse polynomial. Indeed on a change the original hull has a supporting upper bound \(1/2\) in some unit direction by separation. The augmented hull then omits a cap of height \(1/2\), so \(D'_k\) is bounded below by an absolute positive constant. Use the first displayed estimate with arbitrarily large fixed p. As all deficits are bounded, both estimates hold also for \(D_k\).

For a fixed \(0<\delta<\min(\eta,1/6)\) this gives
\[
   \Pr_{Q_k}\{|k^{2/3}D_k-3h_*|> k^{-\delta}\}\le O_B(k^{-B})          \tag{6}
\]
for each fixed B by increasing the moment order. Also
\[
  1-\mu_k=(3h_*+O(k^{-\delta}))k^{-2/3},\qquad
  Z_k=k^{5/6}(U-\mu_k)\ \Longrightarrow\ N(0,h_*).
\]
For the latter use V404 (2)–(3) with \(g=1,f=0\) and its first moment convergence to replace the grand centering, then the second comparison above. The factor \(-3\) changes variance \(h_*/9\) to \(h_*\).

On the good event of (6), \(m\log U=-3h_*m k^{-2/3}+O(m k^{-2/3-\delta})\) by the Taylor bound at one. For the stated window the principal exponential is at least \(k^{-3Ah_*}\). Take \(B>3Ah_*+3\) to absorb even the full exceptional mass into the relative error for \(m\ge1\), and use equality at zero. This proves the log assertion in (2). Apply (1) and G689 (4) to get the equivalents. Alternatively the logarithm of \(P_k\) to additive \(o(1)\) is
\[
 k\log(12\pi c_3/k)-(9h_*/2)k^{1/3}+\alpha\log k+C_*
\]
by P688 (2) with the signed averaged scope there, and \(1/40<\alpha<8/9\) by S702 (1) in its energy-one convention. Monotonicity in m gives the large-\(m/k^{2/3}\) conclusion by comparison at any fixed argument of the transition. Comparison at \(\lfloor A k^{2/3}\log k\rfloor\) for arbitrary A gives the upper assertion in (4), and Jensen's inequality gives its lower assertion.

## 5. What usual fluctuations exclude

If \(s_k=m k^{-5/6}\to s<\infty\), then \((U/\mu_k)^m\) converges in law to \(\exp(sZ)\), \(Z\sim N(0,h_*)\), by the Taylor bound on bounded sets of \(Z_k\) and tightness. Truncate from above and then let the truncation increase to obtain the claimed liminf. For \(s_k\to\infty\) and each fixed \(b>0\), \(\Pr(Z_k\ge b)\) is bounded below by a positive constant depending on b. On that set
\[
   m\log(U/\mu_k)\ge m\log(1+b k^{-5/6}/\mu_k)=(b+o(1))s_k .
\]
This proves the first assertion of (3) by letting b increase after the limit inferior. For the second, the contribution from \(Z_k\le b\) is at most \(\exp((b+o(1))s_k)\) before normalizing the relative moment. Compare with the lower bound at \(b+1\). This tends to zero after division for every fixed b. Thus ordinary concentration alone cannot produce a relative answer in the proportional regime.

All the three-ball conclusions carry to nonsingular affine images by the change of variables, using the original ball coordinates for the common-scale check. The combinatorial identity is prior machinery. Related precedents are C. Buchta, [The Exact Distribution of the Number of Vertices of a Random Convex Chain, §1](https://www.esi.ac.at/preprints/esi1886.pdf#page=2), for the vertex distribution question, and P. Calka and T. Schreiber, [Large deviation probabilities for the number of vertices of random polytopes in the ball, Theorems 1–2](https://lmrs.univ-rouen.fr/sites/lmrs.univ-rouen.fr/files/styles/vertcontr.pdf#page=2), on deviations from the mean. These are contextual. No priority claim is made.

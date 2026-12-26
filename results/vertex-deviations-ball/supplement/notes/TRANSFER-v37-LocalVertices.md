# TRANSFER T37 · Local vertices under simultaneous count and volume deviations

26 December 2026. We compare the actual vertex directions and the surface with its tangent removed in two experiments. The powers in the comparison are small. Their independence from a bound on the polynomial bias gives a concentration result for rotation averages. The last estimate supplies the small-radius part of a comparison between vertex and directional heights.

## 1. Statements

Use the solid unit ball in three dimensions. Write \(v=4\pi/3,\ \rho=1/(4\pi),\ w=e/(v\,12\pi c_3)\) in the labelled convention and \(\mu\) for unit volume probability. Use the successful grand law \(\mathbb P_{t,a}\) on unordered vertex lists at intensity \(w t^2\,dy\) against ordinary volume, with count factorials. The weight is \(e^{-aZ}\), where K is the vertex hull, \(U=\mu(K),\ Z=t(1-U)\). Throughout fix positive constants A, L and B and allow
\[
        -1+(\log t)^{-L}\le a\le A,\qquad
       d\mathbb Q=l\,d\mathbb P_{t,a},\qquad 0\le l\le t^B              \tag{1}
\]
for a rotation-invariant probability \(\mathbb Q\) on the vertex list. We use proper rotations. All assertions allow enlargement of these fixed constants. No factorization of l by sites or angular regions is required.

In a deterministic positively oriented frame use the chart and functions
\[
 \begin{split}
 z_t(x)&=\sqrt{1+|x|^2/t},\quad
 \theta_t(x)=(x/\sqrt t,1)/z_t(x),\quad Q(x)=|x|^2/2,\\
 Y_t&=t(G_K-1),\qquad
 V_t(x)=t(z_t(x)G_K(\theta_t(x))-1)-Q(x),\\
 A_t(x)&=V_t(x)-V_t(0)-x\cdot\nabla V_t(0).
 \end{split}
\]
Here \(G_K\) is the hull gauge on directions. Use zero defaults on failure of half-ball inclusion, and zero for the gradient if missing, a null exception on inclusion by rotation and almost everywhere differentiability. A vertex at nonzero y in the northern half has a unique base \(\xi_y\) with \(\theta_t(\xi_y)=y/|y|\). A patch of radius b consists of the continuous \(A_t\) and the finite unordered list of these bases on the closed disk \(D_b\). It does not record global vertex indices.

For two experiments of (1), with possibly different charges, biases and frames and with \(S^{12}\le t_i\le S^{24}\), take
\[
                           b=S^{1/2500}.
\]
There is a coupling of the lists for which, except with probability at most \(S^{-1/500}\), we have simultaneously
\[
 \boxed{
 \begin{split}
  &\sup_{D_b}|A_{t_1}-A_{t_2}|\le S^{-1/100},\\
  &\text{a bijection of the two lists of bases in }D_b
              \text{ moving each base by at most } S^{-1/310}.
 \end{split}}                                                         \tag{2}
\]
All estimates are for sufficiently large S. For a test T on patches bounded by one, require the difference of its values when the counts agree to be bounded by the supremum distance of the profiles plus the least maximal base displacement over bijections, and assume measurability. Write \(\bar T\) for the rotation average over frames on one sample, with normalized Haar probability. For every fixed \(D>0\),
\[
 \boxed{\quad
     \mathbb Q\big\{|\bar T-E_{\mathbb Q}T|>S^{-1/600}\big\}
                           \le t^{-D} .
       \quad}                                                         \tag{3}
\]
This holds per deterministic real test, including tests varying with S and t in this class. Here \(S^{12}\le t\le S^{24}\). There is no simultaneous supremum within the probability.

**Application to iid samples.** Let \(V_N\) denote the number of vertices of N iid \(\mu\)-points, \(U_N\) their hull volume fraction and \(N=k+m,\ 0\le m\le A k\). Take the law of the actual vertex list given either \(V_N=k\) or \(V_N\ge k\). Both are examples of (1) at \(t=k\), allowing also the following additional conditioning with \(b_0=m/k\) and any a in the stated band:
\[
      E=\{s(k^{2/3}(1-U_N)-x)\le0\},\qquad
      x=3h_*(1+a)^{-1/3},\quad s=\operatorname{sign}(a-b_0),             \tag{4}
\]
choosing either sign at equality. With this condition use charge a in (1). Without it one can use \(a=b_0\). In particular (2)–(3) hold for these lists. The count used in the patch scaling is k also for the upper tail.

**A sampling comparison.** Let g be a fixed smooth real radial kernel supported inside the open unit disk with mass one. At any direction e use a horizontal isometry \(J_e:\mathbb R^2\to e^\perp\) and put
\[
   K_{s,t}f(e)=\int g(v) f(e\sqrt{1-s^2|v|^2/t}+J_e s v/\sqrt t)\,dv ,
 \quad
   D_{\mathbb Q}(s)=\frac1t E_{\mathbb Q}
                    \sum_y (I-K_{s,t})^2Y_t(y/|y|).
\]
Radiality makes the choice of isometry immaterial. In the sum use all vertices, ignoring null zero sites. Under the conditions of (2),
\[
 \boxed{\quad
    \sup_{1\le s\le S^{1/4000}}
           |D_{\mathbb Q_1}(s)-D_{\mathbb Q_2}(s)|\le C S^{-1/700}.
 \quad}                                                               \tag{5}
\]
These comparisons concern local contrasts or a tangent-subtracted surface. They do not compare the absolute heights or assert total variation convergence of the patches.

Use T1 (1) with §2, T5 (1)–(4) with §2, T6 (1)–(2), T16 (2)–(4), T17 (1),(3), T18 (1)–(2) with §§2–3, CELL H196 (1)–(2), E452 (1)–(7) with §§1–4, F453 (1)–(6) with §§1–4, S454 (1)–(8) with §§1–5, M456 §§2–4 including (2),(4), and M486 §2 for the tangent and frame comparison. We give the changes required to compare a list whose invariant density can vanish or be as large as a fixed power. In particular we use robust-vertex deletion only on an ordinary unweighted reference.

## 2. Passing from events to densities

For \(t=k\), write \(z=w v k^2\) and let F denote the log grand sum at \(k,a\). Let \(Q_k\) be the k-site law given all k sites are vertices, \(P_k\) that probability and \(L_k(p)=E_{Q_k}U^p\). We distinguish \(Q_k\) from a general \(\mathbb Q\). By splitting the iid labels as in T1, the density of the vertex list of the N-site experiment at count j against \(\mathbb P_{k,a}\), before dividing by the event probability, is
\[
                  e^F (N)_j z^{-j} U^{N-j} e^{a k(1-U)}
\]
for \(4\le j\le N\), with falling factorial and with the required event indicators understood. This follows by choosing the j labels in \(\binom Nj\) ways and integrating each other site over the actual hull. We only need \(j\ge k\) for large k.

On (4), for \(j=k+i,\ 0\le i\le m\),
\[
 U^{m-i}e^{a k(1-U)}
     \le e^{i}\exp((a-b_0)k(1-U))
     \le e^i\exp((a-b_0)k^{1/3}x).
\]
Without (4) and at \(a=b_0\) the last bound holds as well. The remaining factorial ratio relative to \(j=k\), including \(e^i\), is
\((m)_i(e/z)^i\le(C_A/k)^i\). Thus the same upper density estimate suffices for either count condition. For normalization use the probability at exact count k as a lower bound. We have
\[
 e^F (N)_k z^{-k}=\binom Nk P_k
       \frac{E_{Q_k}\exp(-aZ)}{\mathbb P_{k,a}\{M=k\}},
             \qquad M=\text{vertex count} .
\]
By T17 (3) and T18 §3 the denominator is comparable with \(k^{-1/2}\) and the numerator in this ratio is comparable with \(L_k(ka)\). Without a volume event this completes the bound by T1. With (4) apply T18 (2). In its notation \(q_x=-k\log(1-k^{-2/3}x)=k^{1/3}x+\widetilde O(k^{-1/3})\). The normal tail factor \({\cal B}(\sigma_a |a-b_0| k^{1/6})\) has reciprocal at most \(\widetilde O(k^{1/6})\), since \({\cal B}(r)\ge c/(1+r)\) by integrating the normal density over \([r,r+1/(1+r)]\) before multiplying by \(e^{r^2/2}\). Thus the normalized density is at most \(\widetilde O(k^{2/3})\). Rotation invariance is immediate. This proves the claimed inclusion in (1).
## 3. Entropy in the translated patch

Write \(\Lambda=w t^2\,dy,\ z=wvt^2,\ \beta=at/z\) and reserve \(z_t(x)\) for the chart factor. Complete the list by a conditionally independent Poisson process of intensity \({\bf1}_K\Lambda\). By T5 (4), T16 and recovering the vertices from the completed list, the density of the completion under (1), against Poisson law \(\mathsf P\) of intensity \(\Lambda\), is
\[
           l(\operatorname{vert}K)
                 \exp\{(1-\beta)\Lambda(\mathbb B\setminus K)-F\}.
\]
Thus the full relative entropy is at most
\[
       (1-\beta)E_{\mathbb Q}\Lambda(\mathbb B\setminus K)-F+B\log t.
                                                                         \tag{6}
\]
Unless marked otherwise, statements for this completed law include the auxiliary points. The T5 §2 factorial moment bound at every fixed order still gives a polynomial bound with a factor \(t^B\), since \(1-\beta>0\). We use no deletion rule for l.

The entropy of the restriction to any fixed angular cone C with null angular boundary, relative to the corresponding Poisson restriction, is at most its angular probability times (6). Here is a proof. Partition the directions into finitely many cells of diameter at most d and order them. For the full process let \(d_i\) be the mean conditional relative entropy in cell i given the earlier cells, with the independent Poisson reference in i. The sum is the full entropy. For any subcollection the chain rule gives a bound by the sum of its \(d_i\), since less conditioning can only lower the mean divergence by convexity. For a rotated copy of C, observe all cells meeting its directions, then discard their parts outside that copy. The relative entropy cannot increase. Averaging the orientations, the probability of including a given cell is at most the angular probability of the d-neighborhood of C, by using any one direction in that cell. Both laws are rotation invariant. Send d to zero to prove the assertion, using regular partitions and the closed cone if needed.

Use \(P=(-S/2,S/2)^2,\ H=S^{5/4}\) and the cone of directions \(\theta_t(P)\). Its angular probability is \(\rho t^{-1}\int_P z_t^{-3}dx\). By T5, T6, T16, T17 and \(l\le t^B\), choose a geometry event \(\mathcal E\) for the vertices alone with failure smaller than any inverse power of S, on which
\[
 \begin{split}
 K&\supset\mathbb B/2,\quad
 \sup Y_t\le\widetilde O(t^{1/3}),\quad
 \sqrt t\sup_{o,\,P_o\in\partial G_K(o)}|P_o-o|\le\widetilde O(1),\\
 |M-t|&\le\widetilde O(\sqrt t),\quad
 \#\{y:\sqrt t\,|\theta_y-o|\le r\}\le\widetilde O((1+r)^2)
 \quad\text{for all o and }0\le r\le\sqrt t ,
 \end{split}                                                            \tag{7}
\]
where \(\theta_y=y/|y|\). Tildes allow fixed logarithmic powers. The incident directions of a face are within logarithmic scaled distance of one another, by taking the same supporting covector on that face. In particular \(E_{\mathbb Q}\Lambda(\mathbb B\setminus K)=\widetilde O(t^{4/3})\). By T17 (1), \(F=2t+\widetilde O(t^{1/3})\). Hence for the cone observation the bound is
\[
            E_{\mathbb Q}\Lambda(C\setminus K)-2\rho S^2+O(1).
                                                                         \tag{8}
\]
The change from \(\beta\) costs \(\widetilde O(S^2t^{-2/3})\) by rotation invariance of the expectation, and the chart area error is \(O(S^4/t)\).

We detail passage to the hypotheses of E452–S454, since (1) need not have bounded likelihood ratios between successive conditional clocks. On \(\mathcal E\) set
\[
 f(x)=t(1-r_K(\theta_t(x))^3)/3,\qquad
 c=\lfloor f(0)-H/2\rfloor,\qquad B_i(x)=V_{t_i}(x)-c_i
\]
using subscripts for the experiments. Here \(r_K\) is the hull radius. For a cone site y of base x change its radial coordinate \(u=t(1-|y|^3)/3\) to \(z_t(x)^{-3}(u-c)\) and append independent Poisson points at rate w against planar base and mark measure above \(z_t(x)^{-3}(t/3-c)\). The shifted mark is positive, since inside the hull \(u\ge f(x)=c+H/2+\widetilde O(S)\) by (7).

Adding the discrete observation of c on \(\mathcal E\), a separate symbol otherwise, costs \(O(\log t)\) in average conditional divergence from the original cone reference. This follows by the entropy of the extra label, which has \(O(1+t)\) possibilities. Discard its exceptional term and divide by \(\mathbb Q(\mathcal E)\), with negligible error from the polynomial bound. Under this conditioning the missing mass term of (8) becomes \(w E\int_P z_t^{-3}f\,dx\) up to negligible error. As in E452 §3, the change to the new reference subtracts \(wc\int_P z_t^{-3}dx\) from each conditional divergence. For positive c this is the original vacancy cost, and for negative c the resulting vacancy in the new coordinates adds its cost. Appending the independent upper rays costs zero. Forget the shift and take the least mark per cell of a regular square subdivision of P of mesh area \(\Delta\). The marks have law \(\mu_i\), and the new reference \(P_0\) is a product of exponentials of rate \(w\Delta\). Thus
\[
       D(\mu_i\Vert P_0)
          \le w E\int_P B_i\,dx -2\rho S^2+O(\log S).
\]
Here and below the branch expectation is under the geometry conditioning. Indeed E452 (7) uses only (7) above and \(t\ge S^{12}\), giving \(\|B_i-z_{t_i}^{-3}(f_i-c_i)\|_\infty=o(S^{-3})\). Also \(Q+B_i\) is convex, \(H/4<B_i<3H/4\) and the Lipschitz bound on \(B_i\) is logarithmic on P, by (7) and E452 §4.

At fixed sizes each input has bounded density against \(P_0\) by (6)'s density formula, finite conditioning and the finite vacancy factors. Mix it with \(P_0\) at probability \(e^{-S}\) to bound the density also from below at each fixed mesh. This avoids any assumption of positivity of l. We always take refined meshes at fixed sizes first. The proof of E452 (3) by lowering support planes still applies on every undiluted input, since all its sites respect the boundary and the upper rays start higher. The planar pressure upper bound in E452 (2) depends only on the common reference and cap. The translated entropy bound therefore proves the last estimate of E452 (2), and also after dilution by convexity. Use the same independent uniform order and the same fresh seeds for conditional quantiles in the two diluted inputs, recovering the remaining data conditionally on the marks. E452 §4 now proves (4) there with its \(O(S^{13/8})\) right hand side. Its entropy calculation needs the fixed-mesh two-sided density bounds and the common planar cap.
## 4. Coupling the surfaces

We describe precisely the use of F453 and S454. Given the vertex list the hidden marks together with the appended rays are Poisson with intensity w above the shifted boundary. This remains true under l and the geometry conditioning, since neither uses the hidden sites. Hence the counts in each logarithmic band within logarithmic distance of a specified base are bounded by logarithmic powers simultaneously over the square, using (7), Poisson exponential moments and the unit net of F453 §2. The random order is independent of the augmented data in each marginal. For hidden points within \((\log S)^3\) above their boundary in each unit square, in the mesh limit the half prefix retains a fair independent selection. At fixed sizes this follows by distinct cells almost surely for the finite collection and sampling without replacement. The unit square failure probability is \(\exp(-w(\log S)^3/2)\) in the limit. The prefix comparison and face geometry in F453 (1)–(2) now follow by its §2 using the supporting plane formulas there. Its §§3–4 apply to the common cap reference and valid prefixes. The cost of the comparison barrier on the later columns is negligible by that simultaneous geometry. Thus the bound in F453 (3) and both comparison density estimates including (4) hold. They are estimates on the alternative kernels, with the actual conditional divergences paid for in (3).

In particular S454 (3) holds for the random late position there. In §§2–4 of that proof the trials compare actual quantiles through those two divergences and the derivative deficit in E452 (4). The conditional choice of the next cell is uniform among the remaining ones since actual conditional distributions use no future order. Edge tubes and later hits use F453 (1)–(4) just verified. The truncation in S454 §3 needs a polynomial second moment of the number of columns with a mark at most H. The completion has this by §3 above, as do the appended points below H by its area and height, and the product reference by the exponential probabilities. In the last step of S454 §5 actual hull faces on \(0.68P\) project to triangles within P by (7), and their vertices have shifted coordinates agreeing with the graph up to \(o(S^{-3})\). Thus the comparison with the full envelope and the integration by parts there hold. This verifies all law-dependent inputs to that proof. With the smooth function k of S454, \(D=B_1-B_2\), using zero on a diluted branch for the corresponding \(B_i\), we have
\[
 \begin{split}
 E\fint_{0.6P}(|\nabla D-\nabla k|+|D^2k|)&\le\widetilde O(S^{-1/12}),\\
 E\fint_{0.5P}\fint_{|u|\le1}
       |\nabla D(x+r u)-\nabla k(x)|\,du\,dx
                       &\le\widetilde O(rS^{-1/12})
                       \qquad(1\le r\le S/100).
 \end{split}                                                            \tag{9}
\]

Now take an independent uniform X in \(0.5P\) and \(s_0=S^{1/1000}\). Use M486 §2. In (9) subtract \(\nabla k(X)\) in comparing \(\nabla D(X+u)\) with \(\nabla D(X)\) on \(D_{2s_0}\). The expected mean absolute deviation of the tangent-subtracted difference from its own disk mean is \(\widetilde O(s_0^2 S^{-1/12})\) by Poincaré. Averaging over a disk of radius \(S^{-1/60}\) inside this disk about any point of \(D_{s_0}\) and using the Lipschitz bound gives
\[
 E\sup_{|u|\le s_0}|D(X+u)-D(X)-\nabla D(X)\cdot u|
 \le\widetilde O(S^{-1/60}+s_0^4 S^{-1/12+1/30}).
\]
Indeed the deviation from the mean controls the tangent-subtracted function with a factor two since the latter vanishes at zero. Thus with failure \(\widetilde O(S^{-1/180})\) this supremum is at most \(S^{-1/90}\).

Use a frame at \(\theta_{t_i}(X)\) with the isometric factor of \(\sqrt{t_i}D\theta_{t_i}(X)\). On the translated disk the coordinate errors in changing to this new chart are \(O(s_0 S^2/t_i+s_0^2/\sqrt{t_i})=O(S^{-5})\), also in inverse coordinates there. This follows by the Gram matrix and the bounded inverse chart derivative in scaled units as in M456 §4. By M486 §2 the tangent-subtracted profiles in the new charts differ from the tangent-subtracted \(B_i(X+\cdot)\) by \(O(S^{-1}(1+|u|))\). In this conversion the gradient error is \(\widetilde O(S t_i^{-2/3}+S^3/t_i+S^2/t_i)\) from differentiating \(V_{t_i}=z_{t_i}Y_{t_i}\circ\theta_{t_i}+t_i(z_{t_i}-1)-Q\) and using (7). Rotate each list to identify the new frame with its prescribed frame. Restoring each original marginal by coupling off the geometry condition and dilution costs negligible probability. This can be done before rotating, independently of X in each marginal, so that each rotation preserves its prescribed law. We can choose a sufficiently fine finite mesh for each pair, since all preceding inequalities use a limit superior in mesh refinement at fixed sizes. These constructions give couplings of actual lists.
## 5. Matching the vertices

For now let the second input be the unbiased grand law with \(a=0,\ t_2=S^{18}\). On **this** input apply the robust vertex test of M456 §2 in the original square. Put \(\delta=S^{-1/300}\). A vertex with base \(\xi\) in \(0.8P\) is exceptional if a second vertex has base within \(4\delta\), or if deleting the vertex from the completed list leaves a hull without the half ball or with increase in \(t_2 z_{t_2} G_K\) at its base less than \(\delta\). On the good undiluted branch the expected total exceptional count is \(\widetilde O(S^2\delta)\). Indeed H196 (2) applies to that unweighted completion. In the reduced hull the candidate within the small gauge gap has radial thickness at most \(\delta/t_2\). For the neighbor exception each possible surviving neighbor gives angular area \(O(\delta^2/t_2)\) and radial thickness \(\widetilde O(\delta/t_2)\) by (7). The reduced count in \(0.9P\) has expectation \(O(S^2)\) by rotation. Failure of its half-ball condition costs negligibly even with the intensity multiplier. These are precisely the estimates in M456 §2, dividing by the original geometry probability at the end. On a nonexceptional base a supporting plane p at \(\xi\) obeys
\[
              Q(x)+B_2(x)-p(x)\ge\delta^2/(\log S)^C
                                 \qquad(|x-\xi|=\delta)
\]
by M456 (2). The proof lowers the reduced plane by the gap at the base and interpolates across actual triangles of logarithmic diameter.

On the surface comparison event of §4, subtract the corresponding affine function from the first graph. Its difference from p at the center is strictly smaller than on the circle, since \(2S^{-1/90}=o(\delta^2/(\log S)^C)\). It has a minimizing vertex in the interior. Indeed the graph is affine on each projected face triangle, and a flat minimizing segment reaching the circle would contradict the strict inequality. Thus every such reference vertex within the new \(D_b\), except for the rim \(b-3\delta\le |x|\le b\) in the new frame, has a vertex of the other list within \(2\delta\) in the two new frames, still inside \(D_b\). Here \(|\xi-X|\le2b\), so the circles are within the comparison disk for large S. The match is injective by the \(4\delta\) separation in the original coordinates and disjointness of the search disks.

The expected number of exceptions with \(|\xi-X|\le2b\) is \(\widetilde O(b^2\delta)\), by independence of X. The expected rim count is \(O(b\delta)\) by rotation. If the surface comparison fails we may leave the entire reference patch unmatched. Its count is \(\widetilde O(b^2)\) outside a negligible event by (7), with polynomial moments to dispose of such events. In particular for the maximal pairing with displacement at most \(2\delta\) in the new disks the expected number of unmatched reference bases is at most
\[
                 \widetilde O\big(b^2(\delta+S^{-1/180})\big).          \tag{10}
\]
A maximal-cardinality matching here and the success event can be chosen measurably by ordering each finite list and breaking ties in a fixed order.

No deletion calculation for the other list is needed. By rotation invariance its expected count in the new disk, as for the reference, is
\[
       \frac{E M}{4\pi t}\int_{D_b} z_t^{-3}dx
             =\rho\,|D_b|+\widetilde O(b^2 S^{-6})
\]
by (7), the count moments and \(t\ge S^{12}\). The number unmatched in the first list equals the unmatched number in the second plus the signed count difference. Hence the expected number unmatched in either direction has the bound (10). By integrality this also bounds the probability that a bijection fails. This argument allows even l that discards entire count classes.

For two arbitrary inputs glue the two couplings over the same unweighted reference by conditional laws on the finite-list spaces. Compose the bijections and add the profile errors. Since \(1/300-2/2500>1/500\) and \(4\delta\le S^{-1/310}\) eventually, (10) and the §4 failure probability give (2).

## 6. Consequences

If (3) fails for some fixed D along a sequence, pass to one sign of the deviation with probability at least \(t^{-D}/2\) at each such size. Conditioning on this rotation-invariant event still gives (1) with \(B+D+1\) in place of B. Under either law the expectation of the rotation average is the ordinary patch expectation. By (2) these two expectations differ by \(O(S^{-1/500})\), contradicting the one-sided deviation of size \(S^{-1/600}\). This proves (3).

For (5), take a fixed nonnegative smooth \(\chi\) compactly supported in the open unit disk with mass one. At any vertex base \(\xi\) within distance two of the origin replace the angular contrast by
\[
       A_t(\xi)-2\int g(v) A_t(\xi+s v)\,dv+
                    \iint g(v)g(q) A_t(\xi+s v+s q)\,dv\,dq .
\]
This costs \(O(S^{-1})\) on (7), by the two successive frame changes in M456 (4) and cancellation of the affine tangent. All arguments lie in \(D_b\) for the stated s and large S. The planar contrast has size \(\widetilde O(s)\) and logarithmic Lipschitz bound as a function of its base, by (7). Weight each vertex by \(\chi(\xi)\), summing only nonzero terms. On a good coupling (2) the difference of the two sums has size \(\widetilde O(S^{-1/100}+s S^{-1/310})\), using (7) for the number of terms in the two-unit disk. The coupling failure costs \(\widetilde O(s S^{-1/500})\) in expectation, and the geometric failures cost negligibly by polynomial bounds and moments.

For each marginal the original weighted sum of angular contrasts has expectation
\[
            \rho\,D_{\mathbb Q}(s)\int\chi(x)z_t(x)^{-3}\,dx
\]
by rotation, and the integral equals \(1+O(t^{-1})\). The expectation has size \(\widetilde O(s)\). Since \(1/500-1/4000>1/700\), the uniform difference estimate proves (5).

# TRANSFER T2 · Local count comparison under a charge on missing volume

26 December 2026. All logs are natural. Let \(B\) be the solid unit ball in dimension three, \(\mu\) its uniform volume probability and \(C_j\) the event that all j iid sites are vertices. For a finite list with hull K and a measurable deterministic function \(b\ge0\), set
\[
 D_b(K)=\int_{B\setminus K} b\,d\mu,\qquad
 W_b(K)=e^{-D_b(K)},\qquad P_j[b]=E({\bf1}_{C_j}W_b(K)).
\]
Use the empty hull and success at zero sites. Write \(P_j=P_j[0]\), \(D=12\pi c_3\) in the labelled convention, \(d_*=D/e\) with Euler's e, \(z_t=t^2/d_*\). Set
\[
 Z_j(t,b)=z_t^jP_j[b]/j!,\qquad
 F(t,b)=\log\sum_{j\ge0} Z_j(t,b).
\]
The grand law has these list masses normalized by \(\exp F(t,b)\), with count M. The prescribed law at j is its conditional distribution given \(M=j\).

## 1. Statements

Fix \(A>0\). Uniformly over \(0\le b\le An\), \(n\to\infty\) an integer and the **same b** on both sides, put \(q_j=Z_j(n,b)/Z_n(n,b)\). Then
\[
 \boxed{
 q_{n\pm1}=1+O_A(n^{-1/3}),\qquad
 q_{n+1}q_{n-1}\ge1-C_A/n,\qquad
 \log q_j\le C_A|j-n| n^{-1/3}\quad (j\ge0).
 }                                                                      \tag{1}
\]
The grand characteristic function at \(t=n\) satisfies
\[
 |E e^{i\theta M}|\le e^{-c_A n\sin^2(\theta/2)}+e^{-n^{2/5}}.          \tag{2}
\]
We give a criterion for extraction at precision \(o(n^{1/3})\). Suppose for a sequence \(0\le b_n\le An\), for each fixed real s,
\[
 F(n+s n^{2/3},b_n)-F(n,b_n)
                  =2s n^{2/3}+o(n^{1/3}).
\]
Then \(\log Z_n(n,b_n)=F(n,b_n)+o(n^{1/3})\). This hypothesis is additional. No weighted pressure expansion is assumed in (1) or (2).

Now let \(V_N\) denote the number of hull vertices of N unconditioned iid points. Uniformly at the actual integers \(k\to\infty,\ 1\le m=N-k\le Ak\),
\[
 \boxed{
 \begin{split}
 \frac{\Pr(V_N=k+1)}{\Pr(V_N=k)}
   &=\frac{d_*m}{(k+1)^2}\big(1+O_A(k^{-1/3})\big),\\
 \frac{\Pr(V_N\ge k)}{\Pr(V_N=k)}-1
   &=\frac{d_*m}{(k+1)^2}\big(1+O_A(k^{-1/3})\big).
 \end{split}}                                                          \tag{3}
\]
At \(m=0\) both left sides are zero. In particular at \(N=2k\) the first relative tail increment is asymptotic to \(d_*/k\). This result does not specify the absolute proportional probability.

We use the unweighted CELL inputs C104 (2), C107 (5), F125 §3, G153 (4) and §3, P154 §§2–3, C156 §2 and the Fourier method of §3, V355 (2) at the constant test and U382 (2),(4). All the weights and assumptions above refer to normalized volume. In particular (2) concerns the law supported on convex lists before introducing any iid interior sites.

## 2. Cost of changing the law

Use \(D_1=1-\mu(K)\), and let \(Q_j\) denote the unweighted prescribed law. We have
\[
 E_{Q_j}D_1^p=O_p(j^{-2p/3})\quad(1\le p<\infty).
                                                                         \tag{4}
\]
Indeed V355 (2) uses the fraction missing from the hull with \(B/2\) adjoined, multiplied by \(j/3\), because the radial cube integrates to the volume fraction. Its prescribed \(L^p\) distance from the grand total depth mean is \(O_p(j^{1/6}\log^{C_p} j)\). That mean is \(O(j^{1/3})\) by U382 (4). The half ball is already contained except on a set of probability at most \(e^{-c j^{1-4\tau}}\) by C107 (5), with \(\tau<1/20\). Thus (4) follows. Jensen gives \(P_j[b]/P_j\ge\exp(-C_A n^{1/3})\) for \(n/2\le j\le2n\).

By U382 (2) and Stirling, \(F(n,0)=2n+O(n^{1/3})\) and for \(j=n,n\pm1\), \(\log Z_j(n,0)=2n+O(n^{1/3})\). The unweighted grand law has probability \(e^{-\Omega(n)}\) or smaller outside \([n/2,2n]\). This follows by the same Stirling bound at the two ends and summing geometrically beyond them by C104 (2), the ratios at every fixed positive j tending to infinity. Since \(0<W_b\le1\), both
\[
    \exp(F(n,b)-F(n,0))\ge e^{-C_A n^{1/3}},\qquad
      \Pr_{n,b}(M=n+j)\ge e^{-C_A n^{1/3}}\quad (j=0,\pm1)              \tag{5}
\]
follow. The subscript \(n,b\) denotes grand parameters. A failure estimate with a merely unspecified positive power in the exponent could be lost in (5).

## 3. Sufficiently many independent regions

We give details of the probability needed from the C156 construction. Fix a large constant R and a small positive core radius \(\rho\) chosen last. Take \(r=R/\sqrt n\) and a deterministic maximal set of directions separated by at least \(100r\) in chord, of cardinality \(L\asymp r^{-2}\). In each frame with last axis the corresponding direction write a site of positive last coordinate as
\[
 x=(r y,1)/(1+r^2 z'),\qquad D_a=\{|y|\le a\}.
\]
Here \(D_a\) is a base disk, distinct from the notation for a volume functional. Reveal sites outside all cores \(D_\rho\), and call their hull \(K_0\). Use exactly the active cores of C156 §2. Require \(K_0\supset B/2\), the small-error affine approximation (6) of P154 on \(D_5\) for \(K_0\), including the stated affine coefficient bound, and the count and tuple tests of C156 §2 on \(D_3\). On failure of inclusion no cores are active. Also reveal the inactive cores. Denote the data by \(\mathcal F\) and the event of at least \(L/2\) active cores by \(\mathcal H\).

For every unweighted prescribed count \(i\in[n/2,2n]\),
\[
                        Q_i(\mathcal H^c)\le e^{-n^{5/12}}.             \tag{6}
\]
We check the exponent here. In the G153 §3 argument use a **fixed** small exceptional fraction u, \(s=2r\), and its final dyadic scale \(r'\in[2r,4r)\) at count i. An approximation to \(g-Q_h\) up to an affine function, where \(g(y)=(G_K(r'y,1)-1)/(r')^2\), \(Q_h(y)=(\sqrt{1+h|y|^2}-1)/h\), \(h=(r')^2\), restricts to the scale r on \(D_8\) at cost at most 16. Here \(G_K\) is the hull gauge. Choose a sufficiently small fixed tolerance \(\epsilon\) at the larger scale. On the common shell of C107 (5), failure of this approximation forces a variation failure at some scale
\[
        r_l=2^l r'\le i^{-\tau/2},\qquad a_l=\epsilon(s/r_l)^{2\lambda},
        \qquad 0<\lambda<\min(1/6,\tau/(2p_0))
\]
by F125 (7)–(10) and G153 (8), using \(p_0\) sufficiently large for G153 (4). Indeed \(a_l\ge(i r_l^2)^{-\lambda}\) by increasing R, so the size, shell and scale constraints in that argument hold. If over \(uL\) centers fail, some common l has at least \(cuL/(1+l)^2\) failures. Packing retains
\(k_l=\lceil c' u L/((1+l)^2 4^l)\rceil\)
separated by \(40r_l\). By G153 (4) the probability for a given subset is at most \(\exp(-c k_l R^2 2^{(2-6\lambda)l})\). The cost of the subsets in logarithms is at most \(k_l(C+Cl+\log(1/u))\), absorbed by half the exponent on increasing R. The remaining exponent in magnitude is at least \(c_u n^{1-3\lambda}/\log^2 n\), using \(2^l\le C\sqrt n\). This beats \(n^{5/12}\) even after summing the logarithmically many scales and adding the shell error.

For completeness the remaining exclusions in C156 §2 cost at most \(e^{-c n}\). The original count test fails in at most another fraction u of centers by disjointness and a large fixed cap on that count. For tuple tests in charts passing the approximation, mark one violating tuple of at most four sites per chosen chart. Fit the affine term through the three gauge differences at \((5,0),(-5,0),(0,5)\) from the sites left unmarked. Their contact triangles survive by the P154 §3 argument. All tuple tests are invariant under this subtraction in heights. On fixed bounded boxes the volumes of the violation sets tend to zero with the test thresholds, by the null polynomial zero sets, including the distance of one base to zero and the determinant of two bases. For l total marked sites the label, volume Jacobian and probability ratio cost at most \(i^l(Cr^4)^lP_{i-l}/P_i\le C_R^l\) by C104 (2). Take \(\lceil uL\rceil\) affected charts, increasing R first so at most \(i/2\) sites are marked. The vanishing volume per chart absorbs the tuple choices and all \(2^L\) center subsets at sufficiently small fixed thresholds. Finally take \(\rho\) below the base-distance threshold and as small as required in C156. The remaining good original charts have no original sites in their cores, and the contacts over \(D_5\) survive all core deletions. The affine coefficient bound follows from the original shell. Each fixed chord disk of radius \(1/4\) has at least \(cL\) centers by covering its smaller concentric disk. Taking u small enough leaves a good center with nearby retained sites in every such disk. Their radii approach one by the shell, so \(K_0\supset B/2\) by supports. This proves (6).

Mixing over the unweighted counts, then applying (5) with \(W_b\le1\), gives
\[
                         \Pr_{n,b}(\mathcal H^c)\le e^{-n^{2/5}}.       \tag{7}
\]
## 4. Factorization with a spatial weight

Given data in \(\mathcal H\), consider any simultaneous successful completion. Use the P154 §2 graph relative to \(K_0\) on all sites added in the cores, including the revealed inactive ones. Two such sites are joined when their sets of affected old vertices intersect. An old vertex is affected by x if some original support through it has x on or beyond that plane. Every addition is individually admissible by deletion. By the two locality tests there, an active core has no edge to any other core. Thus success factors by active core, given the data. The selection used only the exterior.

For an active core i and its list \(Y_i\) define
\[
             \Delta_i=\int_{\operatorname{conv}(K_0\cup Y_i)\setminus K_0}
                                      b\,d\mu .
\]
Then the total change in the integral of b over the hull relative to \(K_0\) is the sum of these quantities plus the corresponding joint change from the inactive list alone. Indeed P154 §2 shows that a new facet belongs to one graph component, with any incident old vertex affected by a new site there. The facet is undisturbed by all other components. A removed old facet is exceeded by an addition, and any two additions exceeding it share an affected old vertex. Coning each facet to zero expresses the integral over the hull as a sum, modulo null sets. The additions to and subtractions from this sum split by component, proving additivity for arbitrary measurable b. General position suffices here and holds almost surely in each disintegration.

Uniformly in the number of additions in one active core,
\[
                           0\le\Delta_i\le C_A n r^4.                   \tag{8}
\]
Every changed facet in that comparison has its bases in \(D_1\) by P154 §2. Every new vertex has height differing by \(O(1)\) from the affine function in the chart test there, by the thickness bound for individual admissibility. Old vertices on these facets obey the same bound from the chart. The projective coordinates take segments to segments, so the entire new surface over the affected bases has the same bound, as does the old gauge graph. Hence the added region lies between two such height bounds over \(D_1\). Its volume is \(O(r^4)\) by the Jacobian \(r^4(1+r^2 z')^{-4}\le r^4\) in the ball. This proves (8).

Consequently, conditional on \(\mathcal F\), the active counts under the weighted grand law are independent, with masses proportional to
\[
 B_{i,l}=\frac{z_n^l}{l!}\int_{(\text{core }i)^l}
       {\bf1}_{\{\text{success with }K_0\}}\exp(\Delta_i)\,d\mu^l .
\]
This follows either from splitting the factorials or tilting the product of C156 (8). Since \(nr^4=R^4/n\), C156 (7) for individually admissible positions and heredity give
\[
      B_{i,0}=1,\qquad B_{i,1}\asymp\rho^2,\qquad
           B_{i,l}\le 2(C\rho^2)^l/l! .
\]
The constants here can use the fixed R and tuple thresholds. Thus under additional count tilt \(e^{sM}\) with \(|s|\le1\) real, the conditional single-core masses at zero and one are bounded below by a fixed positive number and exponential moments at every fixed order are bounded. Write \(K_{\mathcal F}(s)=\log E_{n,b}(e^{sM}\mid\mathcal F)\), including the revealed count. Uniformly on the good data,
\[
 cn\le K_{\mathcal F}''(s)\le Cn,\qquad
     |K_{\mathcal F}^{(l)}(s)|\le C_l n\quad(l\ge2).                    \tag{9}
\]
The upper bounds persist in a fixed complex neighborhood by the individual moment bounds and nonvanishing there after division by the real value. The lower bound uses the masses at zero and one. They also give a squared modulus bound \(1-c\sin^2(\theta/2)\) for each tilted characteristic function, by expanding the squared modulus. Multiply over the active cores. At \(s=0\) use (7) for the discarded data to prove (2).

## 5. Conditional inversion and extraction

Let \(\mathcal G=\mathcal H\cap\{|K_{\mathcal F}'(0)-n|\le B_0 n^{2/3}\}\) for a sufficiently large fixed \(B_0\). On the good geometry but outside \(\mathcal G\), the conditional probability of \(M=n+j\), \(j=0,\pm1\), is at most \(\exp(-c B_0^2 n^{1/3})\). Use (9) in the exponential Markov bound at a small multiple of \(B_0 n^{-1/3}\) with the sign toward n. By (5),(7) the fraction of each of these three masses lost on dropping \(\mathcal G^c\) is at most \(\exp(-c' n^{1/3})\), choosing \(B_0\) large enough.

On \(\mathcal G\) there is a unique \(\zeta\) near zero with \(K_{\mathcal F}'(\zeta)=n\), and \(|\zeta|\le C_A n^{-1/3}\) by (9). Write \(V=K_{\mathcal F}''(\zeta)/n,\ T=K_{\mathcal F}'''(\zeta)/n\). Under this additional count tilt, the conditional probabilities at \(n+j\), \(j=0,\pm1\), are
\[
                    (2\pi n V)^{-1/2}(1+O_A(n^{-1})).
\]
Indeed in Fourier inversion at \(\theta=u/\sqrt n\) the product bound handles \(|u|>n^{1/30}\) in the fundamental interval with negligible error. Inside, by (9) the integrand equals
\[
   e^{-Vu^2/2}\left(1-i(j u+T u^3/6)/\sqrt n
                            +O_A((u^2+u^4+u^6)/n)\right).
\]
The odd term integrates to zero. This is the first part of the expansion used in C156 (11).

Undo the tilt and divide by the central conditional mass. Integrating with respect to the data law conditional on \(M=n,\mathcal G\), and using the relative loss bound for all three counts, gives
\[
                q_{n+j}=E_{n,b}[e^{-j\zeta}\mid M=n,\mathcal G]
                                      (1+O_A(n^{-1})).
\]
This proves the first assertion of (1). Cauchy–Schwarz gives the second. For \(j\in[n/2,2n]\) telescope the first assertion, using it at each integer i in this range with charge bound \(2Ai\). The log ratio for the step from i to \(i+1\) at reference n is \(2\log(n/i)+O_A(n^{-1/3})\). In either direction from n the leading sum is nonpositive. Outside this range \(q_j<1\) by the remote count estimate and (5). This proves (1).

For the extraction criterion, the log moment generating function of \(M-n\) at \(\lambda=2\log(1+s n^{-1/3})\) is
\[
 F(n+s n^{2/3},b_n)-F(n,b_n)-n\lambda
                 =s^2 n^{1/3}+o(n^{1/3}).
\]
For each fixed small \(\epsilon>0\), use \(s=\pm\epsilon\) to put probability tending to one in \(|M-n|\le\epsilon n^{2/3}\). Some j in this range then has log probability at least \(-O(\log n)\). By (1) the log probability at n is at least \(-C_A\epsilon n^{1/3}-O(\log n)\). Let \(\epsilon\downarrow0\) after taking the lower limit.

## 6. The actual vertex counts

Use scalar \(b=m\) for the constant function. Put \(U=\mu(K)\), and let \(R_k(m)=E({\bf1}_{C_k}U^m)\). Uniformly for \(0\le m\le Ak\),
\[
             R_k(m)=P_k[m](1+O_A(k^{-1/3})).                            \tag{10}
\]
Indeed for \(x\le1/2\), \(0\le1-(1-x)^m e^{mx}\le 2m x^2\) by Taylor and the exponential inequality, and on \(1/2<x\le1\) the bound \(4x^2\) suffices. Interpret a zeroth power as one. Under \(Q_k\) tilted by \(e^{-mD_1}\), the second moment of \(D_1\) can only decrease by opposite monotonicity. Apply (4) to get (10). Also \(R_k(m)/R_k(m-1)\) for \(m\ge1\) lies between \(E_{Q_k}U=1-O(k^{-2/3})\) and one by monotone covariance.

The events defined by different k-sets of vertex labels are disjoint up to null sets. Requiring all other sites in the hull gives \(\Pr(V_N=k)=\binom Nk R_k(m)\). Hence
\[
  \frac{\Pr(V_N=k+1)}{\Pr(V_N=k)}
   =\frac{m}{k+1}\frac{P_{k+1}[m]}{P_k[m]}(1+O_A(k^{-1/3}))
   =\frac{d_*m}{k^2}(1+O_A(k^{-1/3}))
\]
by (1) at \(n=k\). Replacing \(k^2\) by \((k+1)^2\) stays within this error. Every later ratio up to N is \(O_A(1/k)\), giving (3) by the geometric majorant. At one interior point the comparison reduces to \(P_{k+1}/((k+1)P_k E_{Q_k}U)\), consistent with the first line. No density of an iid exterior sample was changed in this argument. The spatial charge was used only on the missing part of the hull.

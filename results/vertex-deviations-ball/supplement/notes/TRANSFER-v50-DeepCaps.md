# TRANSFER T50 · Exponential localization of hull vertices in a ball

26 December 2026. A vertex may have a supporting plane cutting off a deep cap even if the vertex itself is shallow. We control the total number of such vertices at exponential precision on the scale of the mean. The argument pays for disjoint empty caps while counting convex subsets in enlarged caps that may overlap.

## 1. Statement

Fix \(d\ge2\) and a solid unit d-ball B with volume probability \(\mu\). Take N independent uniform points for integer N, or a Poisson sample of mean N and position law \(\mu\). Use
\[
      m=d-1,\qquad p=(d+1)/(d-1),\qquad S=N^{2/(d+1)},\qquad
      T=N^{1/p}=S^{m/2},\qquad r=(d+1)/2.
\]
Let V be the vertex count, zero on an empty list. For \(H>0\) let \(D_H\) count the vertices y admitting a unit supporting normal u with
\[
                   u\cdot y=\max_z u\cdot z\le1-H/S ,
\]
where the maximum is over the sample. Ties in this test are allowed. The cap with strict inequality in the opposite direction is empty. For \(\lambda\ge0\), \(N\ge1\) and \(H\ge C_d\exp(\lambda/p)\),
\[
 \boxed{
           \log E\exp(\lambda D_H)
             \le C_d T H^{-m/2}\exp(-c_d H^r).
 }                                                                     \tag{1}
\]
Constants \(c_d,C_d\) are strictly positive and may be decreased or increased respectively. The same estimate holds for \(V-V_H\), where \(V_H\) counts sites y admitting a unit u with
\[
            u\cdot y>1-H/S,\qquad u\cdot y>u\cdot z
                                         \quad\text{for all }z\ne y.
\]
In particular for each \(\epsilon>0\), in both models,
\[
 \boxed{\quad
   \lim_{H\to\infty}\limsup_{N\to\infty}\frac1T
                    \log\Pr(V-V_H>\epsilon T)=-\infty .
 \quad}                                                               \tag{2}
\]
For \(S>2H\), the part of \(V_H\) in any angular region uses only sites of radial depth \(S(1-|y|)<H\) within scaled chord \(2\sqrt{2H}\) of the region, using scale \(\sqrt S\) on the sphere. A site's inclusion needs no information outside this neighborhood. Further, for each fixed \(\lambda\ge0\), \(\log E\exp(\lambda V)\le C_{d,\lambda} T\).

Use T12 (3) for the probability of convex position inside a compact convex body of positive volume, at equal sample and threshold counts. It is important that the bound there is uniform in the body. The argument below concerns the original iid or Poisson samples, without convex-position conditioning.

## 2. Counting convex subsets and empty regions

For m' independent uniform points in any compact convex body of positive volume, the probability of convex position is at most
\[
        (C_d/(m')^{p-1})^{m'}\le C_d^{m'}/(m'!)^{p-1}                  \tag{3}
\]
by T12 (3) when \(m'\ge1\). Use the value one for the empty choice. Take any deterministic finite collection of caps \(B_i\) of positive volume, using also B itself, and any Borel set A inside B. Let \(K\) be the number of global vertices in the union of the caps. Then
\[
 E[{\bf1}_{\{\text{no sites in }A\}} e^{\lambda K}]
     \le \exp\left(-N\mu(A)+
             C_d e^{\lambda/p}\sum_i (N\mu(B_i))^{1/p}\right).          \tag{4}
\]
Indeed expand the exponential as a subset sum with weight \((e^\lambda-1)\) per selected vertex. Assign each selected vertex to the first covering cap. Within any one cap its selected vertices must be in convex position. For numbers \(j_i\) selected with total J, sum over distinct labels and divide by \(\prod_i j_i!\). After choosing labels, drop all restrictions on their positions beyond the cap membership and the within-cap convex position. The original assignment used disjoint subsets of the covering caps, so this enlargement gives an upper bound even at overlaps. For the iid law the number of ordered distinct choices is at most \(N^J\), and the remaining N minus J points must avoid A, at cost at most \(\exp(-N\mu(A)+J)\). For the Poisson law the corresponding combined factor is exactly \(N^J\exp(-N\mu(A))\) by summing the Poisson series over the remaining count. Cap boundaries have zero volume. Thus (3) gives the upper bound
\[
       e^{-N\mu(A)}
            \prod_i\sum_{j\ge0}
                 \frac{(C_d e^\lambda N\mu(B_i))^j}{(j!)^p}.
\]
Each series with numerator \(x^j\) is at most \(\exp(p x^{1/p})\), by bounding the sum of pth powers by the pth power of the sum. This proves (4). With one whole ball and empty A it also gives the last assertion of §1.
## 3. Covering the exposed sites

Suppose \(H\le2S\), since a larger H gives zero. At each dyadic height \(h=2^j H\le2S,\ j\ge0\), take a deterministic chord net on the unit sphere of mesh \(\sqrt{h/S}/100\), cardinality at most \(C_d(S/h)^{m/2}\) by packing. At direction w of that net form the open cap
\[
           A_{h,w}=\{z\in B:w\cdot z>1-h/(100 S)\}.
\]
Suppose a vertex in the definition of \(D_H\) has supporting normal u with \(h\le S(1-u\cdot y)<2h\). Take the nearest w on this net. Then \(A_{h,w}\) is empty. In fact for \(z\in A_{h,w}\),
\[
  1-u\cdot z\le 1-w\cdot z+|w-u|\sqrt{2(1-w\cdot z)}
                              +|w-u|^2/2 < h/S
\]
since \(|z-w|^2\le2(1-w\cdot z)\). Thus \(u\cdot z>u\cdot y\), which is impossible for a site.

Of all empty net caps choose a disjoint subfamily greedily in decreasing h, using any fixed tie breaking. Each omitted empty cap meets a chosen one of height \(h'\ge h\), direction \(w'\). For the selected cap itself take \(h'=h,\ w'=w\). In either case
\[
         |u-w'|\le (1/100+2\sqrt{2/100})\sqrt{h'/S}<\sqrt{h'/S}.
\]
Since \(1-u\cdot y<2h/S\), the same dot product inequality gives \(1-w'\cdot y\le 5 h'/S\). Thus every vertex counted by \(D_H\) is in a cap \(B_{h',w'}=\{z\in B:w'\cdot z\ge1-5 h'/S\}\) of the chosen family.

For each fixed disjoint subfamily take A to be the union of the selected open caps and the covering caps in (4) to be these enlargements. By integrating ball sections the probability volume of a cap of height \(0<\delta\le1\) is comparable to \(\delta^r\) with constants depending only on d. Indeed its section at depth u has \((d-1)\)-volume proportional to \((2u-u^2)^{m/2}\). Consequently \(N\mu(A)\ge c_d\sum h^r\) and \(N\mu(B_{h,w})\le C_d h^r\), including enlargements covering the whole ball. Here the sums use the chosen family. Since \(r/p=m/2=r-1\), the exponent in (4) is at most \(-c'_d\sum h^r\) when \(H\ge C_d\exp(\lambda/p)\) for sufficiently large \(C_d\).

Sum over the possible disjoint subfamilies, using (4) and the covering property on the event of each choice. After the estimate just obtained one may sum the numerical bounds over every subset of net caps, including the empty subset. This gives
\[
  \log E e^{\lambda D_H}
      \le \sum_{h,w}\log(1+e^{-c'_d h^r})
      \le C_d\sum_{j\ge0}T (2^j H)^{-m/2} e^{-c'_d(2^j H)^r},
\]
which proves (1).

Every vertex of a finite sample in general position can be strictly exposed, also when the hull is lower dimensional. Thus \(0\le V-V_H\le D_H\). Markov's inequality at any fixed \(\lambda>0\), followed by \(H\to\infty\) and then \(\lambda\to\infty\), proves (2). Finally, if \(u\cdot y>1-H/S>0\), its radial depth is below H and its direction lies within scaled chord \(\sqrt{2H}\) of u. Every site preventing strict exposure in this test must satisfy the same bounds. The triangle inequality proves the asserted locality. The strict test is measurable by a countable dense set of normals, and the closed supporting test by compactness at each finite count. No assertion requires an individual cap to contain a prescribed vertex with uniformly positive probability.

# TRANSFER T12 · A uniform adjacent-count inequality in every dimension

26 December 2026. Take N iid volume-uniform sites in any compact convex body K with interior in fixed dimension \(d\ge2\). Write \(V_N\) for the number of hull vertices and \(p_j=\Pr(V_N=j)\). Put \(a=2/(d-1),\ p=1+a\). There are constants depending only on d such that for \(j_0(d)\le j\le N\)
\[
 \boxed{
    \frac{p_j}{p_{j-1}}\le
               C_d\frac{N-j+1}{j^p}\exp\left(C_d\frac{N-j}{j^p}\right).
 }                                                                    \tag{1}
\]
Thus uniformly over K, for \(k\to\infty\), \(m=N-k=o(k^p)\),
\[
 \boxed{
  \Pr(V_N\ge k)=p_k(1+O_d(m/k^p)),\qquad
  \Pr(V_N\ge k+l\mid V_N\ge k)\le (C'_d m/k^p)^l\quad(l\ge1)
 }                                                                    \tag{2}
\]
for integer l. In particular any conditional hull statistic has laws at total variation distance \(O_d(m/k^p)\) under the two events, taking the same measurable statistic on the N-list. One also has
\[
           \Pr(V_N\ge k)\le(C''_d N/k^p)^k,\qquad 1\le k\le N .        \tag{3}
\]
This covers \(k\gg N^{(d-1)/(d+1)}\) without smoothness or a fixed choice of container as N grows. It supplies no matching lower bound for individual ratios.

Use the pointwise deletion multiplicity and label separation in TRANSFER T1 §§2–3. The small inner hull argument is the geometric one in ANGULAR A1-v2-Nests §2, reproved below so its other conclusions are unnecessary. The extra step is to bound both the insertion region and the typical volume cost of deletion relative to the remaining hull. Unweighted successful-list ratios alone do not control the volume powers here.

## 1. Many deletions satisfying two inequalities

Let H be the full-dimensional hull of j vertices. By an affine change depending on H arrange \(\mathbb B\subset H\subset c_d\mathbb B\) with unit ball \(\mathbb B\). Indeed send a maximum-volume inscribed simplex to a fixed regular simplex of inradius one. Every point of H has each simplex barycentric coordinate at most one in absolute value by the replacement determinant, giving the outer bound.

There is a subset of at most \(j/4\) vertices with hull Q satisfying
\[
                    (1-C_d j^{-a})H\subseteq Q\subseteq H.             \tag{4}
\]
Take a \(\delta\)-net on the sphere of radius \(c_d+1\) of size at most \(C_d\delta^{-(d-1)}\) by packing, with \(\delta=B_d j^{-1/(d-1)}\). Project to H and include up to \(d+1\) vertices per projected point by Carathéodory. Take \(B_d\) sufficiently large and j sufficiently large thereafter. For each supporting point x of H with unit normal u choose \(t\ge1\) so \(x+tu\) lies on this sphere. For a net point \(x+tu+e,\ |e|\le\delta\), with projection y, the projection inequality gives
\[
      t\,u\cdot(x-y)\le -|x-y|^2-e\cdot(x-y)\le\delta^2/4.
\]
Compare support functions and use that the support of H is at least one. This proves (4).

Write \(H_i\) for H after deleting i. For every vertex outside the selected subset, \(Q\subseteq H_i\). At each point of H the total multiplicity of the sets \(H\setminus H_i\) is at most \(d+1\), by T1 §3. Hence summing over just these unselected vertices gives
\[
    \sum_{i\ {\rm unselected}} (|H|-|H_i|)
               \le (d+1)|H\setminus Q|\le C_d j^{-a}|H|.
\]
For at least \(j/2\) of all vertices both
\[
   |H_i|\ge(1-C_d j^{-p})|H|,\qquad
   x_i\in\big(H_i+C_d j^{-a}(H_i-H_i)\big)\setminus H_i               \tag{5}
\]
hold, increasing constants. Indeed the volume conclusion fails for at most \(j/4\) unselected vertices by averaging. For the other conclusion (4) gives \(x_i=(1+\epsilon)y\) with \(y\in H_i,\ 0\le\epsilon\le C'_d j^{-a}\), and \(0\in H_i\) in these coordinates. Here \(H_i-H_i=\{u-v:u,v\in H_i\}\). Both tests in (5) are affine invariant. They are measurable without selecting any particular simplex or approximating subset.

For any full-dimensional \(H'\) and \(0\le\epsilon\le1\),
\[
     |(H'+\epsilon(H'-H'))\setminus H'|\le C_d\epsilon |H'|.
\]
Apply the same simplex normalization to \(H'\), for which \(H'-H'\subseteq 2c_d\mathbb B\subseteq2c_d H'\). Scaling volume proves this claim.

## 2. Integrating a deletion

Let \(\mu\) be normalized volume on K and U the hull volume fraction. For \(j\le N\) write
\[
         I_j=\int{\bf1}_{\{\text{all vertices}\}}U^{N-j}\,d\mu^j,
                  \qquad p_j=\binom Nj I_j .
\]
This is the label separation in T1. The relevant integrals are positive, for example by perturbing vertices on a small interior sphere. Sum over the at least \(j/2\) choices in (5) and use exchangeability. For each retained \((j-1)\)-list of vertices, the removed site can lie only in a region of \(\mu\)-mass at most \(C_d j^{-a}U_{-i}\) by (5), even when dropping other insertion tests. For such a choice \(U^{N-j}\le U_{-i}^{N-j}\exp(C_d(N-j)/j^p)\). Thus
\[
       I_j\le C_d j^{-a}\exp(C_d(N-j)/j^p)\,I_{j-1}.
\]
The extra factor \(U_{-i}\) from the region supplies precisely the additional power in \(I_{j-1}\). The binomial ratio proves (1).

For \(j>k\) the bound in (1) is at most \(q=C'_d m/k^p\) once \(m/k^p\) is sufficiently small. Summing a geometric majorant proves the first assertion of (2). For the second, compare each \(p_{i+l}\) with \(q^l p_i\) for \(i\ge k\) and sum. At \(m=0\) the two assertions hold directly. The variation bound follows from the mass beyond k in the conditional mixture.

Finally take \(j_*=\lceil B N^{1/p}\rceil\) with B sufficiently large depending only on d. For \(k\ge j_*\), iterate (1) beyond \(j_*\) with ratios at most \(C N/j^p\le 1/2\). This gives
\[
   \Pr(V_N\ge k)\le 2(CN)^{k-j_*}(j_* !/k!)^p
                        \le (C''_d N/k^p)^k
\]
using \(k!\ge(k/e)^k\), \(j_*!\le j_*^{j_*}\) and \(j_*^p/N=O_d(1)\). For \(k<j_*\) enlarge the constant and use probability at most one. This proves (3).

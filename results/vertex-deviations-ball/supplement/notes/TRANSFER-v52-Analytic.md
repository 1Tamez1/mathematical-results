# TRANSFER T52 · An analytic neighborhood for vertex counts in the ball

26 December 2026. A multiscale division according to the least height needed to expose each site gives a cumulant bound of factorial order, even though no fixed localization radius works. The argument controls the log transform under a complex change in Poisson activity. It also bounds the influence of distant changes on a localized derivative of that logarithm.

## 1. Statement

Use the solid unit ball in fixed dimension \(d\ge2\) with volume probability \(\mu\), and set
\[
 m=d-1,\qquad r=(d+1)/2,\qquad S=N^{1/r},\quad T=S^{m/2},\qquad N\ge1 .
\]
Let V be the vertex count, zero on an empty sample. Write \(E_w\) for Poisson expectation with mean \(Ne^w\) and position law \(\mu\), extended by its normalized Poisson series for complex w. The entire transform
\[
                    E_w e^{zV}
\]
has no zeros for \(|z|,|w|\le\delta_d\) with \(\delta_d>0\) independent of N. On this polydisk its logarithm \(F_N(z,w)\) chosen zero at \(z=0\) satisfies
\[
                  |F_N(z,w)|\le C_d |z|T .                              \tag{1}
\]
All statements about closed disks below allow decreasing the positive radius so that the functions are holomorphic in a neighborhood. If M is the input count in the ordinary Poisson sample of mean N, then
\[
             \log E_0 e^{zV+wM}=N(e^w-1)+F_N(z,w).
\]
In particular for \(j\ge1,\ k\ge0\), the joint cumulant with j copies of V and k of M has absolute value at most \(T j! k! C_d^{j+k}\).

Here is a local form of (1). For \(H>0\), let \(V_H\) count sites strictly exposed by some unit normal at plane height \(>1-H/S\) as in T50. Split the vertices into the sites counted by \(V_1\) and those newly counted at each step from \(V_h\) to \(V_{2h}\), for dyadic \(1\le h<2S\). We call the former the base at scale one, distinct from the step at scale one. For each of these scales partition the directions into Borel cells as in §2. Node i consists of a cell at a scale \(h_i\) and its assigned sites from that step or base. There is a deterministic neighborhood \(D_i\) of expected input size \(O_d(h_i^r)\) at \(w=0\) determining those sites. One may enlarge it by any fixed factor in the scaled radii of §2, allowing the constants and \(\delta\) to depend on this factor.

At each assigned site y take a Borel weight \(g_i(y)\) of modulus at most one, allowed to depend measurably on the configuration in \(D_i\). Assignments and weights do not depend on the complex parameters. Let \(f_i\) be another such collection supported on sites whose directions have chord distance at most \(1/\sqrt S\) from a fixed direction o. Write
\[
    F(g,f;z,u,w)=
       \log E_w\exp\left(\sum_i\sum_{y\ {\rm assigned\ to}\ i}
                                          (z g_i(y)+u f_i(y))\right).
\]
For \(|z|,|u|,|w|\le\delta\), this logarithm exists with the same convention at \(z=u=0\), and
\[
 |F(g,f;z,u,w)|\le C(|z|+|u|)T,\qquad
                  |\partial_u F(g,f;z,0,w)|\le C .                     \tag{2}
\]
For \(R\ge1\) suppose two choices \((g,f),(\widehat g,\widehat f)\) agree at every node of scale \(h_i\le R^2\) whose center \(c_i\) has \(\sqrt S\,|o-c_i|\le R\). Then
\[
   \left|\partial_u\big(F(g,f;z,0,w)-F(\widehat g,\widehat f;z,0,w)\big)\right|
                           \le C e^{-cR},                              \tag{3}
\]
where the derivative means differentiation before setting \(u=0\). The convention includes zero weights on discarded nodes, and allows deterministic Borel masks within a cell as well as local tests. No arbitrary dependence on the configuration outside \(D_i\) is permitted. The proof uses the net geometry and shallow exposure test from T50 §3.

## 2. Scales, neighborhoods and simultaneous activation

Use maximal separated direction nets with chord separation \(\sqrt{h/S}/100\) at each scale. Assign directions to a nearest net point \(c_i\) with fixed Borel tie breaking. Directions of sites at the origin may be assigned arbitrarily since such sites are null. The last doubled height is at least \(2S\), so all vertices are counted almost surely, and each occurs only once. Write \(K_i\) for the number assigned to node i, with \(h_i=1\) on the base.

Choose B sufficiently large and fixed. Put
\[
 D_i=\{y:\ S(1-|y|)\le B h_i,\quad
                       \sqrt S\,|y/|y|-c_i|\le B\sqrt{h_i}\}
\]
up to the null origin. By T50 locality these neighborhoods suffice for the assignments if \(h_i<S/4\), and otherwise take B large enough to include the whole ball. In all cases \(N\mu(D_i)\le C h_i^r\) by angular area and radial integration, using \(N=S^r\). Join distinct nodes in a graph if
\[
             \sqrt S\,|c_i-c_j|\le 2B(\sqrt{h_i}+\sqrt{h_j}).
\]
This covers all intersections of the neighborhoods up to null sets. In its closed neighborhood \(\Gamma(i)\), the number of nodes at any scale b including any base there is at most \(C(1+h_i/b)^{m/2}\) by packing. Consequently, for every \(\gamma>0\),
\[
 \sum_{j\in\Gamma(i)}e^{-\gamma h_j^r}\le C_\gamma h_i^{m/2},
 \qquad
 \sum_{j} e^{-\gamma h_j^r}\le C_\gamma T .                            \tag{4}
\]
The total number of nodes with cells meeting the support disk of f at any one scale is bounded by an absolute dimension-dependent constant.

We claim that for any family A of nodes, under real Poisson mean between \(N/2\) and \(2N\),
\[
      \Pr(K_i>0\text{ for all }i\in A)
         \le C^{|A|}\exp\left(-c\sum_{i\in A}h_i^r\right).               \tag{5}
\]
For each active step node at h there exists a strictly exposed vertex with a witnessing unit normal n such that
\[
                   h\le S(1-n\cdot y)<2h.
\]
If \(h<S/4\), its normal is within scaled chord \(2\sqrt h\) of the direction of y. If \(h\ge S/4\), the entire sphere has scaled diameter at most \(4\sqrt h\). Take the nearest net direction v to n at this scale. It is among a bounded number of choices within scaled chord \(5\sqrt h\) of \(c_i\). The open cap \(v\cdot x>1-h/(100S)\) is empty by the dot-product comparison in T50 §3. It has \(N\mu\)-mass at least \(c h^r\).

Fix a choice of one such cap at each specified step node. Select disjoint caps greedily in decreasing h. Charge each omitted cap to a selected intersecting cap at scale \(a\ge h\), including each selected cap as charged to itself. For any one selected cap at scale a, centers of all nodes charged to it have scaled chord distance \(O(\sqrt a)\) from its direction since a point in a cap of height \(b/(100S)\) has Euclidean distance at most \(\sqrt{2b/(100S)}\) to its direction. Thus at scale h there are at most \(C(a/h)^{m/2}\) charged nodes by packing. Their total cost across the scales is bounded by
\[
                 C a^{m/2}\sum_{h\le a\ {\rm dyadic}} h^{r-m/2}
                                \le C' a^r ,
\]
using \(r-m/2=1\). The disjoint selected caps therefore have total \(N\mu\)-mass at least c times the sum of step costs. Pay the Poisson void probability, sum over all choices and absorb the base nodes, whose individual cost is one, in \(C^{|A|}\). This proves (5).
## 3. A finite expansion over connected node sets

Let \(A_i=\exp(\sum_{y\ {\rm assigned\ to}\ i}(z g_i(y)+u f_i(y)))-1\), and set \(s=|z|+|u|\). A crucial estimate over every nonempty node set Q is
\[
           \left| E_w\prod_{i\in Q} A_i\right|
                 \le (C s)^{|Q|}\exp\left(-b_0\sum_{i\in Q}h_i^r\right)
                                                                        \tag{6}
\]
for some \(b_0>0\). To see this, put \(D=\bigcup_{i\in Q}D_i\). Outside D the complex Poisson integral is one by normalization. Inside D the total variation bound on the measure is the real Poisson law of mean intensity \(N|e^w|\,d\mu\) times
\[
                 \exp\big(N\mu(D)(|e^w|-\Re e^w)\big)
                   \le \exp\left(C |w|^2\sum_{i\in Q}h_i^r\right).
\]
For a small constant \(\epsilon>0\) and \(s\le\epsilon/2\),
\[
                 |A_i|\le C_\epsilon s\,{\bf1}_{K_i>0} e^{\epsilon K_i}
\]
by the integral for the exponential difference. The assigned sites in Q are disjoint among the nodes, so \(\sum_{i\in Q} K_i\) is at most the number in D. By Cauchy–Schwarz and (5) the expectation of the product is bounded in absolute value by the displayed variation factor times
\[
   (C'_\epsilon s)^{|Q|}
        \exp\left(-c'\sum_{i\in Q} h_i^r+
                       \tfrac12 N|e^w|\mu(D)(e^{2\epsilon}-1)\right).
\]
Choose \(\epsilon\) small and then the radius for w small. The bound on \(N\mu(D)\) proves (6).

Introduce an auxiliary scalar t and \(l_i=\lceil h_i^r\rceil\). For any subset J of nodes put
\[
 Z(J)= E_w\prod_{i\in J}(1+t^{l_i}A_i),\qquad
 b(Q)= t^{\sum_{i\in Q}l_i} E_w\prod_{i\in Q} A_i.
\]
Use \(Z(\varnothing)=1\). On \(|t|\le1+\tau\) for some fixed \(\tau>0\), (6) gives
\[
        |b(Q)|\le (C_0 s)^{|Q|}e^{-b\sum_{i\in Q}h_i^r}                 \tag{7}
\]
for some \(b>0\). Formulae hold by absolutely convergent finite-intensity Poisson integrals. Disjoint separated node sets depend on disjoint Poisson restrictions and factorize for complex w as well by the Poisson series. Thus expanding the product and sorting terms by the connected component through \(i\in J\) yields
\[
      Z(J)=Z(J\setminus\{i\})
          +\sum_{\substack{i\in Q\subseteq J\\ Q\ {\rm connected}}}
                    b(Q) Z(J\setminus\Gamma(Q)),\qquad
       \Gamma(Q)=\bigcup_{j\in Q}\Gamma(j).                            \tag{8}
\]

We show simultaneously that these partition functions have no zeros and that the analytic log increments satisfy
\[
       |\log Z(J)-\log Z(J\setminus\{i\})|
                      \le q_i,\qquad
       q_i=8 C_0 s\, e^{-b h_i^r/2},                                   \tag{9}
\]
for sufficiently small s, with the branch through zero at \(s=0\). Use induction on \(|J|\). For the quotient of the last Z in (8) by \(Z(J\setminus\{i\})\), the induction hypothesis gives a bound
\(\exp(\sum_{j\in\Gamma(Q)}q_j)\) by successively deleting nodes. By (4) and small s, for every i,
\[
                 \sum_{j\in\Gamma(i)}q_j
                           \le (b/4)h_i^r .
\]
Thus the modulus of \(Z(J)/Z(J\setminus\{i\})-1\) is at most the sum over connected Q through i of \(\prod_{j\in Q} a_j\), where \(a_j=C_0 s\,e^{-3b h_j^r/4}\).

For completeness this connected sum is at most \(q_i/8\). Induct separately on the number of available nodes. Removing the root i of each Q leaves components, each with a neighbor of i chosen by a fixed rule as root. The chosen neighbors are distinct. Dropping disjointness and mutual separation between components after this choice upper bounds the sum by
\[
                  a_i\prod_{j\in\Gamma(i)\setminus\{i\}}
                       (1+q_j/8)
                       \le C_0 s\, e^{-b h_i^r/2}.
\]
Here only neighbors in the available set need occur, and the empty family accounts for Q a singleton. This proves the separate induction. Taking s small enough that \(q_i\le1\) gives a nonvanishing quotient, and the elementary log series gives (9). The branches from different removal orders agree since all logarithms vanish at \(z=u=0\). Summing (9) over deletions proves the first bound of (2) with t present or at \(t=1\). Choosing \(g=1,u=0\) gives (1) and Cauchy's inequalities give its cumulant consequence.

## 4. Local derivatives and the effect of distant masks

Delete from J all nodes whose cells meet the source disk. The resulting product no longer depends on u. By (9), (4) and the bounded number of such cells per scale, the difference of the two logarithms is bounded by \(C s\). Cauchy's inequality in a fixed disk for u gives the derivative bound in (2), uniformly on \(|t|\le 1+\tau\).

To prove (3), take J the full node set. The difference of the two derivatives is analytic and bounded on the same t disk. Near \(t=0\) the log expansion may first be taken in separate variables \(t_i\) in place of \(t^{l_i}\). A monomial in the logarithm with nonempty support Q vanishes unless Q induces a connected graph. Indeed, set all variables outside Q to zero. Disconnected components then factorize in Z, and logarithms add. Moreover the coefficient depends only on the masks and joint law at Q. Substituting back, a nonzero term in the differentiated difference must touch a source cell and a node outside the set of agreement. Its degree is at least \(\sum_{i\in Q}l_i\). If some scale exceeds \(R^2\) this sum is at least R. Otherwise a simple path from the source cell to a center at scaled distance greater than R shows
\[
                  R\le 1+C\sum_{i\in Q}\sqrt{h_i}
                         \le 1+C\sum_{i\in Q} l_i
\]
by the cell diameters and the adjacency rule. Thus the series has no terms below degree \(cR\) for large R. The bounded analytic function on the enlarged disk is \(O(e^{-c'R})\) at \(t=1\) by division by the corresponding power of t and the maximum modulus principle. This proves (3), enlarging the constant for bounded R. The same estimate with any fixed additional z or w derivatives follows on smaller polydisks.

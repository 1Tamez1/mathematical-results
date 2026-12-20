#import "style.typ": *
= The exceptional converse <sec-converse>

Let $q=n+1$, $k<=r$, $t>=0$ an integer and $M>=1$. Suppose the input vertices $lr({0,dots,n})^r$ have labels in $lr({0,dots,t})^k$ and tags in $[M]$. Any two vertices at distance at most one have labels at distance at most one. This includes every pair in a unit cell, including pairs involving exceptional vertices. Declare $B$ vertices exceptional. Assume that nonexceptional vertices with the same tag and labels at distance at most $2k$ have input distance at most an integer $d>=0$. Put
$ b=B/q^r, quad w=(2d+1)/q, quad m=r-k, quad U=M w^m, quad J=(4k+2)^k. $

#title[Lemma 11][Finite encoder inequality]
#emph[For the meshes in Theorem 3 and $I=lr({0}) union lr({i:1<=i<=k, R_i<=t})$,
#eq(12,[$ 1/cal(H)_k <= sum_(i=0)^k (i+2)^r U (w R_(i+1))^(k-i)
   + J sum_(i in I) (i+2)^r b (q/R_i)^i. $])
Also $q^r<=B+M(1+min{n,t})^k (d+1)^r$.
]

#lead[Proof] Move all coordinates simultaneously by at most one per step towards any specified vertex. The resulting shortest path shows the label map is nonexpanding. Its image has coordinate spans at most $min{n,t}$. For a fixed label and tag, the good inputs have coordinate spans at most $d$. This proves the separate counting assertion.

Map each vertex to its label. Inductively, for an elementary $i$-cell $a$, contract the already mapped boundary to the label of the lower corner of $a$, using the target version of $K_z$ in #see(3). The mapped boundary is closed by induction, with even augmentation when $i=1$. The contraction identity gives the chain law. All cells produced lie in the smallest coordinate box containing the vertex labels of $a$. Indeed the corresponding boxes for the facets are nested in it, and every sweep stays between the old and new coordinates. This works also above the target dimension, where the proposed filling is zero and the same identity proves its boundary must vanish. Write $F$ for the resulting chain map. In particular any target face $sigma$ reached from $a$ has lower corner within $k$ of the label of the lower source corner. For $k>0$ the box argument even gives distance at most one.

Fix a target $i$-face $sigma$. Call a source vertex a candidate if its label is within $k$ of that target corner. For each tag, take a good candidate of that tag as representative $v$ whenever possible. By the $2k$ hypothesis all good candidates of that tag lie within $d$ of $v$. Charge the bad candidates individually, each with itself as representative and radius zero. A specified bad vertex is a candidate for at most $J$ target cells over all degrees. Each target axis allows at most $2k+1$ possible lower coordinates and two shapes, a vertex or an edge.

A representative of radius $d$ costs at most $2^r w^(r-i)$ in the cubical norm. For each set of $i$ active axes, if the evaluation is odd some elementary face of the sampled box contributes. Its lower corner agrees with the sampled coordinate on each inactive axis. The probability of meeting all $r-i$ constraints there is at most $w^(r-i)$ by independence, and there are $binom(r,i)<=2^r$ axis sets. The radius-zero bound uses $1/q$ in place of $w$.

There is also a direct ordered-tuple proof. Use $F compose Q$ and independent uniform vertices $X_0,dots,X_i$. Every fixed coordinate of a contributing source cell is inherited from some tuple entry by #seeq(10), possibly a different one on each axis. A representative pays
$ w^(-i) product_(ell=1)^r lr((w + sum_(a=0)^i ind_{abs(X_(a,ell)-v_ell)<=d})). $
This is at least one whenever a cell with the required lower corner contributes. There are $r-i$ fixed axes with a hit and $i$ remaining factors at least $w$. Independence across axes bounds its expectation by $(i+2)^r w^(r-i)$. Again use $d=0$ separately for the bad vertices. In both versions we can therefore take
#eq(13,[$ g_i=M(i+2)^r w^(r-i), quad D_i=J B(i+2)^r q^(-(r-i)). $])
The local exceptional price is the number of bad candidates times $(i+2)^r q^(-(r-i))$. Substitution in #seeq(9) gives #seeq(12). The finite-target proof also applies when $t=0$. #done

#lead[Matching the constants directly] The box proof gives exactly the same #seeq(12) even if we bypass the ordered tuples altogether. Retain the $binom(r,i)$ choices of orientation instead of bounding their number by $2^r$. This replaces $(i+2)^r$ by $binom(r,i)$ in both terms of #seeq(13). In particular there is only one orientation in degree zero. The larger coefficient from the direct proof of #seeq(9) is absorbed because
$ 1+2r(k+1) <= (k+2)^2 (1+r/2), quad (1+r/2) binom(r,i) <= (i+2)^r. $
For the first inequality expand the difference to get $k^2+4k+3+r k^2/2$. For the second, $1+r/2<=(3/2)^r$ by Bernoulli's inequality. Use $binom(r,0)=1$ in degree zero and $binom(r,i)<=2^r$ for $i>=1$. This gives the very same quota below and a second proof of the positive-noise converse.

== Extracting a scale without asymptotic rounding

Fix once for all
$ eta=min lr({1/2,1/(4(k+1) cal(H)_k J (k+2)^r)}). $
If $b<=1/2$, then either $U>=eta$ or some $1<=j<=k$, $s=k-j+1$, and $y$ satisfy
#eq(14,[$ 0<y<=t, quad eta<=U(2w y)^s, quad eta y^j<=b q^j. $])

To prove this, assume $U<eta$. Then $0<w<1$ since $M>=1$. The count in Lemma 11, using $d+1<=2d+1$, gives $1<=b+U[w(1+min{n,t})]^k$. Thus $k,t>0$. When $b>=eta$, choose $j=1$ and $y=(1+min{n,t})/2$. This works since $y<=t$, $y<=q$ and $1-b>=eta$.

Suppose $b<eta$. Choose $R_j$ to be the *largest power of two* with $U(w R_j)^(k-j+1)<=eta$. It exists since one is feasible, $U,w>0$ and the exponent is positive. Feasibility at exponent $s$ implies feasibility at exponent $s-1$. When $w R_j>=1$ the power decreases, and when $w R_j<=1$ use $U<eta$. Thus the meshes nest. The first sum of #seeq(12) is at most $(k+1)(k+2)^r eta<=1/(4 cal(H)_k)$, including its last term. If $b(q/R_i)^i<=eta$ for all $i in I$, the second sum with factor $J$ is at most $1/(4 cal(H)_k)$ as well. This contradicts #seeq(12). A violating index $j$ is positive since $b<eta$. Use $y=R_j<=t$. The violation gives the last bound of #seeq(14), and infeasibility of the doubled mesh gives the middle one. The argument includes equality at the quota.

#lead[Eliminating and restoring the scale] More generally let $w,U,p>=0$ and $eta,T,Z>0$. For fixed $j,s>=1$ the existence of $0<y<=T$ with $eta<=U(2w y)^s$ and $eta y^j<=p Z^j$ is equivalent to
#eq(15,[$ eta<=U(2w T)^s, quad eta^(j+s)<=U^j p^s (2w Z)^(j s). $])
Raise the first bound involving $U$ to the $j$-th power and use the bound on $y^j$. Conversely #seeq(15) forces $p>0$. Set $v=(p Z^j/eta)^(1/j)$. The second inequality gives $eta<=U(2w v)^s$ after taking a $j$-th root. Both $T$ and $v$ satisfy this lower constraint, so $y=min{T,v}$ works. This proves that retaining the scale and using the polynomial converse give exactly the same alternative.

== Applying the finite inequality

Take the grid #seeq(4) and label $x$ by $floor(t f(x))$ coordinatewise. Since $L t<=q$, movement by one grid step in any combination of axes changes every label by at most one. For points with labels within $2k$, each true output coordinate differs by at most $(2k+1)/t<=delta$. If the tags agree and both points are good, use the first point's output as the common reading. The corresponding integer vertices are at distance at most
$ d=floor(2 epsilon q), quad w<=(4 epsilon q+1)/q<=5 epsilon. $
These implications do not require any continuity of the tags or the decoder. They only use the single common Lipschitz signal and the closed-noise guarantee.

Assume $0<delta<=epsilon$. Write $C_k=2k+3$, $T=C_k/delta$. Then $N<=L t$, $t+1<=T$ and $q<=L t+1<=L T$. Set $U'=M(5 epsilon)^m$. Increasing the upper bounds in #seeq(14) gives
#eq(16,[$ U'>=eta quad "or" quad 0<y<=T, quad eta<=U'(10 epsilon y)^s, quad eta y^j<=p (L T)^j $])
for some $1<=j<=k$ in the second alternative. Thus even a code required to pass only this finite law satisfies the following dichotomy.

- The first alternative gives $M>=eta N^m/5^m$. At $p=0$ this is forced.
- The second alternative requires $p>0$. Put $E_j=max{1,1/(L p^(1/j))}$. Since $0<eta<=1$, the two bounds on $y$ give $y<=C_k/(delta eta^(1/j) E_j)$. Hence
  $ M >= eta^(1+s/j)/(5^m (10C_k)^s) N^(m+s) (delta E_j)^s. $
  Here $m+s=r-j+1$, so the right side is a fixed dimensional multiple of $A_j$.

The minimum of the finitely many displayed positive constants works simultaneously for every stage. Combining with #seeq(5), the trivial lower bound one and the sampling argument in #see(2) proves the lower half of #seeq(3) for $delta>0$. When $delta>=epsilon$, #seeq(5) alone dominates the minimum, including at the common endpoint. For $p=0$ the same argument gives the all-points order from below even for a code correct outside a uniform null set.

== The original finer labels

#title[Lemma 5][A second grid giving the same obstruction]
#emph[Suppose $1<=k<=r$, $0<delta<=epsilon$ and a code passes for uniform measure. Take $q=ceil(4L/delta)$ vertices per axis. There is a translate of the corresponding grid and an augmentation-preserving chain map using precisely the vertex labels $floor(2f(x)/delta)$, with side $t=floor(2/delta)<=3/delta$ and cubical bounds
#eq(17,[$ g_i=M(2k+1)^k (k+2)^r (5 epsilon)^(r-i), quad D_i=J(k+2)^r p q^i. $])
]

#lead[Proof] Choose the translate as in #see(2). The label variation on a cell is at most one since $2L/(delta q)<=1/2$. Apply the same chain extension. In counting the good candidates only, refine a tag by the label residues modulo $2k+1$ on every coordinate. Labels within $2k$ with equal residues coincide. Their true signals differ by at most $delta/2$, so the same recovery bound applies. There are at most $M(2k+1)^k$ refined tags. This accounting step makes no change to the actual encoder or the transmitted alphabet. Use $d=floor(2 epsilon q)$ and $1/q<=epsilon$ in the cubical proof of #seeq(13) to obtain #seeq(17). #done

In particular the original mesh yields the same converse on its own. Use #seeq(13) *before* replacing $w$ by $5 epsilon$, with $M$ replaced by $M(2k+1)^k$. Now $q<=5L/delta<=L T$ and $t<=T$. Thus #seeq(14)–#seeq(16) still apply with this fixed tag factor. This gives a second route from #seeq(8) to the exceptional obstruction and separates the continuum sampling issue from the choice of finite label resolution.


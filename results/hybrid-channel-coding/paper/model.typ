#import "style.typ": *
= The coding problem <sec-model>

Let $X_r = [0,1]^r$, with the maximum norm, and let $[M]$ denote an alphabet of $M$ symbols. We use $X_0$ for the one-point space. Throughout,
$ r,k in ZZ_(>=0), quad L >= 1, quad 0 < epsilon <= 1, quad 0 <= delta <= 1, quad 0 <= p <= 1/2, quad N = 1/epsilon. $
The parameters $epsilon$ and $delta$ play different roles. The first is a tolerance in the reconstructed vector. The second is a bound on measurement error.

A deterministic code has a single $L$-Lipschitz map $f:X_r -> X_k$, a Borel map $a:X_r -> [M]$, and a Borel map $G:[M] times RR^k -> RR^r$. The receiver sees the message and a possibly corrupted real vector. The same $f$ applies to every message. The decoder may be discontinuous, and we impose no complexity restriction. A point $x$ is *good* if
#eq(1,[$ norm(G(a(x), f(x)+w)-x)_infinity <= epsilon quad "for every" w in RR^k "with" norm(w)_infinity <= delta. $])
Thus correctness at a point includes every choice of signs and all equality cases. Equivalently, test every reading in the closed ball about $f(x)$. Clipping the reconstruction to the input cube can only decrease the error.

Write $M_all$ for the least alphabet admitting a code good everywhere. Write $M_p$ for the least $M$ such that
#note[
  for every Borel probability $mu$ on $X_r$ there exist a code of size at most $M$ and a Borel set $E subset.eq X_r$ with $mu(E) <= p$ such that every $x in X_r without E$ is good.
]
The code may depend on $mu$. Unused messages can always be added. If a single fixed deterministic code is required to meet this bound for every $mu$, point masses force goodness everywhere. At $p=0$, a null exceptional set can make a difference when $delta=0$.

For positive functions $F,H$ we write $F asym H$ if $H/D <= F <= D H$ with one $D>=1$ depending only on the indicated fixed dimensions. The notation $F less H$ keeps the upper inequality. Constants never depend on $L,epsilon,delta,p$ or the prior. A fixed side-information problem may contribute additional fixed constants. If $H>=1$, the least fixed message length $ceil(log_2 F)$ differs from $ceil(log_2 H)$ by at most $ceil(log_2 D)$, by the two inequalities and subadditivity of the ceiling. Indeed an alphabet of size $F$ embeds in the $2^b$ binary strings of length $b$ precisely when $F<=2^b$.

#title[Theorem 1][All scales]
#emph[For all $r,k$, the all-points answer is
#eq(2,[$ M_all asym U := max{1, N^(r-k), N^r delta^k, ((N delta)/L)^r}. $])
Use the usual integer powers, with $0^0=1$ wherever a dimension vanishes. The worst-prior answer has the following cases.
]

- If $r=0$, both sizes are one. If $k=0$, both have order $N^r$.
- If $k>=r$, or if $delta>0$ and $p=0$, then $M_p asym M_all$.
- For $1 <= k<r$ and $p>0$, set $m=r-k$, $s_j=k-j+1$ and
  $ A_j = N^(r-j+1) [delta max{1,1/(L p^(1/j))}]^(s_j), quad 1<=j<=k. $
  Then
  #eq(3,[$ M_p asym max{1,N^r delta^k,min{N^m,A_1,dots,A_k}}. $])
- At $delta=p=0$ with $1<=k<r$, the answer is of order $N^(r-1)$ for $k=1$ and *exactly one* for $k>=2$. At $delta=0$, $p>0$ and $k>=1$, one message always suffices.

The uniform probability on the cube witnesses every lower bound on $M_p$. For $M_all$ in the noiseless dimension-reducing case, the extra obstruction concerns the entire cube. An almost-sure requirement for the uniform law alone can lose that obstruction.

== How the bounds fit together

The natural volume lower bound $N^r delta^k$ counts distinct robust readings. The additional factor from discarding few points appears most clearly on writing
$ A_j = N^m (N delta E_j)^(s_j), quad E_j = max{1, 1/(L p^(1/j))}. $
In stage $j$ the receiver needs $s_j$ stable analog coordinates. At most $j-1$ can be in transition. A single input axis can interrupt at most one coordinate. The event that $j$ axes interrupt at once has probability controlled by a $j$-th power. In the converse the same power arises from the probability that a particular $j$-face survives coarsening. Its price competes with the spread of a coefficient one degree lower, hence the power $k-(j-1)$ on the other side.

For example, let $r=4$, $k=2$, $L=1$, $delta=N^(-2)$ and $p=N^(-1)$, with $N>=2$. The volume term is one, the all-points tail is $N^2$, and the two stage prices are $N^2$ and $N^(3/2)$. The second stage attains the latter exponent while tolerating one interrupted coordinate. For any fixed $p>0$, the first stage alone bounds #seeq(3) by $p^(-k) max{1,N^r delta^k}$. This last simplification has a constant depending on $p$.

#lead[Proof structure] We give the counting and sampling arguments first. The multiscale inequality in #see(3) is an independent result. It supplies the exceptional converse in #see(4). The staggered residue construction in #see(5) proves the matching upper bound directly from the real parameters. Section 6 handles extra outputs and #see(7) treats zero noise. Those arguments prove Theorem 1. We then derive the transitions, the finite test and the public-coin consequences. The full edition also treats the scalar modulus, side information, probability vectors and skeletons. The proofs use standard facts from analysis, measure theory, linear algebra and the descriptive set theory cited at the end.

#lead[Notation for the proof] All balls and faces are closed unless specified. The norm on vectors is always the maximum norm. We use $floor(t)$ and $ceil(t)$ with their usual endpoint conventions. Products over zero factors are one. All finite averages below include repetitions when the sampled entries are independent.


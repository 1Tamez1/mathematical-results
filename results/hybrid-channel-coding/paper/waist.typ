#import "style.typ": *
== A single fiber at every resolution <sec-waist>

We give a second proof of the all-points obstruction, and a stronger statement that does not require Lipschitz continuity. It uses Lemma 4 directly, without changing mesh in different degrees.

#title[Continuous waist][A lower bound for arbitrary covers]
#emph[Let $0<=k<r$, $m=r-k$ and $D=(2k+1)^k 2^r 5^m$. For any continuous $f:X_r -> RR^k$ there exists a *single* $y in f(X_r)$ such that every finite cover of $F_y=f^(-1)(y)$ by closed balls of radii $rho_i>=0$ satisfies
#eq(30,[$ 1 <= D sum_i rho_i^m. $])
For the same $y$, every countable cover by sets $T_i$ satisfies $sum_i diam(T_i)^m>=1/D$. In particular the $m$-dimensional Hausdorff measure, defined using sums of powers of diameters, is at least $1/D$.
]

#lead[Proof] By compactness, an injective affine rescaling of the range first puts it inside $X_k$ without changing the fibers. Fix $0<u<=1$. We first find $y_u in f(X_r)$ such that #seeq(30) holds for all finite covers of the tube $lr({x in X_r : dist(f(x),y_u)<=u})$ by balls of radii $rho_i>=u$.

Choose $t=ceil((2k+1)/u)$. By uniform continuity choose a grid of $q$ vertices per axis, spaced by $1/q$, with $1/q<=u$ and variation of $f$ at most $1/t$ on each unit grid cell after scaling. Map vertices to $floor(t f(x))$ and extend as in #see(4). By Lemma 4 some target $h$-face $sigma$ has coefficient norm at least $(2k+1)^(-k)$. Call a vertex a candidate if its label is within $k$ of the target lower corner. There is a candidate since the coefficient is nonzero. Put $y_u=f(v)$ for any one candidate $v$. All candidate labels are within $2k$ of each other and their true values are within $u$ of $y_u$.

Consider a cover of this tube as above. If some $5rho_i>=1$, #seeq(30) follows at once. Otherwise in each ball meeting the grid choose a grid representative. All grid points in that ball are within $2rho_i$ of its representative. A box contributing to $sigma$ must have an elementary face with lower corner in one of these balls. As in #see(4), the probability cost on the inactive axes is at most
$ lr(((2 floor(2rho_i q)+1)/q))^(r-h) <= (5rho_i)^(r-h) <= (5rho_i)^m. $
Summing over the balls and at most $2^r$ orientations gives #seeq(30), as claimed. In particular $y_u$ was chosen before the cover.

Take $u$ tending to zero along a sequence, and pass to a subsequence on which $y_u$ converges to $y in f(X_r)$. Fix any finite cover of $F_y$ by closed balls and any $d>0$. Enlarge every radius by $d$ and take the corresponding open balls. The complement of their union in $X_r$ is compact and its image misses $y$, so all sufficiently late tubes lie in this union. Also $u<d$ eventually. Thus #seeq(30) holds with every $rho_i$ replaced by $rho_i+d$. Let $d$ decrease to zero, proving the assertion for closed balls including radius zero.

For a countable cover by sets $T_i$, indexed from zero, discard empty members and assume the diameters are finite. For any $d>0$, put an open ball at a point of each $T_i$, with radius satisfying
$ rho_i^m = diam(T_i)^m + d 2^(-i-1). $
These open balls cover $F_y$, which is compact, so finitely many suffice. Apply #seeq(30) to their closures. We get $1/D<=sum_i diam(T_i)^m+d$. Send $d$ to zero. This also proves the Hausdorff measure claim by restricting to arbitrarily small diameters. #done

Taking $M$ equal-radius balls about the decoder outputs at this $y$ proves $N^(r-k)<=D M$ for any continuous all-points encoder, independently of the tag regularity. Only the existence of an appropriate tag for each input is needed. The constant here is explicit and is not claimed to be sharp.

== From full measure to every point with a smaller noise ball

There is a further exact statement at $delta>0$ and $p=0$. Given a code good on a dense subset $S$ of the cube, one can retain the same analog map, decoder and alphabet, changing just the digital rule, to obtain a *single* legal code good at every point for every noise radius $0<=d<delta$. In particular
#eq(31,[$ M_(all)(epsilon,d) <= M_(0)(epsilon,delta) quad (0<=d<delta). $])

Indeed take the closure of $S inter a^(-1)(i)$ for each tag $i$. They form a finite closed cover. At $x$ choose the first containing set, a Borel rule. For this tag $i$ there are good $x_n$ with tag $i$ tending to $x$. If $norm(z-f(x))_infinity<delta$, the *same* reading $z$ is admissible eventually at $x_n$ by continuity. Pass to the limit in $dist(x_n,G(i,z))<=epsilon$. This works for each $z$ with no continuity assumption on $G$. A full uniform measure good set is dense even up to the boundary, since every nonempty relatively open subset has positive volume. This proves #seeq(31). The strict radius gap is used only to ensure eventual admissibility and is retained in the statement.


#import "style.typ": *
#let card=math.op("card")
= Congestion on grid skeletons <sec-skeleton>

Let $n>=1$ be an integer and $R>=1$ real. In the cubical grid on $[0,n]^r$ let $K_(n,h)$ be the union of the elementary closed $h$-faces. This includes all lower faces for $0<=h<=r$. For a continuous $f:K_(n,h)->[0,R]^k$ count, at each center $z in RR^k$, how many of these $h$-faces have images meeting the closed unit ball about $z$. Let $D(n,R)$ be the least possible maximum count. No injectivity is imposed.

#title[Theorem 9][Congestion at every side length]
#emph[For $0<=h<k<=r$ we have
#eq(54,[$ D(n,R) asym max lr({1, n^r/R^k, n^(r-h)/R^(k-h)}). $])
The upper bound is attained up to a dimension-dependent factor by restricting a map on the full cube with Lipschitz constant at most $R/n$. Consequently the side scale for bounded congestion is $n^((r-h)/(k-h))$.
]

== Overlap in a projection

We prove a point statement. Let $0<=j<=h<=r$. For any continuous $g:K_(n,h)->[0,R]^j$, $R>0$, there is $z$ with
#eq(55,[$ n^(r-j) <= C_(r j) #h(2pt) card lr({a:dim a=h, z in g(a)}), quad
    C_(r j)=(2j+1)^j (j+2)^r 3^r. $])
First replace $z in g(a)$ by intersection with a closed unit ball around $z$. Use $m=ceil((j+1)R)$ and quantize $g/R$ in units of $1/m$ by taking floors. Subdivide every input edge into $t$ equal parts, choosing $t$ large enough by uniform continuity on the compact skeleton. Any two fine vertices in the skeleton at maximum distance at most $1/t$ have integer labels within one. Give the other fine vertices arbitrary labels in $lr({0,dots,m})^j$. The chain extension by contraction of #see(4) exists for any vertex labels. The proximity estimate is local to cells in which adjacent labels are close, including their facets.

Take tuples of vertices of the *original* grid. Regard them as fine vertices by multiplication by $t$, and apply $Q$ of #seeq(10) on the fine grid followed by the extension. This is a chain map on the original ordered tuples, since reindexing all entries commutes with deletions. Lemma 4 gives a target face $sigma$ of some dimension $i<=j$ whose coefficient has mass at least $(2j+1)^(-j)$.

If the coefficient is nonzero for a tuple, some fine $i$-face $b$ contributes. Each fixed coordinate of $b$ comes from a tuple member in that coordinate, so is an original vertex coordinate. On each varying axis the fine interval lies in one closed original elementary interval. Therefore $b$ is contained in an original $i$-face $a$ whose fixed coordinates are inherited from the tuple. Enlarge $a$ to an $h$-face $c$, choosing an incident interval on each added axis, including at the boundary. All vertices of $b$ and its facets are in the skeleton. The localization estimate of #see(4) puts the lower corner label of $b$ within $i$ of the lower corner of $sigma$. Quantization adds at most one, so $g(c)$ meets the ball of radius $(j+1)R/m<=1$ about the rescaled lower corner of $sigma$. The center is common to all these tuples.

For any particular such $c$, the lower corner of $a$ is within one of that of $c$. On the $r-i$ fixed axes some tuple entry therefore lies within one of the corresponding coordinate of this latter corner. Use the ordered-tuple estimate preceding #seeq(13) with $q=n+1$, $d=1$, and pay once for each touched $h$-face. Its expected contribution is at most $(i+2)^r (3/(n+1))^(r-i)$. If $B$ faces are touched, then
$ 1<= (2j+1)^j B (i+2)^r (3/(n+1))^(r-i) <= C_(r j) B/n^(r-j). $
This is the unit-ball version of #seeq(55). The proof uses continuity only on the given skeleton.

To obtain an exact projected point, apply the unit-ball result to $g/d$ for each $d>0$. Rescaling gives the same count in a ball of radius $d$. Recenter at any one of the counted image points and enlarge to radius $2d$ to keep the center in $[0,R]^j$. Along $d=1/(l+1)$ take a convergent subsequence of centers. Each closed face has compact image. If that image misses the limiting center, it misses every sufficiently late ball. As there are only finitely many faces, eventually all counted faces contain the limit in their images. This proves #seeq(55).

For the original map take $g$ to be the first $j$ coordinates. For every face counted at $z$ choose a witnessing point in its image. Floor each of its other $k-j$ coordinates. The resulting integer vector together with $z$ is within one of that point. There are at most $(floor(R)+1)^(k-j)<=(2R)^(k-j)$ such centers. Thus a bound $M$ on unit-ball congestion implies
$ n^(r-j)<=C_(r j) (2R)^(k-j) M. $
Use $j=0$ and $j=h$. At least one face exists, giving the remaining lower bound. This proof includes the discrete case $h=0$.

== An everywhere-defined signal with few preimages per ball

Use the normalized input $x/n$, a cube code of speed one with $a=n$, accuracy $1/n$ and noise $1/R$, and set $f(x)=R f_(0)(x/n)$ for its signal $f_0$. We require recovery only for normalized skeleton points. The resulting map on $[0,n]^r$ takes values in $[0,R]^k$ and has Lipschitz constant at most $R/n$.

Write $m=r-k$ and $s=k-h$. For $R<=n$, projection with residues uses at most
$ (4n/R+2)^(k)(n+1)^m<=6^k 2^m n^r/R^k $
symbols. Otherwise put $G=R/n>=1$, $W_0=1+(1+k)k!$ and $D=32k W_0$. For $G<=D$, projection uses at most $6^(k)(n+1)^m$, within a fixed factor of $n^m/G^s$. For $G>D$, use #see(5) with $B=floor(G/D)$, $sigma=4/R$ and $S=2$. Take the fixed seed whose every bank index is one. Since $G a/R=1$ and $S G a/R=2$, #seeq(20) holds with $L=1$ and this choice of $D$.

At any point of an elementary $h$-face there are at most $h$ noninteger coordinates. An integer coordinate has tick zero, whereas all the chosen slots have indices at least $k$. Thus at most $h$ axes are busy, and at least $s=k-h$ channels survive everywhere on the skeleton. The decoding proof of #see(5) works deterministically. By #seeq(24) and $G<=2 D B$, the number of tags needed is
$ O_(r,k) lr((1+n^m/G^s))=O_(r,k) lr((1+n^(r-h)/R^(k-h))). $

It remains to relate a count of symbols to the required face count. Fix a ball with center $z$. All points mapping into it can give the same reading $z/R$ for the normalized code. For each tag the decoded vector multiplied by $n$ therefore lies within one of every such skeleton point with that tag. An elementary face with a point this close to a given vector $y$ has integer lower coordinate in $[y_i-2,y_i+1]$ on each axis. There are at most four choices per axis, and two possible shapes, vertex or interval. Thus at most $8^r$ faces are possible per tag. This argument counts all incident closed faces even at a vertex shared by many of them. It uses no transmission in the geometric problem. The auxiliary tags bound the count for the single continuous map $f$.

Finally $R_(star)=n^((r-h)/(k-h))>=n$ and $R_(star)^(k-h)=n^(r-h)$. For $R>=R_(star)$ both ratios in #seeq(54) are at most one. Conversely a bound $M$ implies $R_(star)^(k-h)<=C_(r h) 2^(k-h) M R^(k-h)$. This establishes the side threshold and completes the proof. #done


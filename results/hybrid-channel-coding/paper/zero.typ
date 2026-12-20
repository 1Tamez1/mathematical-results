#import "style.typ": *
= Exactly zero noise <sec-zero>

There are three different issues at zero noise. A code good everywhere must cover every entire fiber. A code with a null exceptional set can lose a full fiber. With one scalar, however, a separator argument still forces many messages under the uniform law.

== Covering whole fibers

Let $r=k+m$ and suppose a code with $M$ messages succeeds everywhere at zero noise. For each reading $y in X_k$, the $M$ centers $G(i,y)$ cover $f^(-1)(y)$ by closed balls of radius $epsilon$. For this fixed $y$ put
$ K_y=lr({x in X_r : dist(x,G(i,y))>=2 epsilon " for every " i}), quad
    U_y=RR^k without f(K_y). $
Then $K_y$ is compact and $U_y$ is an open neighborhood of $y$. This uses continuity only of $f$. In particular no preimage of a digital tag has been assumed closed. A Lebesgue number for this open cover of $X_k$ gives $eta>0$ such that for every $z in X_k$ the inputs with $norm(f(x)-z)_infinity<eta$ are covered by $M$ fixed balls of radius $2 epsilon$ depending on $z$.

Choose $0<d<eta$ with $d<=min{1,2 epsilon}$. Form the clean integer vector $q=floor(f(x)/d)$ and use the fixed centers at $z=d q in X_k$. Send one covering index together with $q$ modulo three on each axis. A reading within $d$ of $f(x)$ gives an integer vector after flooring in units of $d$ which differs from $q$ by at most one on every axis. The residues uniquely restore $q$, so the receiver can return the indicated center. The covering index can be chosen as the least feasible index, giving Borel rules by the countably many possible nodes. Even arbitrary choices suffice for the finite inequality of #see(4).

Apply the $p=0$ alternative of #seeq(16) with noise $d$ and accuracy $2 epsilon$. Its proof only needs positive accuracy, including if $2 epsilon>1$. We obtain
#eq(28,[$ eta_0 <= M 3^k (10 epsilon)^m, $])
where $eta_0$ is the fixed quota of #see(4). In particular $M more N^m$. Projection in #see(2) gives the reverse bound. There is no appeal here to a zero-noise limit of an inequality about a different code, or to an external waist theorem.

== Two real outputs, or one with positive failure

Let $r>=1$, $a=ceil(N)$, and take a common shift $u$ on all axes. Define the cell index $c(x)$ and the height $H(x)$ by
$ c_(i)(x)=floor(a x_i+u), quad H(x)=a^(-1) min_i dist(a x_i+u,ZZ). $
The planes are taken in the entire ambient space, so a boundary point of $X_r$ need not be on a plane. The height is 1-Lipschitz and at most $1/(2a)$. Give the countably many cell labels distinct marks $v(c) in (0,1]$, for instance reciprocals of different positive integers. The corner $(c-u)/a$ of a cell is within $1/a$ of every point with that label. It may be clipped to the cube.

For $k>=2$ use the signal $(H,H v(c))$ with zero padding, and no digital information. It is 1-Lipschitz on each cell. For different labels at least one coordinate interval meets a plane, so the two heights are each at most the distance of the points. Both second coordinates are nonnegative and bounded by their respective heights. This proves the global Lipschitz bound, including on the planes. At positive height, division of the two received values gives the mark without error. Inverting the countable set of marks and using a default elsewhere is Borel.

For a fixed $x$, only finitely many $u in [0,1]$ put it on a plane. Thus a uniform shift succeeds almost surely for each input, with joint Borel rules, since floors and the height are jointly Borel and the corner uses the same shift. For a given prior one can choose a deterministic shift with zero mass on the planes, either by integration or by avoiding the countably many atoms of the coordinate marginals and their integer translates. This proves the exact one-message assertion for $k>=2$ even at $p=0$.

For a single output and $p>0$, start with such a shift. Choose $d>0$ with $mu lr({H<=d})<=p$ by continuity from above. Send $min{d,H} v(c)$. The same Lipschitz proof applies, and the mark is recovered by division by $d$ outside this Borel exceptional set.

There is also a finite public version of the scalar construction. Put $P=ceil(r/p)$ and take shifts $j/(2P)$ for $0<=j<P$, with $d=1/(8P a)$. For a fixed $x$ and coordinate $i$, at most one shift makes $a x_i+u$ lie within $1/(8P)$ of an integer. Two such shifted values are less than $1/2$ apart, so the integers would coincide and their shifts would be within $1/(4P)$, below the spacing. Thus at most $r<=p P$ seeds fail, simultaneously for every input in the sense of the pointwise certificate bound.

== A scalar cannot hide the separator in a null set

#title[Proposition 6][One scalar, no noise and zero exceptional mass]
#emph[If $r>=1$ and a Lipschitz scalar code is good outside a uniform null Borel set, then
#eq(29,[$ N^(r-1) <= 8^(r-1) 8(r+1) M. $])
No Lipschitz constant occurs in this bound.
]

#lead[Proof] For $epsilon>=1/8$ use $M>=1$. Otherwise take $q=floor(N/8)+1$. Then $2 epsilon<1/q$ and $N<=8q$. Translate the grid of $q$ points per axis by $u in [0,1/q)^r$. Let $E$ be the null exceptional set restricted to $[0,1)^r$.

Choose $u$ so that every grid point is good and the bad parameters on *every* segment between two translated vertices have length zero. To justify this, a fixed vertex hits $E$ for a null set of shifts. For a fixed pair of unshifted vertices $v,w$, the map
$ (u,t) mapsto u+(1-t)v+t w, quad 0<=t<=1, $
is continuous. At fixed $t$ the shifts hitting $E$ form a null set by translation invariance. Apply Fubini to its Borel preimage and take the finite intersection of the full-measure conditions. All the segments lie in $[0,1)^r$. On any of them the composed scalar function of $t$ is Lipschitz. It sends null parameter sets to sets of outer length zero, as one sees by covering with intervals of arbitrarily small total length. The union $Z$ of all scalar values at exceptional points on these finitely many segments therefore has length zero. This argument needs no measurability assertion about a family of images indexed by varying paths.

Put $T=q^r$. At most $M$ grid vertices can have the same scalar value, as two different ones are more than $2 epsilon$ apart and cannot also have the same message. If $T<=4M$ we are done. Otherwise take the smallest sampled value $a$ whose weak lower set contains at least $T/2$ vertices. Its strict lower set has size at least $T/2-M>T/4$ and less than $T/2$. Choose a level $t$ strictly between the largest value below $a$ and $a$, avoiding $Z$. Let $S$ consist of the vertices below $t$. Then $abs(S)>=T/4$ and $abs(S^c)>=T/2$.

For each axis $i$, let $B_i$ consist of the vertices in $S$ whose grid line in direction $i$ also meets $S^c$. On each such line a segment joining the two sides has a point of level $t$ by continuity, and any such crossing is good since $t in.not Z$. Crossings on distinct parallel grid lines are more than $2 epsilon$ apart in a transverse coordinate. Consequently they need different tags. At most $M$ parallel lines can occur and $abs(B_i)<=M q$.

For each ordered pair $(v,w) in S times S^c$, replace successive coordinates of $v$ by those of $w$ in a fixed order. Just before the first exit, the mixed vertex lies in some $B_i$. At that step the mixed vertex together with the complementary mixture determines the original ordered pair, since the swap on a specified set of coordinates is an involution. Hence
$ T^2/8 <= abs(S) abs(S^c) <= sum_i abs(B_i) T <= r M q T. $
Together with the earlier case this gives $q^(r-1)<=8(r+1)M$. Multiplying by $8^(r-1)$ proves #seeq(29). #done

Projection gives the matching upper bound even without exceptions. Thus one scalar and two scalars differ at $delta=p=0$ for every $r>=2$. At $r=2$ the two outputs can simply transmit the identity. Moreover for $2<=k<r$ and $p=0$, any strictly positive noise has the lower bound of order $N^(r-k)$, while at zero noise one message suffices. This completes the proof of Theorem 1. #done


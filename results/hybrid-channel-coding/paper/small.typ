#import "style.typ": *

== A strict separation and a rounding jump <sec-small>

#title[Proposition][Two bins per axis]
#emph[For $r>=1$, $k=1$, $delta=p=0$ and $1/4<epsilon<1/2$,
$ M_all=M_pub=C_r. $
In dimension four the full-volume, worst-prior and general public minima are all *five*, while $C_4=6$. In dimension three the all-points answer *jumps* from three to four at $epsilon=1/4$. Four continues to be exact at this radius for every $0<=delta<=1/4$, and for every zero-risk criterion when $0<delta<=1/4$.
]

#lead[Strong tables]
Label each Boolean vertex by its weight. At level $d$, and in the gap immediately above it, list the vertices of weight $d$. For any straddling pair, the intersection of the supports has size at most $d$ and their union size at least $d$. Interpolate by a set of size $d$ to hit the rectangle. The preceding two results prove the all-points formula.

#lead[Weak tables in dimension four]
Use four successive tied groups. First take the words of weight at most one. Next take a single pair, then the five remaining pairs, then the words of weight at least three. In the first gap use the first group and in the last gap the last group. In the middle gap list the four singletons and the distinguished pair. This works even when the lower endpoint is the empty set, by choosing any singleton of the upper endpoint. This proves sufficiency with five tags.

For necessity, four tags allow at most four tied vertices. Stop just after the first group bringing the running count to at least six. There are now six to nine vertices on one side, with at least seven on the other. The gap table must meet every crossing edge at an endpoint. Removing its vertices leaves sets of sizes $s,t>=2$ with $s+t>=12$ and with at least two differences across the cut. Complement the second set and compress as in #link(<sec-harper>)[§7.9]. Both prefixes contain the first singleton. The other prefix cannot contain the pair of the second and third axes, which would agree with that singleton in only one bit. This pair is ninth, so $s,t<=8$. Both sizes must then be at least four. The third singleton rules out the first pair, in position six, so $s,t<=5$, a contradiction.

#lead[The three-cube at a quarter]
For a continuous scalar $f$ divide the vertices into the four lowest and four highest, assigning ties arbitrarily. Denote the fourth and fifth values by $a<=b$. Suppose every fiber can be covered by three closed boxes of radius $1/4$. For each $t in [a,b]$ round the three centers at $1/2$, obtaining a vertex cover $D$ of the crossing edges. If at least two vertices on each side survive, compress again. The first singleton in one compressed family excludes the second singleton in the other, so each has size at most two. This would leave at most four vertices, though at least five must survive.

Consequently $D$ consists of three distinct vertices, all on the same side. Let $x$ be that side's remaining vertex. All three of its neighbors must be on that side and hence in $D$. Follow the diagonal from $x$ to its antipode until the reading equals $t$. The box covering this point rounds to a neighbor $z$ of $x$. This same box must meet the fiber on an edge from $z$ to the opposite side, since no other box rounds to either endpoint. Along the edge one coordinate is fixed opposite to $x$ and another is fixed as in $x$. With box diameter $1/2$ the diagonal point must therefore be the midpoint. This forces $a=b=f(bold(1)/2)$. At this level tied vertices from *both* sides belong to $D$, which contradicts its location.

Thus a single fiber needs at least four boxes. Coordinate projection and two binary digits attain four, even at noise $1/4$. At positive noise use #seeq(31) for the full-volume lower bound. #done


#lead[At the same threshold with a null exception]
In dimension three and at $epsilon=1/4$, all three probability-one minima $M_vol,M_0,M_lot$ equal *three* at zero noise. For necessity, two tags in the weak test would give a cut of size three to five by stopping just after the count reaches three. Removing the cover leaves at least six vertices in total, at least one per side. Each survivor rules out its whole four-vertex star on the other side. Thus both sides would have size at least two, contradicting the compressed count above. This lower argument holds throughout $1/4<=epsilon<1/2$.

For sufficiency let $(x,y,z)$ be the input and $t$ a uniform seed on $[0,1]$. Form
$ a=min{1/2,max{z,min{y,1-x}}}, quad b=max{1/2,min{y,max{z,x}}}, $
$ w=(1-t)y+t z, quad h=max{a,min{b,w}}. $
The transmitted scalar $h$ is 1-Lipschitz and takes values in $[0,1]$. Index the eight closed half-cells by binary words in coordinate order. Each bit zero denotes $[0,1/2]$ and each bit one denotes $[1/2,1]$. Use the following three decoder tables, returning the named cell midpoint.
#align(center)[
  #table(
    columns: (auto, auto, auto, auto), align:center, inset:(x:15pt,y:3pt),
    table.header([Reading],[Tag 1],[Tag 2],[Tag 3]),
    [$h<1/2$], [000],[100],[110],
    [$h=1/2$], [001],[101],[010],
    [$h>1/2$], [011],[111],[110],
  )
]
Send the first tag of a listed cell containing the input, with a default if needed. If $h<1/2$, then $z<1/2$ and either $y<1/2$ or $x>1/2$. This gives the first row. If $h>1/2$, then $y>1/2$ and either $z>1/2$ or $x>1/2$, giving the last row.

If $h=1/2$ and $w<1/2$, then $a=1/2$. Either $z>=1/2$, forcing $y<1/2$, or $y>=1/2$ and $x<=1/2$, forcing $z<1/2$. In either case the middle row works. If $w>1/2$, use $b=1/2$. Either $y<=1/2$, forcing $z>1/2$, or $z<=1/2$ and $x<=1/2$, forcing $y>1/2$. If $w=1/2$ with $y=z$, the middle row covers the point. For $y!=z$, equality $w=1/2$ excludes at most one seed at this input. The rules are jointly Borel with a common decoder. This gives pointwise risk zero, hence for every prior a fixed seed of risk zero. Thus at this single radius any positive noise up through $1/4$ increases all three minima from three to four. #done


#lead[Why the preassigned tag matters]
In fact the jump at zero noise extends to *every* $1/4<epsilon<1/2$ and to all five criteria. Their minima are three at zero and four throughout $0<delta<=epsilon$. Here is the lower bound. Let $epsilon<1/2$ and $delta>0$. Suppose an all-points code has at most three tags. Keep the same low and high sets of four corners and the middle readings $a<=b$.

For each $t in [a,b]$ let $D(t)$ consist of the three rounded decoder centers at reading $t$. As above there must be exactly three distinct vertices, all on the same side of the cut. In particular $D(a)$ lies on the low side and $D(b)$ on the high side, by the corners realizing the endpoints. Suppose $D(t)$ is low. It consists of the neighbors of the remaining low vertex. Any one of these neighbors has two edges to distinct high vertices. Choose a point of signal exactly $t$ on each edge. At the clean reading both tags round to the common low endpoint. Distinctness of the three rounded centers forces the *same tag* at both points.

For $t<=u<=min(t+delta,b)$ that very tag must decode both points at $u$. Its center rounds to an endpoint on *each* edge. The two high endpoints differ, so $D(u)$ still meets the low side and hence lies entirely there. Finitely many such steps reach $b$, a contradiction. This proves $M>=4$ independently of the size of the positive noise. For full volume first reduce the radius to $delta/2$ by #seeq(31). Projecting onto one input coordinate and sending two bits achieves four when $1/4<=epsilon$ and $delta<=epsilon$. #done


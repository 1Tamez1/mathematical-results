#import "style.typ": *

== A scalar and the middle binomial coefficient <sec-harper>

#title[Proposition][A discrete fiber bound]
#emph[Let $r>=1$ and put $C_r=binom(r,floor(r/2))$. For every continuous $f:X_r->RR$ there is a fiber requiring at least $C_r$ closed boxes of maximum-norm diameter strictly less than one. In particular at $epsilon<1/2$ this lower bound holds for every all-points scalar code and at positive noise for every zero-risk scalar code under volume, by #seeq(31). At zero noise we have
$ M_all=C_r quad "if" quad r/(r+1)<=2 epsilon<1. $
For example, in dimension three the answer on $3/8<=epsilon<1/2$ is three, although the coordinate projection uses four messages.
]

#lead[Median cut]
Order the $2^r$ Boolean vertices by their scalar values. Choose a median $t$ so that at most half the values are strictly below it and at most half strictly above. Include each vertex itself among the cube edges as a degenerate edge. Each edge whose endpoint values straddle $t$, inclusively, meets the fiber. A box of diameter less than one meeting such an edge determines one of its endpoints. Indeed every coordinate fixed along the edge equals zero or one, and the box can meet at most one of the corresponding opposite faces. Give the box that bit whenever determined, using arbitrary defaults on other axes. For the boxes of radius $epsilon$ in the coding problem one can simply threshold their centers at $1/2$.

Let $D$ be the resulting vertices, at most one per box. They include every vertex at equality and meet every crossing edge. The vertices left on the two strict sides therefore form sets of size at most $2^(r-1)$ each, with any cross pair differing in at least two coordinates. We prove that their total size is at most $2^r-C_r$.

#lead[Compression]
Complement all bits of the second set, calling the resulting pair $A,B$. The condition becomes agreement in at least two bits for every $x in A,y in B$. Both sets may simultaneously be replaced by initial segments of the simplicial order, preserving their sizes and this condition. The order uses increasing Hamming weight, with a one preferred at the first differing position for equal weights. We give the argument in this form of Harper's vertex isoperimetric inequality. See L. H. Harper, #link("https://doi.org/10.1016/S0021-9800(66)80059-5")[_Optimal numberings and isoperimetric problems on graphs_, J. Combin. Theory 1 (1966), 385–393].

Induct on the dimension, starting at zero. Minimize the sum of ranks over both sets among admissible pairs of the given sizes. Split both sets at any common coordinate. Opposite sections still need two agreements, so by induction replace each opposite pair by initial segments. Equal-bit sections need one further agreement. For these the original sizes sum to at most the size of the smaller cube, since one section is disjoint from the bitwise complement of the other. The new sections satisfy this disjointness since complementation reverses the order. Reassembly preserves the condition. The order on each section is the original order in one less dimension, so any real change strictly decreases the rank sum. Thus all sections were initial.

Suppose $x$ is missing from $A$ and precedes $y in A$. They must differ everywhere, so $y=overline(x)$. Every vertex earlier than $y$ except $x$ belongs to $A$. We may replace $y$ by $x$. To see this, suppose some $z in B$ agrees with $x$ in at most one bit. Then $z$ is $y$ or differs from it at just one index $i$. We find a vertex of $A$ agreeing with $z$ in at most one bit, a contradiction.

If $z=y$, the dimension is at least two. Switch off a one of $x$ if available, or switch on a bit of the all-zero word. Either gives an earlier vertex than $y$. Otherwise $z$ differs from $y$ at $i$ and the dimension is at least three, since $y,z$ have two agreements. Flip $i$ in $x$. If the result is earlier than $y$, we are done. Otherwise this flip adds a one and the weights of $x,y$ differ by zero or one. Also switch off a one of $x$, which exists by the dimension bound. For equal weights, keep the first bit unchanged. It was one in $x$ and there were at least two ones. The resulting vertex precedes $y$ in either case. This proves admissibility of the replacement and contradicts minimality. Interchange the families to finish the compression proof.

#lead[Counting the middle]
For $r=2d+1$ both prefixes lie in the lower half, of weights at most $d$. For every word of weight $d$ mark one of its $d+1$ zeros and flip all *other* bits. This is an involution of marked words on the same level. Each pair agrees in just one coordinate. It follows that the two sets together occupy at most $C_r$ places on this level, out of $2 C_r$ counted with multiplicity. For $r=2d+2$, the lower half consists exactly of words with at most $d$ ones after deleting the first bit. Apply the odd count to both opposite pairs of sections. The two deficits sum to $2 binom(2d+1,d)=C_r$.

#lead[The arithmetic mean suffices]
Write $a=2 epsilon$ and $s=sum_i x_i$. Send $s/r$. From this reading the receiver knows $j=min(r,floor(s/a))$. Include in a set $J$ every index with $x_i>a$ and allow only indices with $x_i>=1-a$. At most $j$ are required. If only $m<j$ were allowed, then $s<m+(r-m)(1-a)<=a(m+1)<=a j<=s$, a contradiction. Choose the first possible $J$ of size $j$ and send its index among sets of this size. The same $C_r$ tags work at all sizes. Reconstruct as $1-epsilon$ on $J$, $epsilon$ elsewhere. Every choice uses finite comparisons or a floor, so the rules are Borel. This proves the claimed equality, including its lower endpoint. #done

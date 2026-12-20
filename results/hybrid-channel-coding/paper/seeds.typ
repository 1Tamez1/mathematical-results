#import "style.typ": *

== When the seed law is prescribed <sec-seed>

One can also ask how many messages are needed with a given distribution of the seed. This yields a sharper version of the distinction between finite and diffuse randomness. Write $M(rho)$ for the least size with the prescribed law $rho$ in #seeq(38), keeping the joint Borel requirement. We continue to use a standard Borel seed space. In this subsection $0<=p<1$ is allowed.

#title[Proposition][Prescribed randomness]
#emph[Suppose $k>=1$ and some finite set of seeds has mass strictly greater than $p$. Let $c$ be the least cardinality of such a set. At zero noise,
$ M(rho) asym N^(max{0,r-c k}). $
Only $r,k$ enter the comparison constants. This applies to every countably supported law. With $P>=1$ equiprobable values it gives $c=floor(p P)+1$.
]

#lead[Lower bound] Let $T$ be a witnessing set of $c$ seeds. Their signals form a single continuous map to $X_(c k)$. At every point at least one of these seeds is good. On a given joint fiber the $c M$ possible decoded values at the clean readings therefore cover the fiber to error $epsilon$. No measurable choice of the successful seed is required. The single-fiber estimate of #see(7) gives $N^(r-c k) less c M$ if $c k<r$. In this case $c<=r$, and the constants in that estimate have only finitely many possible dimensions. Otherwise use $M>=1$. Write $C_r>=1$ for a common lower-bound factor so that $N^(max{0,r-c k})<=C_r M$. This proof works at every noise radius.

#lead[Upper bound for a finite list] Put $b=c-1$. We first give a family of any requested length $P>=1$ in which each input loses at most $b$ members. For $r>=1$ let
$ d=min{r,(b+1)k}-1, quad m=r-d-1, quad n=ceil(N), quad H=(n+1)^d. $
Regard the input as $(x,u,v) in X_d times [0,1] times X_m$. Digitally encode $v$ by the $q^m$-label cover of #see(2), where $q=ceil(1/(2 epsilon))<=N$. A further digital field will select one of $k$ columns. In particular $M<=k N^m$.

Assign to the $P k$ seed–column pairs the distinct shifts $a=i/(2 P k)$ for $0<=i<P k$. In the column with shift $a$, form the label $z=floor(n x+a)$ coordinatewise, taking values in $lr({0,dots,n})^d$. Number the labels by a bijection $e$ with $lr({0,dots,H-1})$. For $d>=1$ put
$ h=min_(1<=i<=d) dist(n x_i+a,ZZ)/n, quad
  w=1/(8 P k n), quad s=w/(2 H), quad
  f_(a)(x,u,v)=min{h,s(2e(z)+u)}. $
This scalar is in $[0,1]$. Within a label both entries of the minimum are 1-Lipschitz. Across labels both heights are bounded by the distance between the inputs. The vector of the $k$ columns for the seed is therefore 1-Lipschitz. It is fixed before the choice of column to announce.

Use the first column with $h>=w$ and declare the seed bad only if all its columns have $h<w$. Each axis can be involved in at most one such strict inequality among *all* pairs, since the shifts are separated modulo one by at least $1/(2 P k)$. Thus each point loses at most $floor(d/k)<=b$ seeds. The chosen column transmits $s(2e(z)+u)$ exactly before noise. For a received value $y$ with noise at most $s epsilon/4$, decode by
$ E=floor((y/s+1/2)/2), quad hat(u)=y/s-2E. $
Then $E=e(z)$ and $abs(hat(u)-u)<=epsilon/4$. The shifted lower corners recover $x$ to $1/n$, with clipping as needed. All selections are Borel and default values suffice off their ranges. For $d=0$ simply transmit $u$ and the digital label of $v$. For $r=0$ use one symbol. For $r>=1$ with equiprobable seeds this argument even works throughout
$ 0<=delta<=epsilon/(64 P k n (n+1)^d). $
This is a sufficient interval. No optimality of the right endpoint is asserted.

#lead[Unequal weights] We reduce a prescribed law to a finite partition for which the union of any $b$ cells has mass at most $p$. All $c$ points in $T$ are atoms by minimality. Let $a_0>0$ be their smallest mass. Choose a compatible Polish topology. There is a countable cover by Borel sets each of which is a singleton or has mass at most $a_0$. Use the countably many positive singletons and all basic open sets of mass below $a_0$ in a countable basis. Every zero-mass singleton has such a neighborhood by outer regularity. Retain a finite subfamily with uncovered mass at most $a_0$, take first-membership cells and add the remainder. Given any collection of at most $b$ cells, keep their large singletons and replace each small cell by a distinct unused point of $T$. There are enough such points, and the total mass can only increase. By minimality of $c$ the new mass is at most $p$. Assign one of the preceding codes to each cell. The finite Borel assignment gives jointly Borel rules. This finishes the proof. In the discrete case a finite set of mass greater than $p$ exists by continuity from below. #done

#lead[Minimum seed support] Fix an integer $m>=0$ and $A>=k>=1$. Suppose $N>C_r A$. At zero noise with $0<p<1$ the minimum number of seed values needed to achieve $M<=A N^m$, allowing unequal weights, is exactly
$ max{1,ceil(B/p)}, quad B=floor(max{0,r-m-1}/k). $
Indeed $max{0,r-c k}<=m$ is equivalent to $B<=c-1$. The upper construction then fits the budget. A larger integer exponent is impossible by the choice of $N$. Thus every set of at most $B$ seeds must have mass at most $p$. For a seed with $P$ values we must have $B<P$. Summing the masses of the $P$ cyclic windows of $B$ consecutive values counts each mass $B$ times, so $B<=p P$. Uniform weights suffice, with the finite-list construction using $b=B$. The lower bound on $P$ persists at positive noise.

#lead[Blocked channel] For $k=0$ or $delta>=1/2$ and a prescribed uniform seed with $P$ values, put $b=floor(p P)$ and $Q=q^r$. The exact answer is $ceil((1-b/P)Q)$. The integer failure count makes the effective probability $b/P$, so #see(2) gives the lower bound. For the upper bound write the $Q$ bin numbers cyclically in a list of $P M$ places and assign successive blocks of $M$ places to the seeds. No block repeats a value since $M<=Q$. Each bin occurs in at least $P-b$ distinct blocks by $P M>=(P-b)Q$. Encode its position in the block. The Borel bin choice is made before this cyclic test.

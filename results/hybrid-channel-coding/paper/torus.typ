#import "style.typ": *

== Expansion with a single message <sec-turn>

#title[Refinement][The noise scale at which all digital fields can be removed]
#emph[Suppose $1<=r<k$ and put $T=min{L epsilon,epsilon^(r/k)}$, $D=16(r+1)8^(k-1)$. If $D delta<=T$, one symbol suffices everywhere. Conversely, if one symbol suffices even for normalized volume with $p<=1/2$, then
$ delta<=min{4L epsilon, 2 epsilon^(r/k)}. $
Thus the one-symbol threshold is of order $T$ for every criterion in Theorem 1. This sharpens the assertion that the number of messages stays bounded.
]

#lead[Volume]
For any $M$ and $delta>0$ the good mass under normalized volume is at most
$ M(2 epsilon)^r min lr({ceil(1/(2 delta))^k,ceil(L/(2 delta))^r}). $
Indeed, cover either the output cube at radius $delta$ or the input cube at radius $delta/L$, using equal subintervals on each axis. In the latter case use the signal at each center as the reading. In either case every good point must be within $epsilon$ of one of the outputs of the decoder on these readings. Sum the volumes of the resulting boxes. Since $ceil(1/(2x))<=1/x$ for $0<x<=1$, at $M=1$ we get $delta^k<=2(2 epsilon)^r$ and $(delta/L)^r<=2(2 epsilon)^r$. Now $r+1<=k$ gives the asserted bounds. They are immediate for $delta=0$.

#lead[An angle and an interval]
We want to distinguish the two branches of each triangular wave internally. Put $c(t)=w(t)-1/4$ and $P(t)=(c(t),c(t+1/4))$. With $t$ taken modulo one, $P$ runs along the four edges of the diamond $abs(x)+abs(y)=1/4$ at unit speed in the maximum norm, starting at $(-1/4,0)$ and going up. Each component is 1-Lipschitz. If $norm(P(t)-P(t'))_infinity<=d$, then $t-t'$ is within $2d$ of an integer. On one edge use a single coordinate. On neighboring edges the path through the common endpoint has length at most $2d$, since both distances to that endpoint are bounded by the gap along one axis. On opposite edges the distance is at least $1/4$ by projecting onto a diagonal, and circular distance is at most $1/2$.

For $0<=z<=1$, form the pair
$ R(t,z)=(1/2,1/2)+(1+z)P(t). $
It belongs to the unit square. Each coordinate changes by at most $2 abs(Delta t)+abs(Delta z)/4$. Conversely, if two pairs differ by at most $d$ in maximum norm, the centered $ell_1$ norms differ by at most $2d$. Those norms equal $(1+z)/4$, so $abs(Delta z)<=8d$. Subtract the effect of this change in radius to get $norm(P(t)-P(t'))_infinity<=3d$, hence circular distance at most $6d$.

Start with $k-1$ angles and one number in $[0,1]$. Apply $R$ to the first angle and that number, retain the first output and carry the second as the new radius. Continue in order, finally writing the last radius as the last output. If all initial changes are at most $d$, all output changes are at most $3d$, since $2d+3d/4<=3d$. In reverse, perturbing the resulting vector by at most $d$ between two encoded values changes each angle modulo integers and the starting radius by at most $8^(k-1)d$.

#include "spiral.typ"

#lead[Integer choices]
Write $h=k-r>=1$. When $delta<=epsilon$ take the padded identity. Otherwise put
$ A=8^(k-1)delta, quad n=ceil(4 A/epsilon), quad b=n+1, quad Q=floor(2/(D delta)). $
Then $epsilon<A$, $n epsilon<=5A$, $3(r+1)n<=L$, $b epsilon<=6A<=D delta$ and $D delta<=1$. We have $Q>=1/(D delta)$ and $4(r+1)A Q<=1/2$. Most importantly,
$ b^r <= (D delta/epsilon)^r <= (D delta)^(-h) <= Q^h, $
where the middle inequality is exactly $(D delta)^k<=epsilon^r$.

Use the phases above with $u_i=n x_i$ and base $b$, taking the *last* mixed phase as the initial radius. It belongs to $[0,1]$, because $sum_(i=0)^(r-1) n b^i=b^r-1<Q^h$. All phases have speed at most $(r+1)n$. The iterated pair therefore gives one legal bounded signal of speed at most $L$.

#lead[Decoding through a wrap]
Give every point the same tag. For two inputs consistent with one integer reading, #seeq(6) and the inverse bound show that every phase difference is within $alpha=4A$ of some integer. Take signed integers $d_i$ with $abs(u_i-u'_i-d_i)<=alpha$. We have $alpha<1$ and $abs(u_i-u'_i)<=n$, hence $abs(d_i)<=n$. For each $q=Q^j$ with $1<=j<=h$, linearity and the coefficient bound give
$ dist(m_(q)(d),ZZ) <= (r+1)alpha. $
Since $b^i/q$ and $c_(q i)$ differ by an integer, $Delta=sum_i b^i d_i$ satisfies #seeq(27) with $4 delta$ replaced by $alpha$. Induction still works, by $Q(r+1)alpha<1$. Both the positive parts and the negative parts of the $d_i$ are legal base-$b$ digits, so their two radix values are in $[0,Q^h)$ and coincide modulo $Q^h$. They agree, forcing every $d_i=0$. Thus $abs(x_i-x'_i)<=alpha/n<=epsilon$. Return any fixed consistent representative for each nonempty entry of the countable table, and zero otherwise. The decoder is Borel. This proves the assertion, including the closed noise boundary and both equalities in $D delta<=T$. #done


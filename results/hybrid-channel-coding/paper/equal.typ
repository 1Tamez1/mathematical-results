#import "style.typ": *

== When the number of inputs and outputs agrees <sec-equal>

#title[One symbol][A closed speed constraint and a strict packing constraint]
#emph[Let $r=k>=1$ and $0<epsilon<1/2$. Write $a=2 epsilon$, $b=2 delta$, $q=ceil(1/a)$ and $n=q-1$. One message works everywhere if and only if
$ n b<1, quad q b <= 1+L(q a-1). $
The same criterion holds at zero risk for normalized volume, the worst prior, finite public randomness and unrestricted public randomness. For $epsilon>=1/2$ one symbol always suffices.
]

#lead[Separated inputs]
For arbitrary dimensions and $delta>0$ the elementary counting bound has the sharper version
$ (1-p)q^r <= M_p ceil(1/b)^k. $
Indeed use the separated $q^r$ inputs of #see(2) and partition the output cube into $ceil(1/b)^k$ boxes of side at most $b$. Each box has a common admissible reading and therefore needs distinct labels on its good sites. At full volume with zero risk, take arbitrarily small perturbations of those inputs to good points. The strict input separation is preserved. Thus if $k=r>=1$ and $M=1$, then $q<=ceil(1/b)$, equivalently $n b<1$. This last inequality also holds when $b=0$.

#lead[The next grid]
Take integers $j,m>=1$ with $m^k<(j+1)^r$ and $1/j<=a<1$. For a single message a necessary condition is
$ b <= 1/m+L(a-1/j). $
Indeed first require all points good. Some pair on the grid $lr({0,1/j,dots,1})^r$ lands in one of $m^k$ boxes of side $1/m$. Along a suitable axis the two inputs are at least $1/j$ apart. Fix $a<T<=1$ and push them apart on this axis to separation at least $T$, using total displacement at most $T-1/j$. This is possible even at the boundary, by assigning any unused displacement at one end to the other. The new signal gap is at most $1/m+L(T-1/j)$ and must be strictly larger than $b$, since otherwise a midpoint reading is common to the two inputs. Send $T$ down to $a$. For full volume at positive noise, use #seeq(31) and take the smaller radii up to $delta$. For zero noise the inequality holds directly. With $k=r$ take $j=m=q$ to obtain the second necessary condition.

#lead[Two slopes]
The identity works for $b<=a$. Otherwise put $t=1-n a$. Since $b>a$, the speed condition implies $q a>1$, so $0<t<a$. Take a continuous increasing piecewise linear function $phi$ starting from zero. On each period of length $a$ give it the slopes
$ s=(1-n b)/t quad "over the first " t, quad v=(q b-1)/(q a-1) quad "over the rest". $
Here $0<s<1<v<=L$. A period contributes $s t+v(a-t)=b$. There are $n$ full periods and one last slow segment of length $t$, hence $phi(1)=n b+s t=1$. The periodicity of the slopes gives $phi(x+a)=phi(x)+b$ whenever both arguments are in the interval. Equivalently, on $[0,1]$ one may use the finite formula
$ phi(x)=v x-(v-s)sum_(j=0)^n max{0,min{t,x-j a}}. $
The ramps increase on disjoint intervals, so their sum has increments between zero and the input increments. The displayed speed claims and strict increase follow also at all corners.

Send $phi$ in each coordinate. Given a real reading $y$, put $z=y-delta$ and let $w$ be the supremum of zero and all $u in [0,1]$ with $phi(u)<=z$. This is a monotone, hence Borel, function of $y$. Return $w+epsilon$, clipping if necessary. At a true input $x$ we have $z<=phi(x)<=z+b$. Strict increase gives $w<=x$. If $x>=a$, then $phi(x-a)<=z$, and otherwise $x-a<=0$. Thus $x-a<=w<=x$ and the rule is correct at the closed tolerance. This proves sufficiency. Public randomness at zero risk is bounded below by the full-volume criterion as shown in #see(9). #done

For instance at $L=3/2$, $epsilon=3/10$, the last feasible noise is $13/40$ and it is feasible at equality. At $L=3$, $epsilon=1/5$, the feasible interval is $[0,1/4)$, open at the packing boundary.


#import "style.typ": *

== Exactly attaining the packing bound <sec-saturation>

#title[Theorem][When the projection budget suffices]
#emph[Let $1<=k<=r$, $0<epsilon<1/2$, $delta>=0$, $p=0$. Keep $a=2 epsilon$, $b=2 delta$ and $q=ceil(1/a)$. The budget $q^(r-k)$ works under any of the five criteria if and only if
$ (q-1)b<1, quad q b <= 1+L(q a-1). $
If $q b>=1$, the budget is a lower bound, so these conditions characterize equality. The same holds for all $b>0$ if $r=k+1$. In particular the sensitivity bound for one message in #link(<sec-equal>)[§7.8] does not weaken upon adding extra inputs with their full digital budgets.
]

#lead[Proof]
Use the wire from #link(<sec-equal>)[§7.8] on the first $k$ axes, and send the remaining $r-k$ midpoint indices separately. This proves sufficiency everywhere. For necessity $q b<=1$ is automatic, since $q a>=1$ and $q>=2$. Otherwise put $m=ceil(1/b)$. With $M<=q^(r-k)$, the separated count for full volume gives $q^r<=M m^k$, forcing $m>=q$. Thus $(q-1)b<1$, and $q b>1$ forces $m=q$. All inequalities in the count are equalities. This argument also yields the claimed lower bound at $q b>=1$. In codimension one use #link(<sec-cross>)[§7.6] and #seeq(31).

#lead[What equality in the count implies]
We prove the stronger assertion that, for $k>=1$, $m>=2$ and $q^r=M m^k$, any full-volume code with no allowed exceptional mass must satisfy
$ m b <= 1+L(q a-1). $
The input and output bin counts may differ. The case $m b=1$ is immediate. Otherwise work first with an all-points code. On each output axis take the $m-1$ closed intervals $[j b,(j+1)b]$ for $0<=j<=m-2$ and the final interval $[1-b,1]$. They cover the axis and the last two overlap on $[1-b,(m-1)b]$.

Take any $q^r$ inputs separated pairwise by more than $a$. Assign each input its tag and a product box containing its signal. Any such assignment is injective, by the common reading at the box center, and hence bijective. No signal may lie in two boxes, since reassigning just that input would destroy injectivity. Thus on a chosen output axis the overlap interval is forbidden at all these sites. Both sides are occupied, by surjectivity. Along a segment between sites on opposite sides, continuity therefore gives an input $x$ whose signal coordinate is the midpoint of the forbidden interval.

Choose $h>a$ with $(q-1)h<=1$. Every input is within $(q h-1)/2$ of some point of some separated grid of side $q$ and spacing $h$. Indeed on each axis the possible site positions fill the intervals
$ [j h,j h+1-(q-1)h], quad 0<=j<=q-1. $
The internal gaps have length $q h-1$, and the offsets are independent across axes. Apply this to $x$. The closest grid point must move the output by strictly more than $(m b-1)/2$, hence $m b-1<L(q h-1)$. Send $h$ down to $a$.

For full volume at positive noise first decrease $b$ slightly while keeping $m$ fixed, then use #seeq(31). Passing back to $b$ gives the non-strict sensitivity constraint as stated. #done

In particular, take $r=3$, $k=1$, $1/4<=epsilon<1/2$, $delta>0$. By #link(<sec-small>)[§7.11] four is always a lower bound. Now all five zero-risk sizes are four if and only if
$ delta < 1/2, quad 4 delta <= 1+L(4 epsilon-1). $
If either condition fails, even full volume requires at least five messages.


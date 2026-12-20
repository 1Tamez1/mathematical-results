#import "style.typ": *
= Folding into extra coordinates <sec-expansion>

Let $k=r+h$ with $r>=1$ and $h>=0$. The lower bound #seeq(5) holds for all $p<=1/2$. We give a matching all-points code. At $delta=0$ the padded identity suffices. For $c delta>=1$, $c=16(r+1)$, just send all $r$ bins. This costs at most $(3N)^r<=3^r c^(r+h) N^r delta^(r+h)$. Hence assume $0<c delta<=1$.

== A bounded map and the period indices

Use the parameters
#eq(26,[$ Q=floor(2/(c delta)), quad lambda=min lr({L/(r+1), (Q^h)^(1/r)/2}), quad b=floor(lambda)+1. $])
They satisfy
$ Q>=1/(c delta), quad 4(r+1) delta Q<=1/2, quad
    (r+1)lambda<=L, quad b^r<=Q^h. $
The first bound uses $floor(t)>=t/2$ for $t>=2$. For the last, $b=1$ when $lambda<1$, and otherwise $b<=2lambda$. This handles small amplification without requiring a positive lower bound on $lambda$ independent of $r$.

For $u_i=lambda x_i$, write $d_i=floor(u_i)$ and $v_i=u_i-d_i$. The period digits $d_i$ are in $lr({0,dots,b-1})$. For an integer $q>=1$ put
$ c_(q i)=(b^i mod q)/q, quad m_(q)(u)=sum_(i=0)^(r-1) c_(q i) u_i, quad
  Z(u)=sum_(i=0)^(r-1) b^i d_i. $
Use the $r$ phases $u_i$ and the $h$ phases $m_(Q^j)(u)$, $1<=j<=h$. Each output is the wave $w(t)=dist(t,ZZ)=min{v,1-v}$ at its phase, where $v=t-floor(t)$. The wave is 1-Lipschitz and takes values in $[0,1/2]$. Since $0<=c_(q i)<1$, every phase has Lipschitz constant at most $(r+1)lambda$. This is one map into the required output cube.

Send one bit for each phase, specifying $v<=1/2$ or $v>1/2$. Also send each original bin $floor(a x_i)$, $a=ceil(N)$, modulo $D=floor(4a delta/lambda)+2$. These fields are Borel. Use the countable table from #see(2).

== Successive divisibility

For two consistent inputs with the same table index, #seeq(6) and equality of bits give differences of fractional parts of *all* corresponding phases less than $4 delta$ in absolute value. This follows by inverting the same affine branch of the wave, including the convention at half-periods.

For every $q=Q^j$, division of $b^i$ by $q$ yields the exact identity
$ Z(u)/q = sum_i floor(b^i/q) d_i + floor(m_(q)(u))
     + lr((m_(q)(u)-floor(m_(q)(u)))) - m_(q)(v). $
For two inputs the final two terms, taken together, change by at most $4(r+1)delta$. Consequently for the integer $Delta=Z(u)-Z(u')$ there is an integer $z_j$ with
#eq(27,[$ abs(Delta-Q^j z_j) <= Q^j 4(r+1)delta < Q^(j-1), quad 1<=j<=h. $])
Induct on $j$, starting from $Q^0 divides Delta$. If $Q^(j-1) divides Delta$, the left side in #seeq(27) is the absolute value of a multiple of $Q^(j-1)$ and is strictly smaller than that number. Thus $Q^j divides Delta$. But $0<=Z(u),Z(u')<b^r<=Q^h$. Hence $Delta=0$. The base-$b$ expansions agree, also when $b=1$ since all digits are then zero.

It follows that $abs(x_i-x'_i)<4 delta/lambda$ for every coordinate. The difference of original bins is strictly less than $4a delta/lambda+1<=D$. Equal residues therefore imply equal original bins. The chosen representative is within $epsilon$, for every permitted perturbation.

The alphabet size satisfies
$ 2^(r+h) D^r <= 2^(r+h) 10^r max{1,(N delta/lambda)^r}. $
If $lambda=L/(r+1)$ the last power is $(r+1)^r (N delta/L)^r$. Otherwise it is $2^r (N delta)^r/Q^h<=2^r c^h N^r delta^(r+h)$. Both estimates are bounded by a fixed dimensional multiple of #seeq(2). The bound is valid also when the two choices of $lambda$ agree. This proves the claimed all-points upper bound, and therefore the same worst-prior bound for every $p$, in all dimensions $k>=r$. #done


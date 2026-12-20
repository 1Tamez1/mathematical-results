#import "style.typ": *

== A direct decoder for the folded channel <sec-lift>

We can also implement the order-optimal bound of §§6.1–6.2 in exact arithmetic. This version retains the branch bits. For $r>=1$ and $delta>0$ put
$ Q=max{1,floor(2/(c delta))}, quad
  H=min lr({z in ZZ_(>=1): z^r>=Q^h}), quad
  lambda=min{L/(r+1),H/4}. $
As before $c=16(r+1)$ and $b=floor(lambda)+1$. If $H=1$, then $b=1$. If $H>=2$, then $H/4<H-1$, giving $b^r< Q^h$ by minimality. Always $1<=c delta Q$ since $2/(c delta)<Q+1<=2Q$. When $Q>1$ we also have $4(r+1)delta Q<=1/2$. This gives the same range and speed guarantees as #seeq(26), with a factor $4^r$ in place of $2^r$ in the volume part of the price estimate since $Q^h<=(4lambda)^r$ on the second branch. No threshold on $delta$ is needed for this design.

#lead[One new digit per extra phase]
Use the signals and tags of §6.1. From each reading $y$ take $delta floor(y/delta)$ or its reflection about $1/2$, as indicated by the branch bit. This estimates the fractional part of the phase to error strictly below $2 delta$. Denote the first $r$ estimates by $hat(v)$ and the extra ones by $w_j$. For $1<=j<=h$ write $q=Q^j$ and
$ g_j=w_j-m_(q)(hat(v)), quad e_j=mathname("frac")(m_(q)(u))-m_(q)(v). $
Thus $Z=Q^(j)(B_j+e_j)$ for some integer $B_j$. If $Q>1$, then $Q abs(g_j-e_j)<=2 Q(r+1)delta<1/2$.

Start with $z_0=0$ and use signed integer updates
$ z_j=z_(j-1)+Q^(j-1) floor(Q g_j-z_(j-1)/Q^(j-1)+1/2). $
Inductively $Z-z_(j-1)=Q^(j-1)t$ for an integer $t$. Replacing $g_j$ by $e_j$ inside the rounding operation gives exactly $t-Q B_j$ before adding the half. The strict error margin therefore gives that integer and $Z-z_j=Q^j B_j$. At the end take the least nonnegative residue of $z_h$ modulo $Q^h$. This recovers $Z$ since $0<=Z<b^r<=Q^h$. For $Q=1$ the residue and $Z$ are both zero irrespective of the updates.

#lead[The final bins]
Read the periods $d_i$ as base-$b$ digits, taking all digits zero for $b=1$. The upper estimates $x_i^+=(d_i+hat(v)_i+2 delta)/lambda$ satisfy $x_i<=x_i^+<x_i+4 delta/lambda$. Thus $floor(a x_i^+)$ exceeds the true bin by less than $D=floor(4a delta/lambda)+2$. Subtract back to the transmitted residue as in §5.7. This rule uses only the tag and signed integer readings. All floors, branch tests, sums and updates commute with the inclusion of the rationals into the reals. The inverse works for every point even at equality in the noise bound. #done


#import "style.typ": *

#let cardop=math.op("card")
== A finite test using only integer variables <sec-integer>

The test in #seeq(39) quantifies over real signals and Borel rules. We give an exact finite formulation. It also works for an arbitrary grid resolution $q>=1$ and at zero noise. Denote the $s=q^r$ sites by $x_i=i/q$, $i in lr({0,dots,q-1})^r$.

#lead[Eliminating the decoder] Choose $s$ signal vectors $y_i in X_k$, tags $a_i in [M]$ and a set $E$ of at most $p s$ deleted sites. The conditions on these data are
$ norm(y_i-y_j)_infinity<=L norm(x_i-x_j)_infinity quad "for all" i,j, $
$ i,j in.not E, quad a_i=a_j, quad norm(y_i-y_j)_infinity<=2 delta
   quad ==> quad norm(x_i-x_j)_infinity<=2 epsilon. $
These conditions characterize feasibility exactly. Necessity follows by taking the common reading $(y_i+y_j)/2$, also when the two noise balls just touch. For sufficiency, extend the signal coordinatewise by the maximum of the cones $y_(i,h)-L norm(x-x_i)_infinity$ and zero. By the first condition this is a single admissible map agreeing at every site, even the deleted ones. Extend the tag arbitrarily by a Borel rule. For a received tag and reading, keep every retained site with that tag whose noise ball contains the reading. The candidates are at pairwise distance at most $2 epsilon$. The largest lower endpoint in each coordinate of their reconstruction boxes is therefore below or equal to every corresponding upper endpoint. Return that vector, clipped to the cube, with a default on empty lists. This is Borel by the finitely many membership patterns of closed balls.

#lead[Eliminating the real variables] Write $L=l/Q$, $epsilon=e/Q$, $delta=d/Q$, $p=b/Q$ with nonnegative integer numerators and positive integer $Q$. Put $D=Q q$. The signal entries may all be taken in $lr({0,dots,s D})/(s D)$. To prove it, fix one output axis and write $D y_(i,h)=u_i+v_i$, where $u_i$ is integral and $0<=v_i<1$. Set
$ c_i=cardop lr({j:v_j<v_i}), quad F_(i,h)=s u_i+c_i. $
Then $0<=c_i<s$, with $c_i=0$ at $y_(i,h)=1$. The order of the fractional parts is preserved exactly, including equality. Indeed a smaller part belongs to the strict lower set of the larger one. For each nonnegative integer $m$ this gives
$ D y_(i,h)<=D y_(j,h)+m quad <==> quad F_(i,h)<=F_(j,h)+s m. $
Compare the integer parts $u_i,u_j+m$ first and use the fractional ranks only on a tie. Apply this simultaneously on every axis. The speed and noise comparisons involve integer thresholds $l norm(i-j)_infinity$ and $2d q$ after multiplying by $D$. Thus, besides $Q abs(E)<=b s$, the entire test consists of
$ norm(F_i-F_j)_infinity<=s l norm(i-j)_infinity quad "for all" i,j, $
$ i,j in.not E, quad a_i=a_j, quad norm(F_i-F_j)_infinity<=2s d q
   quad ==> quad Q norm(i-j)_infinity<=2e q. $
Conversely any such integer matrix gives the signal $F/(s D)$. This proves exact equivalence without shrinking the closed noise ball.

There are only finitely many matrices, tags and deletion sets, and $M=s$ always works. For positive noise at the admissible parameters, compute $t=ceil((2k+1)Q/d)$ and $q=1+max{floor(Q/e),floor(l t/Q)}$. The first passing $M$ is exactly $M_(cal(G))$ by #seeq(4), so #seeq(39) certifies a dimension-only approximation to $M_p$. The search is executable with natural numbers. The search space can already be large for very small grids.

#import "style.typ": *

== A bounded alphabet can require one bit <sec-single>

The floor at one in #seeq(3) is a statement about *order*. To see what a digital tag can still accomplish, take three inputs, two outputs, $L=1$ and
$ epsilon=x^(-2), quad delta=x^(-9), quad p=x^(-8). $
Then $N=x^2$, $A_2=1/x$ and $N^3 delta^2=x^(-12)$. Both terms tend to zero. Yet for all sufficiently large $x$ the least alphabet is *exactly two*, for the worst prior, for normalized volume, and for either public criterion of #see(9). We prove the lower and upper statements separately.

#lead[Short paths in the plane]
Consider three left endpoints $a_i$, three right endpoints $b_j$ and nine sampled paths $P_(i j)$ in the plane, joining all pairs. Indices run from zero to two. Consecutive samples of any path are at maximum distance at most $delta$. Some sample of $P_(i j)$ is within $2 delta$ of one on $P_(k l)$ with $i!=k$ and $j!=l$.

Here is a finite parity proof. Work over $F2$ and let $X(a,b)$ be the indicator that $a$ precedes $b$ in lexicographic order, comparing the first coordinate first. For $Y(a,b)$ compare the second coordinate first. Reversing any distinct pair adds one. For a step $a b$ set
$ H_(a b)(c)=(X(a,c)+X(b,c))Y(a,c), $
and sum these functions along each path to get $H_P$. Suppose all samples on paths with disjoint endpoints are farther apart than $2 delta$. For any two such paths $P,Q$ from $a$ to $b$ and $c$ to $d$, respectively, we have
$ H_(P)(c)+H_(P)(d)+H_(Q)(a)+H_(Q)(b) + X(a,c)+X(a,d)+X(b,c)+X(b,d)=0. $
In fact, first take a single step from each. In at least one coordinate the two initial values differ by more than $2 delta$, so all four cross comparisons in that coordinate are the same. If this coordinate is the first, the four ray terms and the final sum vanish. If it is the second, the first two ray terms together are the common $Y$ times the sum of the four $X$ terms. The next two are the same sum times $1+Y$, proving cancellation. The identity composes in either path, since the terms at an internal vertex occur twice. This argument allows arbitrary ties within either path.

For each row put $T_i=sum_(j!=l) H_(P_(i j))(b_l)$. Fix $i!=k$ and sum the path identity for $P_(i j),P_(k l)$ over the six ordered pairs $j!=l$. Each ray evaluation at a left endpoint occurs twice. All cross comparisons involving a left endpoint occur an even number of times. The remaining comparisons $X(b_j,b_l)$ sum to three, because the right endpoints are distinct by the separation assumption. We get $T_i+T_k=1$ for every pair of rows, impossible for three bits. This proves the assertion.

#lead[Realization inside the cube]
Suppose $r>=3$, $k=2$, $0<epsilon<=1/12$, $delta>0$. Put $a=3 epsilon$, $n=ceil(6 L epsilon/delta)$. In the first three coordinates join
$ (i a,0,0) -> (i a,j a,0) -> (i a,j a,a) -> (0,j a,a) $
by straight segments, leaving later coordinates zero. Subdivide each segment into $n$ equal steps, including constant steps. Points on different rows and different columns are at least $a$ apart. Before both vertical segments end, use the first coordinate. After both start, use the second. In the remaining case use the third. The signal moves by at most $2 a L/n<=delta$ per step. The planar result and a common midpoint reading therefore rule out a single tag good at every sampled point, since $a>2 epsilon$.

Under the uniform law on this list with repetitions, at least one of $9(3n+1)$ samples fails. For normalized cube volume, translate the list by a common vector in $[0,1/2)^r$. It remains in the cube. For each translation a sample lies in the Borel exceptional set. For one sample the translations causing this have volume at most $p$, so
$ 2^(-r) <= 9(3n+1)p, quad "and for the worst prior" quad 1<=9(3n+1)p. $
At $delta<=L epsilon$, $9(3n+1)delta<=198 L epsilon$. For the claimed example at $x>1584$, already the volume inequality fails. No seed selection can defeat this bound, by #see(9).

#lead[Sending only the surviving subset]
Return to $r=k+m$, $1<=j<=k$, $p,delta>0$ and the notation of #see(5). Let $s>=1$ and suppose we have a rule assigning a tag to each erased subset of $[k]$ such that two sets of size below $j$ assigned the same tag leave at least $s$ channels in common. There are two useful choices.

- With $s=k-j+1$, announce any fixed choice of $s$ survivors, for instance the first such subset in a fixed order. This takes $binom(k,s)$ tags. Use an arbitrary default on failures.
- With $2(j-1)+s<=k$, use a single constant tag. Even if the two erased sets are disjoint they remove at most $2(j-1)$ channels.

In both cases no other digital information is needed if, with $I=4 dot 3^m$ and $D$ as in Lemma 12,
$ 12^m (22D I)^s dot N^m (N delta E_j)^s <= 1. $
For the first choice the final two factors are exactly $A_j$. In particular $j=1$ gives one symbol as soon as $A_1$ is sufficiently small, uniformly over all positive failure tolerances.

To prove this claim, take $a=ceil(10N)$ and precompose with $x'_i=min{x_i,1-1/a}$. This contraction moves each coordinate by at most $1/a$. All ordinary bins are now at most $a-1$ and all shifted digits are at most $a$. Use the construction of #see(5) with
$ delta'=I delta, quad sigma=4 delta', quad R=1/(11N delta' E_j). $
Because $a<=11N$, #seeq(18) holds with $delta'$. The displayed sufficient condition and $a+1<=12N$ give $(a+1)^(m)(2D)^s<=R^s$. In particular $R>=2D$ and $B=floor(R/D)$ satisfies $(a+1)^m<=B^s$. Take the same packed family of $P$ seeds and the same busy-axis rule, now evaluated at $x'$.

#lead[An analog check on the shifted digits]
For each channel $ell$ take $c_ell$ to be the index, from zero to $3^m-1$, of its shifted tail vector modulo three. On survivors prescribe the extra value $8 delta c_ell$. Else prescribe the whole interval $[0,sigma/2]$. These bands are compatible with speed $L$. Two surviving points with different marks have different shifted vectors and are therefore at distance at least $1/(a Q)$ by #see(5), while #seeq(20) gives $sigma a Q<=L$. Whenever one point is erased its band contains all possible prescribed values. The cone argument #seeq(23) supplies a bounded $L$-Lipschitz selection $g_ell$. Use the actual signal $(f+g)/2$, with $f$ from #seeq(23) at the larger scale. The mean is still bounded and $L$-Lipschitz, independent of the digital choice.

In the integer table at the true noise $delta$, choose representatives only among inputs outside the seed's exceptional set. If two such inputs have matching tags and table indices, their new signals differ by less than $3 delta$. Thus the old signals differ by less than $6 delta+sigma/2<sigma$. On every common survivor the integer targets agree as before, and the extra values differ by less than $6 delta$. So the marks agree there too. On *all* channels the two head bins differ by at most eight, by the band estimate of #see(5).

Consider one tail axis. On each common survivor, the difference of the two shifted digits is a multiple of three. It is also within one of the difference of the two ordinary digits. There is only one possible such multiple, so the vector of shifted differences is independent of the common survivor. In particular its radix value, the difference of two shifted tail numbers, is divisible by every common surviving modulus. It has absolute value below $(a+1)^m<=B^s$, hence vanishes. All shifted tail digits agree and the ordinary tail digits differ by at most one. Since the largest ordinary bin difference is eight and the contraction moves points only down by at most $1/a$, the input distance is at most $10/a<=epsilon$. This proves the claimed reconstruction at all boundary readings. The tags, exceptional sets and the countable table are Borel. The pointwise seed guarantee is unchanged.

#lead[The exact bit]
For the three-input example use $j=2$ and $s=1$. Here $D=8064$, $I=12$, and $12^(m)(22 D I)^s=25 thin 546 thin 752$. With $A_2=1/x$ the condition holds for $x>=25 thin 546 thin 752$. Just two tags and $ceil(3 x^8)$ seeds suffice. Averaging proves the bound for every prior. This completes the example with an explicit sufficient cutoff. #done

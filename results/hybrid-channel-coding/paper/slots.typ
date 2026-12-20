#import "style.typ": *
= Staggered changes and residue recovery <sec-slots>

In this section write $r=k+m$ and index coordinates from zero. The first $k$ coordinates each supply a coarse bin to one channel. The last $m$ are packed into a single integer. A surviving output reports one residue of that integer, in addition to its coarse bin. When one input coordinate changes its bin, the output channels make their changes in disjoint time intervals.

#title[Lemma 12][A finite family with a prescribed gain]
#emph[Let $1<=j<=k$, $s=k-j+1$, $a>=1$ an integer with $a epsilon>=1$, $L>=1$, $delta>0$ and $0<p<=1$. Suppose $R>=1$ and
#eq(18,[$ R a delta<=1, quad (R a delta)^j<=L^j p. $])
Put $C=binom(r,j)$ and $P=ceil(C/p)$. There are $P$ Borel codes with the same alphabet size $M'$, each with a Borel exceptional set, such that every input belongs to at most $C<=p P$ of these sets. Outside the respective set the code works for the entire closed noise ball. With
$ K=2C^2, quad W_0=1+(1+k)k!, quad D=32k W_0 K, quad H=9^k 2^(k r+k), $
one can take
#eq(19,[$ M' R^s <= (2D)^s H lr(((a+1)^m+R^s)). $])
]

== Integer choices and a small set of seeds

If $1<=R<=D$, repeat the projection code #seeq(7) for all $P$ indices with empty exceptional sets. Since $a delta<=1$, the projected modulus is at most six. Hence #seeq(19) holds. Otherwise take
$ B=floor(R/D), quad S=min lr({z in ZZ_(>=1):p z^j>=K}), quad Q=k S, quad sigma=4 delta. $
In particular $1<=B$, $D B<=R<=2D B$. Put $Y=R a delta$. If $S=1$, then $S Y<=1$. If $S>=2$, minimality gives
$ ((S-1)Y)^j <= (S-1)^j L^j p < K L^j <= (K L)^j. $
Since $S<=2(S-1)$ in this case, always $S Y<=2K L$.

For $0<=ell<k$ define
$ b_ell=1+(B+ell)k!, quad W=1+(B+k)k!, quad A=sigma W. $
These integers $b_ell$ lie in $[B,W)$ and are pairwise coprime. Each is coprime to $k!$, while the difference of two of them is $k!$ times a nonzero integer of absolute value at most $k$. Every prime factor of that difference divides $k!$. Because $W<=W_0 B$, the two requirements on the signal hold simultaneously,
#eq(20,[$ A(a+2) <= (12 W_0)/D Y <= 1, quad
  4 A a Q <= (16 k W_0)/D S Y <= L. $])
Here we used $a+2<=3a$. These are the only range and speed requirements in the construction.

A seed is a vector $h$ in $lr({0,dots,S-1})^r$. Take a maximal collection in which distinct vectors agree in fewer than $j$ positions. Every vector agrees with a member on some $j$ positions, and each member thus covers at most $C S^(r-j)$ vectors. The collection has size at least $S^j/C$. This is the elementary greedy packing argument. As $p P<=C+p<=2C$ and $p S^j>=2C^2$, at least $P$ members are available. Fix any $P$ of them once, independently of the input and the prior.

== Bins, transitions and erasures

For input $x$ and seed $h$, define ordinary bins, times and prescribed change slots by
#eq(21,[$ q_i=floor(a x_i), quad t_i=floor(Q(a x_i-q_i)), quad I_(i ell)=k h_i+ell. $])
Thus $0<=q_i<=a$ and $0<=t_i,I_(i ell)<Q$. At $x_i=1$ the bin is $a$ and the time is zero. For output $ell$ use the bit $e_i^ell=ind_{t_i>=I_(i ell)}$ and the shifted vector $q^ell=q+e^ell$. Mark $ell$ erased when some $i$ has $t_i=I_(i ell)$. In particular equality at either end of a slot is governed by #seeq(21) and the displayed inequalities. Call an axis $i$ busy if $h_i=floor(t_i/k)$. Such an axis interrupts just one channel, and every interruption comes from a busy axis. Declare as exceptional the set $E_h$ where at least $j$ axes are busy. Else there are at least $k-j+1=s$ surviving channels.

For fixed $x$, a set of $j$ busy axes prescribes $j$ entries of $h$. At most one retained seed has those entries. Summing over the $C$ axis subsets proves the required pointwise failure count. For comparison, without thinning, the same count is at most $C S^(r-j)$ among all $S^r$ seeds. Both estimates hold for the same certificate $E_h$, which is Borel by the floor and comparison rules.

Write the tail number as
$ T(q)=sum_(u=0)^(m-1) q_(k+u) (a+1)^u. $
It lies in $[0,(a+1)^m)$ and determines all tail bins. The empty tail gives zero. Extend $T$ by the same linear formula to arbitrary nonnegative integer vectors. The equality $T(q^ell)=T(q)+T(e^ell)$ then holds even for a shifted entry $a+1$. We will only invert the original bounded digits.

== One Lipschitz map for the entire alphabet

The desired center and tolerance on output $ell$ are
#eq(22,[$ D_(ell)(x)=sigma [W q_ell^ell + (T(q^ell) mod b_ell)], quad
  E_(ell)(x)=3 A ind_{ell " erased at " x}. $])
We suppress the seed in these functions. The center lies between $A q_ell$ and $A(q_ell+2)$ and hence in $[0,1]$ by #seeq(20). At two inputs a distance $z$ apart, the absolute center difference is at most $A(a z+3)$, by the floor inequality.

If either point has channel $ell$ erased, the tolerances pay $3A$ of this difference, and $A a<=L$. Suppose both survive. For a stable axis, separating the cases $t_i<I_(i ell)$ and $t_i>I_(i ell)$ gives
$ Q q_i^ell + I_(i ell)+1 <= Q a x_i + Q, quad Q a x_i < Q q_i^ell+I_(i ell). $
Indeed in the first case $q_i^ell=q_i$, the fractional time is strictly below $I_(i ell)$, and $I_(i ell)+1<=Q$. In the second case the time is at least $I_(i ell)+1$, and $q_i^ell=q_i+1$. If the two shifted vectors differ, use the lower inequality at the larger shifted bin and the strict upper inequality at the smaller. It follows that $Q a z>=1$. Hence $A(a z+3)<=4 A Q a z<=L z$. If the shifted vectors agree then the centers coincide. In all cases,
$ D_(ell)(x)-E_(ell)(x) <= D_(ell)(y)+E_(ell)(y)+L norm(x-y)_infinity. $

Use the supremum of cones
#eq(23,[$ f_(ell)(x)=max lr({0, sup_(y in X_r) lr((D_(ell)(y)-E_(ell)(y)-L norm(x-y)_infinity))}). $])
This function is $L$-Lipschitz because every function in the supremum is so with the same constant. It is bounded between zero and one. Testing $y=x$ gives the lower side of the desired band, and the preceding pairwise inequality in reverse order gives the upper side. Thus $abs(f_ell-D_ell)<=E_ell$. In particular the center is hit exactly at every survivor. Taking these coordinates together gives a single admissible $f$ for the fixed seed. The formula is defined on the entire input cube without any choice of message.

== Decoding with closed error balls

Send the high part $floor(T(q)/B^s)$, the first $k$ original bins modulo nine, all $k r$ shift bits and the subset of erased channels. The number of messages is at most
#eq(24,[$ H lr((1+floor((a+1)^m/B^s))). $])
This is Borel because it factors through #seeq(21). Use the countable table from #see(2). Suppose two inputs agree in the transmitted fields and can yield the same rounded reading. Their true signals differ by less than $3 delta<sigma$ on each channel. Both inputs have the same erasures.

The actual signal lies between $A(q_ell-3)$ and $A(q_ell+5)$, including on an erased channel. If the two ordinary bins on one of the first $k$ axes differed by at least nine, their signal intervals would be separated by at least $A>=sigma$. Hence those bins agree by their residue modulo nine.

The centers on each surviving channel are exact integer multiples of $sigma$. The strict signal inequality implies equality of the integers. Reducing the integer in #seeq(22) modulo $W$ recovers the shifted residue because it is less than $W$. Cancel the common additive change $T(e^ell)$ modulo $b_ell$ using the common shift bits. The two original tail numbers therefore agree modulo every surviving modulus. If either input lies outside $E_h$, at least $s$ channels survive for both. By pairwise coprimality the product of their moduli, at least $B^s$, divides the difference of the original tail numbers. Equality of their high parts makes the absolute difference strictly less than $B^s$. The tail numbers and thus all original bins agree.

Consequently any consistent table representative is within $1/a<=epsilon$ of the good input. This proof includes every error of norm exactly $delta$, negative readings and points on bin boundaries. Since $R<=2D B$, #seeq(24) implies #seeq(19). This proves Lemma 12. #done

== Selecting a code for each prior and choosing the best stage

For any Borel probability $mu$ integrate the certificate bound $sum_h ind_(E_h)(x)<=p P$. It gives $sum_h mu(E_h)<=p P$. Fix a seed with $mu(E_h)<=p$. The sender and receiver now use its deterministic code, and $X_r without E_h$ is a Borel good set. This selects the seed *after* fixing the prior and *before* any input or perturbation. The same family, with a uniform public coin, provides the pointwise guarantee at every input.

To obtain #seeq(3) take $a=ceil(N)$, $m=r-k>0$, $0<p<=1/2$, and $delta>0$. If $delta>=epsilon$, use #seeq(7). Otherwise $a delta<=2$ and #seeq(7) costs at most $10^k (a+1)^m$. Use it when the smallest term inside the minimum is $N^m$. For a minimizing stage $j$ set
#eq(25,[$ R=1/(2N delta E_j), quad E_j=max{1,1/(L p^(1/j))}, quad s=k-j+1. $])
Then $R a delta<=1/E_j<=min{1,L p^(1/j)}$, and $N^m=2^s A_j R^s$. If $R<=1$, projection costs at most $10^k 3^m 2^k A_j$. Otherwise apply Lemma 12. Since $a+1<=3N$, the size is at most
$ (2D)^s H (1+3^m 2^s A_j). $
This is bounded by a fixed dimension-only multiple of #seeq(3), also when $A_j<1$. The physical constraints and the integer rounding are therefore met simultaneously throughout the parameter range. At $p=0$, projection is already the upper bound. Together with #see(4) this finishes Theorem 1 for $k<=r$ and positive noise, with $k=0$ covered in #see(2).


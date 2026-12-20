#import "style.typ": *
#pagebreak()
== A prescribed number of seeds at every noise level <sec-scalar-seed>

Return to the concave moduli of Theorem 7. A single scalar admits a sharper tradeoff than the small-noise interval of §9.6. We can prescribe the number of seed values before designing the code. The resulting answer combines an integer loss allowance with the original noise constraint.

#title[Proposition][One scalar and a finite support limit]
#emph[Let $r=1+m$, $P>=1$ be an integer and $b=floor(p P)$. Use the actual public correctness condition #seeq(38). Write $M_P$ for the least size for $P$ equally likely seeds and $M_P^*$ for the least size allowing any distribution on those $P$ values. With $0/0$ defined as zero in the following display, at *every* noise radius,
$ M_P^* asym M_P asym
  max lr({1, N^(m-b), N^(1+m) delta, N^m delta/(max{delta,omega(p epsilon)})}). $
]

Only $m$ enters the constants. The equally likely upper bound has Borel failure certificates. For $omega(t)=L t$, the final term at positive $delta,p$ is $min{N^m,N^(1+m) delta/(L p)}$. At $delta=0$, the order is $N^(max{0,m-b})$ even for infinite initial slope. A finite seed with $b=0$ has to give an all-points code. These conclusions concern the *best choice* of weights on at most $P$ values and the specific uniform choice. Assigning all weight to one value need not give this improvement.

#lead[Lower bounds]
For $delta>0$ selection and #seeq(42) give the last two terms. At $delta=0$ they vanish. For the other obstruction, under any weights there is a subset of $b+1$ seeds of mass greater than $p$. Take the cyclic windows of that length, whose average mass is $(b+1)/P>p$. Their length is at most $P$. The concatenation argument of §9.6 uses only continuity, which follows from the modulus assumption. It gives $N^(m-b) less M_P^*$ whenever $m>b$. The unit lower bound handles all other cases.

#lead[The shift schedule]
Put $d=min{m,b}$. If $d=0$ or $delta>omega(p epsilon)$, the all-points scalar code has the required order, so repeat it. Otherwise $m,d,p$ are positive. Split the input into $(u,x,v) in [0,1] times X_d times X_(m-d)$. Transmit $v$ with the $q^(m-d)$-label cover of #see(2), where $q<=N$. No subsequent operation needs $v$. Let
$ n=ceil(N), quad S=ceil(2m/p), quad a=1/(8 n S), quad alpha_i=i/(2S) quad (0<=i<S). $

For shift $alpha_i$, declare an input stable if each $n x_j+alpha_i$ is farther than $n a$ from the integers. This defines a Borel set. Each axis is unstable for at most one shift by the spacing modulo one, so at most $d$ of the $S$ shifts are lost at any fixed point. Use shift $i$ for all seeds whose zero-based index is $i$ modulo $S$. For $P<S$ the number of lost seeds is at most $d<=b$. For $P>=S$ it is at most
$ d(floor(P/S)+1) <= 2 d P/S <= p P. $
This includes all ties in the allowed loss count.

#lead[The prescribed levels]
At a stable point use the positional address and level
$ E=sum_(j=0)^(d-1) (n+1)^j floor(n x_j+alpha_i),
  quad V=2(n+1) E+n u. $
Take the signal to be $V/K$ there, with
$ K=4(n+1)^(d)(n+1+1/omega(a)). $
The shifted digits are between zero and $n$, hence $0<=V<K$. The scale makes the prescribed signal obey $omega$. Indeed for two stable points at distance $t$, equality of their labels gives a level change at most $n t$. Otherwise $t>=a$, since a shifted bin wall separates some pair of coordinates. Each corresponding digit differs by at most $n t+1$. The sum of the place values is $((n+1)^d-1)/n$, so
$ abs(Delta V) <= 2(n+1)((n+1)^d-1)(t+1/n)+n t
  <= 4(n+1)^(d+1)t+4(n+1)^d <= K omega(t). $
The last step uses both $omega(t)>=t$ and $omega(t)>=omega(a)$. Extend to every input by the supremum of zero and the lower cones $V(y)/K-omega(dist(y,dot))$ over all stable $y$. This stays in the unit interval, agrees on the prescribed set, and obeys the modulus by its triangle inequality. If no point is stable, use zero. This single signal is independent of the digital message.

#pagebreak()
#lead[One residue]
Set $D=delta K$. In addition to the bins of $v$, send $floor(V)$ modulo
$ B=cases(1 & "if "4D<=1, floor(2D)+3 & "if "4D>1). $
Use the same floor formula for the tag at every point. It is Borel. Round a noisy reading $y$ to $floor(4 K y)$. For every combination of residue and rounded reading choose a representative $(u,x)$ from the cube whose *prescribed* level could have given the combination, allowing every disturbance in the closed interval. No stability requirement is needed on the representative. Empty entries take a default value. The resulting decoder is Borel because this is a countable table.

Indeed the true stable pair belongs to the candidate set. For any two candidates the levels differ by at most $2D+1/4$. When $4D<=1$ this is less than one. In the other case the integer floors differ by less than $2D+1/4+1<B$, so the residue forces equality. The levels thus differ by at most one in both cases. Distinct addresses would give a difference at least $2(n+1)-n>1$. Consequently all shifted digits agree, and the continuous coordinates $u$ differ by at most $1/n$. This recovers every coordinate to $epsilon$.

#lead[Cost]
Let $C_m=16(2m+1)$ and $H_m=4 dot 3^(m)(3+C_m)$. Since $n epsilon<=2$ and $p S<=2m+1$, one has $p epsilon<=C_m a$, and the chord inequality gives $omega(p epsilon)<=C_m omega(a)$. Using $n+1<=3N$,
$ delta K N^(m-d) <= 4 dot 3^m (3 N^(1+m) delta + C_m N^m delta/omega(p epsilon)). $
Since $B<=1+10D$, the total cost $B q^(m-d)$ has the claimed bound in the remaining range $delta<=omega(p epsilon)$. In particular the loss depends only on dimension, regardless of how $P$ varies with the other parameters. #done

#title[Corollary][Exact support for a one-symbol code]
#emph[Suppose $m>=1$ and let $T=epsilon^m min{epsilon,omega(p epsilon)}$. At sufficiently high resolution $N$ depending only on $m$, one digital symbol with at most $P$ seed values requires
$ p P>=m quad "and" quad delta less T. $
The noise restriction holds even for the deterministic problem under normalized volume. Conversely $p P>=m$ and $4 H_m delta<=T$ suffice for one symbol with $P$ equiprobable seeds. In this noise interval and for $p>0$ the *least* cardinality, allowing unequal weights, is exactly $ceil(m/p)$. For $omega(t)=L t$, the scale is $T=epsilon^(1+m) min{1,L p}$.
]

#lead[Proof]
With a singleton alphabet, the support term rules out $b<m$ as soon as $N$ exceeds the comparison constant. If $delta>0$, the last term of #seeq(42) rules out $delta>=omega(p epsilon)$ for the same reason. The remaining two bounds in that equation give $delta less T$. For $delta=0$ the noise assertion is automatic. Conversely $p P>=m$ gives $d=m$ and $p>0$. The cost estimate for $delta K$ bounds it by $H_m delta/T$. Thus $4D<=1$ and there is no digital tail. The case $P=ceil(m/p)$ realizes the lower bound. #done

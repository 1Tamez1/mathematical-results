#import "style.typ": *
= One scalar with a prescribed modulus <sec-modulus>

Let $r=1+m>=1$. Replace the Lipschitz condition by
$ abs(f(x)-f(y))<=omega(norm(x-y)_infinity), $
where $omega:[0,1]->[0,infinity)$ is continuous, nondecreasing and concave, $omega(0)=0$ and $omega(t)>=t$. Keep all other requirements, including bounded range.

#title[Theorem 7][A uniform estimate and a dichotomy]
#emph[For $delta>0$ the least worst-prior alphabet satisfies
#eq(42,[$ M_(p)(omega) asym max lr({1,N^r delta,
  N^m delta/(max{delta,omega(p epsilon)})}). $])
For $p>0$ the fraction is $min{1,delta/omega(p/N)}$, and for $p=0$ it is one. The constants depend only on $r$, uniformly over the allowed moduli. With $delta=0$, a single message suffices for $p>0$. At $delta=p=0$ the answer has order $N^m$ if $lim_(t arrow.b 0) omega(t)/t$ is finite, and equals one if that limit is infinite. In particular every Hölder modulus $t^alpha$, $0<alpha<1$, permits one symbol at zero noise and zero exceptional mass.
]

== A converse by changing the noise scale

Concavity gives $omega(b)a<=omega(a)b$ for $0<=a<=b<=1$. Suppose a code with $M$ symbols passes for uniform measure at $delta>0$. If $p>0$ take $t=p epsilon$ and $a=max{delta,min{1,omega(t)}}$. If $p=0$ use continuity to choose $0<t<=1$ with $omega(t)<=delta$ and take $a=delta$. In both cases
$ p epsilon<=t<=a, quad delta<=a<=1, quad a<=max{delta,omega(p epsilon)}, quad
  L=a/t>=1, quad L p<=N a. $

Approximate the signal from above by
$ g(x)=sup_(y in X_r) lr((f(y)-L norm(x-y)_infinity)). $
Then $0<=f<=g<=1$, $g$ is $L$-Lipschitz and $g<=f+a$. Indeed at distances up to $t$ the signal changes by at most $min{1,omega(t)}<=a$. At larger distances $z$ use $omega(z)<=omega(t)z/t$ if $omega(t)<=a$, and otherwise use $a=1$.

Use $g$ with the *larger* noise radius $a$. Append to the original message the residue of $q=floor(f(x)/delta)$ modulo $b=floor(8a/delta)+2$. On receiving $z$ read $i=floor(z/a)$, and choose a nonnegative integer $q'$ with that residue and $abs(q' delta-i a)<=4a$, if possible. The true $q$ is feasible by adding the two rounding errors, the signal approximation error and the new noise. There is only one possible integer, since $b delta>8a$. Use the old decoder at $q' delta$. This lies within $delta$ of the original signal at every admissible reading, so the same exceptional set suffices. The construction is Borel by continuity of the old signal and the countable table.

By Theorem 1's uniform-law lower bound at noise $a$ we have
#eq(43,[$ M b more max{N^r a,N^m}. $])
Indeed $L p<=N a$ forces the scalar stage to cost at least $N^m$ when $p>0$, and $p=0$ already has that lower bound. For $r=1$ use $N^m=1$. Now $b delta<=10a$, so #seeq(43) gives both nontrivial terms in #seeq(42), with $M>=1$ supplying the first. The approximation may have very large speed. The uniformity of Theorem 1 in speed is essential here.

== The modulus at small and large distances

Write $F$ for the right side of #seeq(42), and put $a=ceil(N)$, $t=p epsilon$, $R=min{epsilon,omega(t)}/(2 delta)$. If $R<=1$, then $N^m<=2F$. In fact either $epsilon<=2 delta$, in which case volume pays for this term, or $omega(t)<=2 delta$, in which case the fraction in #seeq(42) is at least $1/2$. Projection with residues in #see(2) costs $O_(r)(F)$ and has the required modulus.

Suppose $R>1$. Then $p>0$, $L=omega(t)/t>=1$ and
$ R a delta<=1, quad R a delta<= omega(t)/epsilon=L p, quad N^m<=2F R. $
For the last inequality, if $2R delta=epsilon$ use the volume term, otherwise use the fraction in #seeq(42), with $omega(t)>delta$. We adapt #see(5) with $k=j=s=1$. Take $K=m+3$, $W_0=3$, $D=32 W_0 K$ and $S=ceil(K/p)$. If $R<=D$ use projection again, since $N^m<=2 D F$. Otherwise take $B=floor(R/D)$, $sigma=4 delta$, $W=B+2$, $A=sigma W$. Use the $S$ seeds having a common slot index on all $r$ axes. At fixed input, each axis forbids only one index, so at most $r<=p S$ seeds fail. In particular $p S<=K+1$.

We have $S R a delta<=2K L$ and $W<=W_0 B$, so #seeq(20) holds with these constants. Moreover $24 A<=R delta$ since $K>=3$. It follows that $2 A a<=1$ and $18 A<=omega(t)$. The one signal from #seeq(23) is $L$-Lipschitz. At distance $z<=t$ its variation is at most $L z<=omega(z)$ by concavity. At distance $z>=t$, the coarse intervals used after #seeq(24) bound the variation by
$ A(a z+9)<=z/2+omega(t)/2<=omega(z). $
Thus the same global map meets the modulus even across transitions. Recovery and the Borel rules are unchanged. By #seeq(24) and $R<=2 D B$, the alphabet is $O_(r)(1+N^m/R)=O_(r)(F)$. Average the certificates as in #see(5) to choose a code for each prior. This proves #seeq(42).

== A singular staircase for every infinite slope

For $delta=0$, $p>0$, use the scalar tent of #see(7), which is 1-Lipschitz. For $p=0$, the ratio $omega(t)/t$ is nonincreasing as $t$ increases on $(0,1]$. Thus its right limit at zero is its supremum, possibly infinite. A finite limit gives a Lipschitz bound and Proposition 6 applies with its unchanged constant. Projection works in reverse. Now suppose the limit is infinite.

For $n>=0$ choose $d_n in (0,1]$ satisfying $omega(d_n)=2^(-n)$ by continuity. Any such choices work. Monotonicity and the chord bound imply $2 d_(n+1)<=d_n$. Also $d_n<=2^(-n)$ and
$ 2^n d_n=d_n/omega(d_n) -> 0. $
Start with $[0,d_0]$, replacing each interval of length $d_n$ by its two end intervals of length $d_(n+1)$. Write $cal(I)_n$ for the $2^n$ intervals at level $n$. Their interiors are pairwise disjoint, and endpoints may coincide.

Define $l_(n)(x)$ to be $2^(-n)$ times the number of these intervals ending at or before $x$, and $u_(n)(x)$ to be $2^(-n)$ times the number starting strictly before $x$. Passing to children increases the former weakly and decreases the latter weakly. Since $l_n<=u_n$, the function
$ H(x)=sup_n l_(n)(x) $
lies between the two counts at every level. It is nondecreasing, $0<=H<=1$, $H(0)=0$ and $H(x)>0$ for every $x>0$, by the leftmost interval at a sufficiently fine level.

If $0<=y-x<=d_n$, then at most one interval contains $x$ in its interior and at most one starts in $[x,y)$. Hence $u_(n)(y)<=l_(n)(x)+2 dot 2^(-n)$. Given $0<t<d_0$, take $n$ such that $d_(n+1)<=t<=d_n$. For $abs(y-x)<=t$ we obtain
#eq(44,[$ abs(H(y)-H(x))<=2 dot 2^(-n)<=4 omega(t). $])
This also holds for $d_0<=t<=1$ by the range, and for $t=0$. Define
$ Z=lr({0}) union inter.big_n union.big_(I in cal(I)_n) "int"(I). $
This Borel set has length zero by the total-length bound. At each $x>=0$ outside $Z$ the counts coincide at some level, hence $H(x)$ is a positive dyadic number.

Label cells by the shifted grid of #see(7) with $a=ceil(N)$, writing $c(x)$ for the label and $h(x)$ for the distance to the planes. Enumerate the countable labels injectively by integers $i(c)>=0$. Choose $lambda in (0,1]$ such that no positive integral power is a ratio of two positive dyadic numbers. Only countably many choices are forbidden. Use the one-symbol signal
#eq(45,[$ f(x)=1/4 lambda^(i(c(x))) H(h(x)). $])
It is bounded in $[0,1]$. Within a label use the Lipschitz property of $h$ and #seeq(44). Across distinct labels each height is at most the distance of the points, so each nonnegative signal is at most the modulus of that distance. This proves the required global condition. When $h(x) in.not Z$, the value identifies the label by disjoint countable lists. The countable inverse table and the corner estimate are Borel.

For a fixed $x$, take one common shift uniform on $[0,1]$. For each axis the distance of $a x_i$ plus that shift to the integers, divided by $a$, has null preimage for every Lebesgue null set. Indeed the function of the shift is piecewise affine with nonzero slopes and finitely many pieces. The minimum takes one of these finitely many values, so its preimage of $Z$ is null as well. This needs no independence of the distances. Joint measurability and Fubini give a shift for which $h^(-1)(Z)$ is Borel and null under any specified prior. This proves the one-symbol result. The Hölder specialization follows from $t^(alpha-1)->infinity$ as $t$ decreases to zero. #done


== Public coins and a finite law for the modulus

At all points the scalar order is $max{N^m,N^r delta}$ for every such $omega$. At positive noise use #seeq(42) at $p=0$ for the lower bound. At zero noise use the continuous waist #seeq(30) when $m>0$ and the trivial bound one when $m=0$. Projection gives the upper bounds. The input of dimension zero separately has size one under every criterion.

The public model of #see(9) has the same orders as Theorem 7. The certificates above give finite families at positive noise with $p P<=r+3$, and #see(7) gives them for positive failure at zero noise. With finite slope and $delta=p=0$ use projection. With infinite slope and $delta=p=0$ use #seeq(45) with a uniform shift. The decoder table keys are fixed independently of the shift. Its entries vary continuously with the shift through the cell corners. Splitting on the countably many keys and using the default elsewhere proves joint Borel measurability. Selection applies to the actual failure sets as in #see(9). A finite seed with zero allowed failure would require every member to be good everywhere.

There is also a finite test at $delta>0$ for arbitrary prescribed $omega$. Choose $q$ such that $1/q<=epsilon$ and $omega(1/q)<=delta/2$, possible by continuity at zero. Use uniform measure on $lr({0,dots,q-1})^r/q$. This choice precedes $p$. Suppose a code passes the test with $M$ tags. On $[0,1)^r$ keep its analog signal at the actual input $x$ and send the tag at $u=floor(q x)/q$. Use the old decoder and clip. At noise $delta/2$ the reading is within $delta$ of the signal at $u$. If $u$ passed, the reconstruction is within $epsilon+1/q$ of $x$. The union of the half-open cells of passing vertices has exactly their grid fraction in uniform cube measure. Extend the tag arbitrarily and measurably on the remaining outer boundary. We have obtained a uniform-law code at $epsilon'=min{1,2 epsilon}$, $delta'=delta/2$ and the same $p$.

The lower bound at these intermediate scales still controls the entire price at the original ones. Indeed $N<=2/epsilon'$ and $omega(p epsilon')<=2 omega(p epsilon)$ by the chord inequality, with zero handled separately. Thus the original volume term increases by at most $2^(r+1)$ relative to its new value, and the original final term in #seeq(42) by at most $2^m dot 4=2^(r+1)$. Applying the upper construction at the *original* tolerances yields the required replacement family with $O_r(M)$ symbols and $p P<=r+3$.

== Every resolution of the scalar test

In fact let $q>=1$ be arbitrary, $h=1/q$, $e=max{epsilon,h}$, $S=1/e$ and $Delta=max{delta,min{1,omega(h)}}$. For $delta>0$ the minimum for the grid law satisfies
$ M(q) asym max lr({1,S^r delta,S^m delta/(max{Delta,omega(p e)})}). $
To see this, use the argument of §9.4 with one output. The signal moves by at most $Delta$ from a corner to any point of its cell. Thus the residue simulation gives the lower bound in #seeq(42) at accuracy $min{1,2e}$ and noise $Delta$, divided by $O(Delta/delta)$. Conversely apply #seeq(42) to the grid law at accuracy $e/3$ and noise $Delta$. Insert one digit per site as in §9.4. Whenever $B>1$, distinct sites at distance $d$ satisfy $omega(d)>=omega(h)>=Delta$. The new difference is at most $omega(d)/2+Delta/2<=omega(d)$. These prescribed values $u_v$ extend by $max{0,max_v (u_v-omega(norm(x-v)_infinity))}$. Indeed $omega(c)<=omega(a)+omega(b)$ for $a,b,c in [0,1]$ with $c<=a+b$, by monotonicity if $c<=max{a,b}$ and otherwise by the chord inequality. The same candidate test therefore works. The accuracy factors cost at most $3^r$ by the chord inequality. Multiplying the price at $(e,Delta)$ by $delta/Delta$ and taking the maximum with one gives the display.

Thus $h<=epsilon$ and $omega(h)<=delta$ already suffice. If $m>0$, $p=0$, $epsilon<=z$ and $delta<=z min{epsilon,omega(h)}$, each displayed term is at most $z N^m$, so $M(q) less z M_p$.

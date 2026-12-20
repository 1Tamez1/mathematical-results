#import "style.typ": *
#import "figure.typ": phase-figure
= Phase transitions <sec-phases>

Use $1<=k<r$ and write $m=r-k$. We distinguish the minimizing stage from the final exponent, which is truncated below at zero. All formulae are pointwise in the scales. In particular no unspecified constant is used to locate a tie between two terms of the rate expression.

#title[Corollary 2][All stages occur]
#emph[Let $L=1$, $delta=N^(-1-u)$, $p=N^(-beta)$ with $0<u<m/k$ and $beta>0$. For fixed $u,beta$ and
#eq(32,[$ (j(j-1))/(k+1) u <= beta <= (j(j+1))/(k+1) u, quad 1<=j<=k, $])
we have
#eq(33,[$ lim_(N->infinity) (log M_p)/(log N)
      = m-(k-j+1)(u-beta/j). $])
For $beta>=k u$ the limit is $m$. Adjacent expressions agree at both endpoints of each interval where a neighbor exists.
]

#lead[Proof] Give the uniform option index $k+1$ and put $s_j=k+1-j$. For $1<=j<=k+1$ the powers of $N$ inside the minimum of #seeq(3) have exponents
$ V_j=m-s_(j)(u-beta/j), quad V_(j+1)-V_j=u-((k+1)beta)/(j(j+1)). $
The difference formula is for $1<=j<=k$. It increases with $j$. Thus the minimum is attained exactly at the indices in #seeq(32), including index $k+1$ when $beta>=k u$. Each of the first $k$ stages has nonempty interior, of width $2j u/(k+1)$ for $j<=k$. The volume exponent $m-k u$ is positive and no larger than any $V_j$. By Theorem 1 the alphabet lies between $N^(V_j)/D$ and $D N^(V_j)$ for a dimension-dependent constant $D$, as soon as $N^(-beta)<=1/2$. Taking logarithms changes the normalized exponent by at most $log(D)/log(N)$, which tends to zero. This proof also works at $k u=m$, where the volume exponent is zero. #done

#phase-figure()

== Changing the sensitivity

At any resolution $N>1$ with $0<delta<=epsilon$ and $p>0$, set
$ u=log_(N)(epsilon/delta), quad ell=log_N L, quad beta=log_(N)(1/p). $
Then $u,ell>=0$, $beta>0$, $delta=N^(-1-u)$, $L=N^ell$, $p=N^(-beta)$. For clarity we now write $V_j$ for the exponent *including* sensitivity. For $1<=j<=k+1$ put
#eq(34,[$ V_j=max{m-s_j u, m-s_(j)(u+ell-beta/j)}
      =m-s_j u+s_j max{0,beta/j-ell}. $])
The second term of this maximum is the sloping branch for $j<=k$. It is active from $beta=j ell$ onwards. The volume exponent is still $m-k u$ and is dominated. Therefore the exact exponent of the rate in #seeq(3) is $max{0,min_j V_j}$. With fixed positive $beta$ and fixed $u,ell$, this is also the limit of the normalized logarithm of the actual minimum.

Put $T_0=0$ and for $1<=j<=k$ define
#eq(35,[$ T_j = max lr({j(ell+u/s_j), (j(j+1)(u+ell))/(k+1)}), quad T_k=k(u+ell). $])
For $u>0$ the minimizing indices are precisely those with $T_(j-1)<=beta<=T_j$, where the upper condition is omitted for $j=k+1$.

Indeed the constant branch of $V_j$ is below the next constant branch by $u$. Its sloping branch is no higher than the next constant branch precisely for $beta<=j(ell+u/s_j)$. It is no higher than the next sloping branch precisely for $beta<=j(j+1)(u+ell)/(k+1)$, by the difference calculation above. The next price is a maximum, so *either* comparison suffices. This proves $V_j<=V_(j+1)$ exactly up to $T_j$. For $u>0$ the order is strict below the threshold and reverses strictly above it. Both terms defining the threshold increase strictly in $j$, so the adjacent tests also characterize the global minimizers. For $ell=0$ the second threshold dominates, since $(j+1)s_j>=k+1$. This recovers #seeq(32).

At $u=0$ the minimum is $m$. It is attained at $k+1$ and at all indices $j<=k$ with $beta<=j ell$. For $u>0$ the full exponent $m$ is first reached at $beta=k(u+ell)$, since $V_j<m$ exactly when $beta<j(u+ell)$ for $j<=k$. The condition for the *lower* truncation to give exponent zero is
#eq(36,[$ exists j in lr({1,dots,k}): quad s_j u>=m quad "and" quad
      beta <= j(ell+u-m/s_j). $])
This follows by requiring both terms of #seeq(34) to be nonpositive. If $k u<m$ there is no such interval. Otherwise the last endpoint of the zero-exponent region is the largest of the displayed upper bounds over the eligible $j$. This test includes endpoints, including cases with a bounded alphabet across several stage changes. Boundedness alone does not assert that the alphabet has size one.

== Coarse noise, all points and extra outputs

For $N>1$, $delta>0$ define $alpha=log_(N)(1/delta)>=0$, so $u=alpha-1$. The exponent of the right side of #seeq(2) is
#eq(37,[$ U_(star) = max{0,r-k, r-k alpha, r(1-alpha-ell)}. $])
This also gives $M_p$ on the exponent scale for $p=0$ or $k>=r$. The formula follows by taking the four powers separately. As in #seeq(33), a fixed choice of $alpha,ell$ gives a genuine logarithmic limit. Here $p$ may vary arbitrarily within the cases indicated.

For $k<=r$, #seeq(37) reduces to $max{r-k,r-k alpha}$, with the switch at $alpha=1$ if $k>0$. In these dimensions, for $alpha<=1$ the volume exponent $r-k alpha$ gives the answer for every $p$, since volume is a lower bound and the all-points upper bound has this size. In particular for $0<k<r$, $p>0$ and $alpha<1$, every $N delta E_j>1$. The uniform option wins the inner minimum strictly, and volume exceeds it. At $alpha=1$ the stage ties are those just given at $u=0$. For $alpha>1$ and $0<k<r$ the all-points exponent is $m$, and the exceptional-set improvement is exactly the one described in #seeq(34)–#seeq(36).

For $0<r<=k$, remove $r-k$ from #seeq(37). The alphabet has bounded order precisely for $k alpha>=r$ and $alpha+ell>=1$ along a fixed power law. In the remaining region, the volume exponent wins for $(k-r)alpha<=r ell$, and the sensitivity exponent wins for $(k-r)alpha>=r ell$. This is just subtraction of the last two exponents, so both comparisons include equality. For $k=0$ the exponent is $r$, and for $r=0$ it is zero.

At $N=1$ a midpoint always works, and at $delta=0$ there is no finite noise exponent. In particular, substituting a very large finite $alpha$ in the $p=0$ formula would miss the discontinuity of #see(7).


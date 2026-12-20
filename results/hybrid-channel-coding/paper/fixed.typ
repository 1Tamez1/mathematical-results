#import "style.typ": *

== Fixing the analog map instead <sec-fixed>

#title[Transfer at the same signal][One finite test after the signal is fixed]
#emph[Fix the Lipschitz map $f:X_r -> X_k$ *before* selecting a prior. The tag rule and receiver may still depend on the prior. Let $A_f$ be the all-points minimum at this map. Let $W_f$ be the smallest budget that suffices for each prior. Let $B_f$ be the smallest budget that suffices for each finite list with equal weights. A new tag rule and receiver may be chosen for each list. For $0<=p<1$ put $h=1$ at $delta=0$, $h=2^k$ otherwise. Then
$ B_f <= W_f <= A_f <= h cases(
 B_f & "if" p=0, 2^(max(r-1,0)) floor(B_f/(1-p)) & "if" p>0
). $
Here $h$ multiplies both branches. In particular at $p=delta=0$ the three answers agree *exactly*. For $p<=1/2$, optimizing over a common $f$ always gives the all-points order, even with arbitrary public randomization of the discrete rule and the decoder at this signal. The selection of §9.1 preserves $f$.
]

For fixed $f,epsilon,delta$ there is also a *single* finite test, independent of $p$ and $M$, matching this order. All its sites have a common possible reading. Its size $n$ and the cost of any code at $f$ passing this test satisfy
$ (1-p)n <= M, quad A_f <= 2^(max(r-1,0)) h n. $
At $delta=p=0$ one may instead choose an exact test on a single fiber, passing with $M$ symbols if and only if $M>=A_f$. Compare the impossibility in §9.5 when the signal may be chosen after the test.

#lead[Input sets at a reading]
Let $S_y=lr({x:norm(f(x)-y)_infinity<=delta})$. For every finite list of length $n$ in $S_y$ a passing code covers at least $(1-p)n$ entries by $M$ closed $epsilon$-balls centered at the reconstructions at $y$. Thus a list with mutual distances strictly larger than $2 epsilon$ satisfies $(1-p)n<=M$. Choose a largest such list over all $y$. Its positive length is bounded by the digital bin count of #see(2), so a largest integer is attained. This is the single test for the order statement.

Suppose all separated lists in $S_y$ have length at most $n$. We can cover any finite subset by $2^(max(r-1,0))n$ closed $epsilon$-balls. For $r>=1$ choose a remaining point of least first coordinate and remove all points within $2 epsilon$. The chosen points are separated. Each group fits into an interval of length $2 epsilon$ on the first axis, and intervals of length $4 epsilon$ on the others. Bisect each of the latter and clip the resulting centers to the cube. For $r=0$ one center suffices. Under the all-lists hypothesis we can take $n=floor(M/(1-p))$. At $p=0$ instead use the direct $M$-ball cover of each finite list.

In either argument a bound $J$ on all finite subsets gives a $J$-ball cover of $S_y$ by compactness of the space $K=X_r^J$ of ordered tables. The constraint for each input is a finite union of closed sets in $K$, and every finite intersection is nonempty.

#lead[Making the tables Borel]
Let $V_y subset.eq K$ be the closed nonempty set of suitable tables. For a fixed closed ball $C subset.eq K$ the test $V_y inter C != emptyset$ is Borel. Indeed this means that, for every $n>=0$, some table in $C$ covers $S_y$ by *open* balls of radius $epsilon+2^(-n)$. The reverse implication uses a convergent subsequence in $C$ and the finite union of the closed inequalities for each fixed candidate input. For a given table, failure of the open cover is a closed condition on $y$. It is a projection of the closed relation in $(y,x)$ of membership in $S_y$ and distance at least the indicated radius from every center. The projected-out source cube is compact. Taking the union of open tests over tables in $C$, then the countable intersection over $n$, proves the claim.

Take a countable dense sequence in $K$. At stage $n$ select the first element whose closed $2^(-n)$-ball meets $V_y$, requiring at stages $n+1$ distance at most $2 dot 2^(-n)$ from the previous choice. A witness for the preceding intersection guarantees existence by density. Each choice is Borel by the tests just proved. The summable distance bounds give a limit in $V_y$, Borel as a pointwise limit. Denote this table by $T(y)$.

#lead[Using the tables]
For $delta=0$ take the table at $f(x)$. For $delta>0$ partition each signal axis into half-open intervals of length $2 delta$. Use the table at the vector of their midpoints, an allowed reading. Transmit the first covering index and, for positive noise, the parities of the interval indices. This is Borel. If two signals have maximum distance at most $2 delta$, their indices on each axis differ by at most one by the half-open convention. Equal parities therefore force identical tables. Equal covering indices give input distance at most $2 epsilon$. Section 9.9 now supplies the Borel decoder. This costs $h J$ symbols at exactly the original signal, noise and tolerance, proving the bounds.

Finally take $delta=p=0$. If all fibers admitted covers by $A_f-1$ balls, the same measurable construction would contradict minimality. With zero centers the nonempty image already rules this out. A failing fiber has a finite subset with no such cover by the same compactness argument. Its uniform law is an exact test since success with risk zero requires covering every one of its points. #done

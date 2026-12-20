#import "style.typ": *

== Two finite tests for a noiseless scalar <sec-scalar-test>

#title[Theorem][Exact reduction between successive rounding thresholds]
#emph[Suppose $k=1$, $delta=p=0$, $L>=1$ and $(q-1)2 epsilon < 1 < q dot 2 epsilon$, $q in NN$. Put $V={0, dots.c,q-1}^r$. Label its vertices by *any* function $f:V->{0,dots.c,|V|-1}$, allowing ties. For a real $t$, a pair $a,b$ straddles the reading when $f(a)<=t<=f(b)$. A table at $t$ consists of at most $M$ vertices. It hits a pair if it contains a vertex in the closed coordinate rectangle spanned by $a,b$.
]

- The *strong* test requires a table hitting all straddling pairs at each reading.
- The *weak* test has the same requirement in every open gap. At an occupied reading require only the singleton pairs $a=b$ with $f(a)=t$.

In both tests the labels are fixed across all readings, and the tables may change. It suffices to check each occupied value and one cut immediately above it. Let $S_q,W_q$ be the respective least feasible budgets. Then
$ M_all = M_pub = S_q, quad M_vol = M_0 = M_lot = W_q. $
Here $M_vol$ uses normalized volume at risk zero, and $M_0$ uses every prior at that risk. The public minima $M_pub,M_lot$ use a finite uniform seed and a general standard Borel seed, respectively, with pointwise guarantees as in #see(9). General public randomness in this assertion can use one uniform real seed and a decoder independent of the seed. At $q dot 2 epsilon=1$ the same finite optima are lower bounds and the optima for $q+1$ are upper bounds. The two tests are executable finite searches. Each terminates by $M=|V|$, by listing all vertices in every table.

#lead[Extraction]
Take a translated grid with $q$ sites per axis at spacing strictly larger than $2 epsilon$. In the full-volume problem choose it with all sites good and every segment between two sites good for almost every segment parameter, as in the proof of Proposition 6. Specifically, take every $b$th site on the grid of side $(q-1)b+1$, choosing the integer $b$ large enough to have $b/((q-1)b+1)>2 epsilon$. The values of the signal give the labels. Replacing each value by the number of strictly smaller values, counted with multiplicity, preserves all comparisons.

At a fixed reading, round every decoder output to a nearest grid site on each axis. A good point of the segment mapping to that reading forces the corresponding rounded vertex into its rectangle. Indeed the center is at most $epsilon$ beyond either end of the projected segment, less than half the grid spacing. For all-points correctness, continuity gives such a point for every straddling pair, including equality. For full volume use the tied sites themselves at occupied values. Inside any gap choose a reading missing the union of the images of the bad parameters of all the segments. This union is null by the scalar Lipschitz bound. All pairs crossing the gap are hit by this single choice, as required.

#lead[Realization]
Write $c_a=(a+bold(1)/2)/q$, $b=1/(2q)$, $eta=epsilon-b>0$. Rescale the labels into $[0,eta]$, preserving their order and ties, and write $F_a$ for the result. Define
$ d_(a)(x)=max(0,norm(x-c_a)_infinity-b), quad
  u(x)=min_a (F_a+d_(a)(x)), quad v(x)=max_a (F_a-d_(a)(x)). $
The two envelopes are 1-Lipschitz. A cell containing $x$ has center $c_j$ with $d_(j)(x)=0$, so $0<=u(x)<=F_j<=v(x)<=eta$. For a seed $z in [0,1]$ use the single scalar
$ h_(z)(x)=(1-z)u(x)+z v(x). $
This is also 1-Lipschitz. Minimizing and maximizing indices $a,b'$ satisfy $d_a,d_(b')<=eta$ and $F_a<=h_(z)(x)<=F_(b')$. Thus both centers recover $x$, and so does every center in their coordinate rectangle. Read the indicated table and send the first successful index, with a default on failure. Tables can be chosen by finitely many comparisons and padded by repetition. The decoder returns the center named by the index and reading. The maps are jointly Borel.

For the strong test every seed works everywhere. For the weak test, if $u=v$ the table contains $j$ by the singleton requirement. If $u<v$, at most finitely many seeds yield an occupied reading at this $x$. A uniform seed therefore succeeds with probability one at each point. For each prior, integration gives an individual seed with a Borel good set of full measure. Conversely the worst prior condition includes volume, and any finite uniform seed law at risk zero requires every seed to work everywhere. This proves all assertions. #done


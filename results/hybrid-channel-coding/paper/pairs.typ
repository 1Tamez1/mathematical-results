#import "style.typ": *

== A pairwise criterion on a continuum <sec-pairs>

#title[Exact reformulation][When is a Borel rule automatic?]
#emph[Suppose the signal $f$, the tag $b$ and the required good set $G$ are Borel. A Borel receiver exists, at the exact parameters, if and only if for every $x,x' in G$,
$ b(x)=b(x'), quad norm(f(x)-f(x'))_infinity<=2 delta quad ==> quad norm(x-x')_infinity<=2 epsilon. $
Thus on a Borel domain the finite criterion of §9.3 passes to the continuum, even though a projection of the set of failures might be non-Borel. Here $G$ may be a proper subset of the cube. It need not be compact or dense.
]

#lead[Proof]
Necessity uses the midpoint of the two signals and includes equality. For sufficiency consider the Borel space of pairs $(x,y)$ with $x in G$ and $norm(y-f(x))_infinity<=delta$. The observation is $z=(b(x),y)$. For each coordinate $i$ and rational $t$, form the two sets of observations with a possible input satisfying, respectively,
$ x_i-epsilon>t quad "or" quad x_i+epsilon<t. $
These sets are analytic as Borel images. They are disjoint by the pairwise condition. By Lusin separation choose a Borel set $B_(i t)$ containing the first and disjoint from the second. Return in coordinate $i$ the supremum over $t in QQ$ of
$ ind_(B_(i t))(z) min{1,max{0,t}}. $
This is a countable supremum of Borel functions bounded between zero and one. For a possible input $x$ every term is at most $x_i+epsilon$, and all rationals below $x_i-epsilon$ contribute their clipped values. Density gives the other inequality including its endpoint. The answer is defined even on impossible observations. #done

The proof only used a standard Borel space of cases, a Borel observation and a Borel target in $X_r$. For a seed $theta$ suppose the receiver learns $v(theta)$ for some fixed Borel map into a standard Borel space. Use §9.1 on the actual failures to obtain a Borel set $V$ of required pairs $(theta,x)$ whose complement has seed measure at most $p$ at each $x$. Apply the criterion to cases $(theta,x) in V$, with noiseless observation $(v(theta),b_(theta)(x))$, signal $f_(theta)(x)$ and target $x$. The test now compares any two of these pairs with the same noiseless observation. This is necessary and sufficient for existence of such a scheme. In the converse direction the single Borel receiver composed with $v$ is jointly Borel. With $v$ the identity we test only within each seed. With $v$ constant we must compare across different seeds as well.

#lead[Choosing the message instead]
Fix a Borel receiver. If each $x in G$ admits at least one successful tag, there is a Borel choice on the whole input, successful throughout $G$. Indeed, regard a uniform element of $[M]$ as a trial tag. At each required point its actual failure probability is at most $(M-1)/M$. The relation of failure restricted to $G$ is analytic, witnessed by a noise vector. The product certificate of §9.1 enlarges it to a Borel set with the same bound on each section. Thus at least one tag remains outside the enlarged set. Taking the least such tag is Borel. This and the preceding proof show that if at least one of the tag rule and receiver is Borel, both can be made Borel without changing $f,G,M,epsilon,delta$.

In particular, suppose the analog map and receiver are fixed before the prior, but the tag can change afterwards. A point mass shows that each point admits a successful tag whenever $p<1$. The preceding selection gives an all-points design with exactly the same signal, receiver and alphabet. Conversely an all-points design meets every prior. Randomness confined to the choice of tag gives the same conclusion since each point must have some successful realization.

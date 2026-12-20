#import "style.typ": *

#pagebreak(weak:true)
== Specified random bits and unequal seed weights <sec-fair>

A uniform draw from $P$ possibilities has entropy $log_2 P$. An exact draw from a fixed number $b$ of fair bits would require $P$ to divide $2^b$, since each choice must have the same number of preimages. We can meet the risk constraint directly without requiring this divisibility.

#title[Proposition][A bound on the largest seed probability]
#emph[Set $H=max_(0<=j<=k) binom(r,j)$, with coefficients zero for $j>r$. For any prescribed standard Borel probability law $rho$ on seeds, the following implications hold with the parameters of #see(1).
]

+ If some singleton has mass strictly greater than $p$, the public and hidden minima both equal $M_all$ exactly.
+ If every singleton has mass at most $p/H$, both minima have order $M_p$. The constants depend only on $r,k$. At $delta>0$ the upper bound is at most a dimensional multiple of $M_G$, even with a hidden seed.

Consequently, if $p>0$, any given number $b$ of independent fair bits with
$ b>=ceil(log_(2)(H/p)) $
suffices for the optimal order. Whenever $M<M_all$, one necessarily has $b>=ceil(log_(2)(1/p))$. The difference of the two bit bounds is at most $ceil(log_2 H)<=r$. In terms of min-entropy, the sufficient threshold for a given discrete law is within $log_2 H$ of the necessary threshold in the same regime. At $p=0$ every finite bit budget gives exactly $M_all$.

#lead[Proof]
A seed heavier than $p$ must work at every input. Conversely a deterministic scheme may ignore the seed. For the other implication the lower bound follows by selecting a seed for each prior as in §9.1. Suppose first that $p>0$.

Use the construction of §9.8 at risk $p/2$. Halving the risk multiplies each exposure factor $max{1,1/(L p^(1/j))}$ by at most $2^(1/j)$. Thus each offer grows by at most $2^k$. This bound is preserved under the minimum with projection and the maximum with the unchanged volume and unit terms. The other price branches are unchanged. More generally, replacing $p$ by $q>0$ with $p<=c q$, $c>=1$, increases the price by a factor at most $c^k$.

The deterministic branches need no random input. Each remaining branch uses
$ C=binom(r,j)<=H, quad P=ceil(2 C/p), quad 1<=j<=min{k,r}. $
In the noiseless scalar construction take $j=1$, so $C=r$. At each input at most $C$ seeds fail, since the number is integral and $P p/2<C+1$. The same bound holds for the number of flagged seeds in the polynomial program. It suffices to assign the supplied seed space to these $P$ indices by a single measurable function with each preimage of mass at most $a=p/C$.

#lead[Borel assignment]
Every singleton has mass at most $a$ and $1/P<=a/2$. By the countable-cover argument in §9.6 there is a finite Borel partition into cells of mass at most $a$. Place each cell heavier than $a/2$ in its own bin. There are at most $P$ such cells. Distribute the other cells one at a time into a bin of least assigned mass. Before any assignment some bin has mass at most $1/P$ because the total is at most one. After the assignment that bin has mass at most $a$. The checked version temporarily assigns unprocessed points arbitrary bin labels and chooses a bin of total mass at most $1/P$, which gives the same bound on previously assigned mass. At the end the union of any $C$ bins has mass at most $C a=p$. This assignment depends on the specified seed law and the design, independently of inputs and source priors. Precomposition preserves joint Borel measurability and leaves the common receiver untouched.

#pagebreak(weak:true)
#lead[Direct binary program]
Let $Q=2^b$. Read the bits as $i=sum_(t=0)^(b-1) z_t 2^t$, uniform on $lr({0,dots,Q-1})$. Send with index $i mod P$. For $Q<P$ this visits each used seed once, so at most $C<=p Q$ words fail at a given input. For $Q>=P$ each residue occurs at most $floor(Q/P)+1<=2Q/P$ times, and $2C/P<=p$. This argument works with every uniform integer source with $Q>=H/p$. In particular it works at equality even if the failure depends on the entire closed ball of possible readings. In the program of §5.7, evaluate the selector at $p/2$, then apply the remainder rule. The original seed count may be large, but no list of seeds is built. The selector and packet operations on rational arguments still agree exactly with their real counterparts. At positive noise the one-test comparison follows by applying the same lower bound on $M_G$ at the *original* risk $p$.

#lead[Zero risk]
With no atoms, an arbitrary supplied law suffices for the ray construction at $delta=0$, $k>=2$. Indeed, embed the seed space measurably and injectively in $[0,1/2]$ and use the image as the shift. A countable space embeds by enumeration. In the uncountable case use the Borel isomorphism theorem for standard Borel spaces. For fixed $x$, a wall on axis $i$ requires $n x_i+u$ integral, which happens for at most one such shift. Thus the whole failing section has at most $r$ points. In all other zero-risk cases the all-points design already has the required order. #done

#lead[Additional conclusion for §9.6]
For $k>=2$, $delta=0$ and $0<=p<1$, the same argument gives a single symbol with a hidden seed whenever every set of at most $r$ seed values has mass at most $p$. In particular, if *no* finite set has mass greater than $p$, the answer is one. Together with §9.6 this covers every prescribed standard Borel law for two or more noiseless coordinates. Under the hypotheses there on $A,m,N$, the exact criterion for attaining $M<=A N^m$ is that every set of at most $B$ seed values have mass at most $p$. If some finite set is heavier, apply the first-cardinality criterion there. Otherwise use this one-symbol code.

#lead[Why the risk adjustment matters]
Take $r=k=L=1$, $epsilon=1/4$, $delta=3/8$ and $p=1/2$. The all-points minimum is two by the equal-dimension criterion of #see(7) and the two-interval cover. With one message and six equiprobable seeds, send the constant 1 on seeds $0,1,2$ and the constant 0 on the others. A fixed receiver returns $3/4$ if the reading is at least $1/2$, and $1/4$ otherwise. No permitted error can move one output across the decision threshold. Every input succeeds for at least three seeds. At input zero the failing seeds are exactly $0,1,2$. Directly reducing three fair bits modulo six puts five words on those seeds, raising the risk to $5/8$. Running the selector at half the risk gives the guarantee proved above.


#lead[Computational check]
A separate test uses the actual program of §5.7 with $r=3$, $k=L=1$, $n=2^(28)$, $epsilon=1/n$, $delta=2^(-160)$, $p=1/2$. At the original risk the selected count is $P=6$ and the number of banks is $S=12$. Take the three coordinates
$ x_i=(7+(i+1/2)/S)/n, quad i=0,1,2. $
For each of the six labels the script computes the transmitted packet and the actual reconstruction at offsets $-delta,0,delta$. At least one of these readings violates the spatial tolerance for each of $0,1,2$. Hence the fair three-bit remainder scheme fails on at least the five words with integer values $0,1,2,6,7$.

In two other runs, at risks $3/8$ and $3/16$, the half-risk selector uses $P=16$ and $P=32$, respectively. With three bits in the first case and four in the second, the bound on flagged words is attained in both examples, namely three. The input in each case uses the corresponding $S=2P$. The experiment checks both endpoints of the noise interval on every unflagged word. These finite checks are separate from the proof for all real disturbances.

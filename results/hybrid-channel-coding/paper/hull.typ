#import "style.typ": *

#title[Proposition][A single Borel certificate before the prior]
#emph[In fact the very same randomized code has a Borel failure certificate on the product, chosen *before* the prior, with $rho(B_x)<=p$ for *every* $x$. This is stronger than the version chosen after fixing $mu$. It includes arbitrary standard Borel seeds. In particular with $P$ equally likely seeds one may give each deterministic member a Borel exceptional set so that every input belongs to at most $floor(p P)$ sets, with no change in any rule.
]

#lead[Proof]
We prove the measure statement for any analytic set $F subset.eq X times Y$ in standard Borel spaces and any finite Borel measure $rho$ on $Y$. Here the hypothesis is that each section of $F$ has outer measure at most $p$. Give the two spaces compatible Polish metrics. Fix $q>p$. Call a set small if it admits a Borel superset all of whose sections have measure at most $q$. An increasing countable union of small sets $A_n$ is small. Given witnessing sets $B_n$, replace each by $inter.big_(j>=n) B_j$, which still contains $A_n$. Now take the increasing union and use continuity from below on each section.

If this covering property fails for $F$, then $F=g(NN^NN)$ with $g$ continuous. Impose, one at a time, finite upper bounds $v_i$ on successive coordinates of the argument of $g$. They can be chosen so that the images
$ A_n=g lr({w : w_i<=v_i " for " i<n}) $
are never small. Indeed the images obtained by varying the next bound increase to the preceding image. The closed sets $K_n=overline(A_n)$ decrease and for each $n$ some $x_n$ satisfies $rho((K_n)_(x_n))>q$.

Every sequence $z_n in K_n$ has a subsequence converging to a point of $F$. Approximate $z_n$ within $1/(n+1)$ by $g(w_n)$ with the first $n$ bounds. Truncate each $w_n$ coordinatewise at $v$. These truncated sequences lie in a product of finite sets, hence have a converging subsequence. On every fixed coordinate the original sequences eventually agree with the truncated ones. Continuity gives the claim. Applied to constant sequences this also shows $inter.big_n K_n subset.eq F$.

Choose $z_n in K_n$ with first coordinate $x_n$ and pass to such a subsequence, so $x_(n_j)->x$. The set of $y$ lying in infinitely many $(K_(n_j))_(x_(n_j))$ has measure at least $q$, by continuity from above for the unions of tails. For every such $y$, closedness and nesting put $(x,y)$ in every $K_n$, hence in $F$. This contradicts the section bound. Thus $F$ is small for every $q>p$. Intersect the Borel supersets for $q=p+1/n$, $n>=1$, to reach the original bound simultaneously in all sections. #done



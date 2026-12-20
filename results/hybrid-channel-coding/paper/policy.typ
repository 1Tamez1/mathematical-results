#import "style.typ": *

== Choosing a seed measurably in the prior <sec-policy>

At the orders of Theorem 1 the choice of a deterministic code for each prior can itself be made Borel. This is stronger than the quantifiers of Theorem 1. It also distinguishes a *rule* fixed for all priors from a *signal* fixed for all priors, the condition in §9.10.

#lead[Statement]
Write $X$ for the input cube, $Y$ for a standard Borel seed space and $rho$ for its law. Suppose the original jointly Borel strategy has actual failure probability at most $p$ at each input. There is a Borel map $g$ from probability laws on $X$ to $Y$ and a Borel set $G$ of pairs $(mu,x)$ such that $mu(G_mu)>=1-p$ for every $mu$. On all of $G_mu$ the original code with seed $g(mu)$ passes every allowed disturbance. The signal, tag and decoder obtained this way are jointly Borel in the law and their usual arguments. All sizes, Lipschitz bounds and closed tolerances are unchanged.

#lead[Choosing from a positive section]
Here is the measure uniformization argument needed below. For comparison see #link("https://pma.caltech.edu/documents/5965/03.pdf#page=1")[Kechris and Wolman, Theorem 1.1], for Polish spaces. We allow any measurable parameter space $T$. Choose a complete separable metric on $Y$ giving its Borel structure. If a product-measurable relation $S subset.eq T times Y$ has $rho(S_t)>0$ for every $t$, we will select a member of $S_t$ measurably.

First, for every $eta>0$ there is a measurable $F subset.eq S$ with closed sections and
$ rho(S_t without F_t) <= eta quad "for every" t. $
Indeed this approximation holds for measurable rectangles by inner regularity in $Y$. It is preserved by countable intersections by allocating summable errors of total at most $eta$. For a countable union, approximate the terms with total error at most $eta/2$. The new union need not have closed sections. For each $t$, use the first finite prefix of this union whose omitted part has measure below $eta/2$. It exists by continuity of measure, and this integer is measurable by integration of section indicators. The resulting relation is a measurable union over prefix lengths, with each section a finite union of closed sets. This proves closure under countable unions. Complements of rectangles are unions of two rectangles. Thus the sets for which both the set and its complement admit the approximation form a $sigma$-algebra containing the rectangles.

Use errors $2^(-n)$ and at each $t$ keep the first approximation with positive section measure. This again gives a measurable relation with closed sections. Fix a countable dense sequence. At step $n$ take the first center in the sequence whose open ball of radius $2^(-n)$ meets the retained section in positive measure. At step $n+1$ require also distance at most $2 dot 2^(-n)$ from the previous center. A countable cover by the smaller balls captures positive measure from the previous intersection in at least one ball, so the distance condition is possible. All tests are measurable. The centers are Cauchy, and their limit is measurable and lies in the retained section by closedness. This proves the selection assertion.

#lead[The cost to select]
Use the single Borel failure cover $B subset.eq X times Y$ from §9.1, with $rho(B_x)<=p$ for every $x$. Give the space of laws its evaluation $sigma$-algebra. Then
$ c(mu,theta)=mu(B^theta)=(mu times delta_theta)(B), quad
 a(mu)=integral c(mu,theta) dif rho(theta)=integral rho(B_x) dif mu(x) <= p. $
Here $delta_theta$ is unit mass at $theta$. The cost is jointly measurable, first for rectangles and hence for all Borel $B$ by a monotone class argument. The equality of the two means is Fubini's theorem. For each $mu$, the section $lr({theta : c(mu,theta)<=a(mu)})$ has positive measure. Otherwise the integrand would exceed its mean almost surely. Select $g(mu)$ from this section and take $G=lr({(mu,x) : (x,g(mu)) in.not B})$. This gives the asserted bound with no slack, including when $p=0$.

Finally each evaluation on a closed set is Borel for weak convergence, by integrating bounded continuous approximations to its indicator and passing to the limit. The closed sets generate the Borel sets and are closed under finite intersections. The probability identities for complements and disjoint unions therefore give the claim for every evaluation. This also proves the joint Borel assertions for the corresponding product topologies.

Applying the result to §9.8 gives the order of $M_p$ even with a common decoder and an encoder depending measurably on the prior. Conversely these codes give an admissible code for each prior separately. The same positive-noise test of Theorem 10 still applies. #done

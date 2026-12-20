#import "style.typ": *
= A finite law and the price of shared randomness <sec-public>

We distinguish two public models. In both, a common seed $theta$ is independent of the input and known at both ends. Conditioned on it, the rules are a deterministic code as in #see(1). The adversary can see the seed and the input. Require
#eq(38,[$ forall x in X_r, quad
  Pr_theta lr([exists w, norm(w)_infinity<=delta " and (1) fails for that " w])<=p. $])
In particular this probability is taken *after* forming the union over all perturbations. Let $M_"pub"$ be the least size for a uniform seed on a finite set and $M_"lot"$ the least for an arbitrary law on a standard Borel space with jointly Borel rules. Conditioning fixes a single signal map for all messages. Repeated codes at different seed indices are allowed.

== From actual failure to a Borel certificate <sec-joint>

For any prior $mu$ and seed law $rho$, let $F$ be the set of failing input-seed pairs in #seeq(38). This set is the projection onto $(x,theta)$ of a Borel set of triples $(x,theta,y)$, specified by
$ x in X_r, quad norm(y-f_(theta)(x))_infinity<=delta, quad
    norm(G_(theta)(a_(theta)(x),y)-x)_infinity>epsilon. $
The set and each section at fixed input are measurable in the respective completions. We recall the measure argument to make the treatment of the adversary explicit.

Give a standard Borel target a compatible Polish topology. The descriptive-set-theoretic fact used here is that a Borel image of a standard Borel space is analytic, hence either empty or the continuous image of Baire space $NN^NN$. For such a map $g$ and each finite prefix $s$, let $A_s$ be the image of the corresponding cylinder. Take a Borel superset $B_s$ with the same outer measure for a fixed finite Borel measure. Such an envelope is obtained by intersecting countably many Borel supersets of measures approaching the infimum. For any Borel superset $D$ of $A_s$, the difference $B_s without D$ is null, by intersecting with $D$. Apply this to $overline(A_s)$ and to the union of the envelopes of its children. There are countably many prefixes. Off one null set, every point in $B_s$ is in $overline(A_s)$ and belongs to a child's envelope. From a point in the root envelope follow children to an infinite branch $w$. The point lies in the closures of the images of every cylinder along $w$, so equals $g(w)$ by continuity and separation. This proves measurability in the completion. The same proof applies to the projected sections.

Choose a Borel superset $B$ of $F$ equal to it almost everywhere under $mu times rho$. For $mu$-almost every $x$ their seed sections agree $rho$-almost everywhere by Fubini applied to a Borel null cover of the difference. Thus
$ integral rho(B_x) dif mu(x) <= p, quad
   integral mu(B^theta) dif rho(theta) <= p. $
Some $theta$ has $mu(B^theta)<=p$. Its entire Borel complement is good in the input cube, since $B$ contains *every* failing pair. It follows that $M_p<=M_"lot"<=M_"pub"$. With Borel certificates given in advance the same proof starts with $B$ directly. This proof fixes one prior. Section 9.11 of the full edition gives a measurable choice for all priors at once.

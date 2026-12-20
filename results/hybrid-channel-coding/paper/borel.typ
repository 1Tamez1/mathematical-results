#import "style.typ": *

== When is the actual failure set Borel? <sec-borel>

For a fixed code let $E$ contain exactly the inputs at which *some* allowed perturbation causes an error greater than $epsilon$. For every prior, $E$ is measurable in the completion by §9.1. Its outer probability is exactly the least probability of a Borel exceptional set for this same code. Indeed every such set contains $E$, and a Borel envelope attains the infimum. There is a sharp limit on when one can always use $E$ itself.

#title[Proposition][The role of the closed noise boundary]
#emph[Let $0<epsilon<1$, $L>=1$ and $delta>=0$. For any fixed alphabet size $M>=1$, every deterministic code has a Borel failure set if and only if $r=0$, $delta=0$ or $k<=2$. In the remaining case, for *each* prior there is even a code with $ceil(1/(2 epsilon))^r$ tags whose failure set is non-Borel and covered by a Borel null set.
]

#lead[Proof]
The cases of a singleton input and a single possible reading are immediate. For $delta>0$ we first show that for $k<=2$ and Borel $S subset.eq RR^k$ the set
$ S+[-delta,delta]^k = lr({u: exists y in S, norm(y-u)_infinity<=delta}) $
is Borel. In one dimension this holds for *arbitrary* $S$. Group the closed intervals by a rational lying in the interior, allowing an interval to occur in many groups. Each group has interval union, since all its members share a point. The countable union is Borel.

In two dimensions a witness $y$ can be a corner of the square about $u$. This gives four Borel tests. Otherwise for some coordinate $i$ there are rationals $a,b$ with
$ u_i-delta<a<y_i<b<u_i+delta. $
For each fixed $a,b,i$, retain the two outer inequalities and test whether the other coordinate $u_j$ is in the closed interval enlargement of the projection of $S inter lr({a<y_i<b})$ on axis $j$. This test is Borel by the one-dimensional argument, regardless of that projection's complexity. These countably many tests are exact. Dimension zero is trivial.

Now fix a tag $t$, an output index $i$ and a rational $h$. Intersect the tag class with $x_i+epsilon<h$ and require $f(x)$ to belong to the enlargement of $lr({y:G_(i)(t,y)>h})$. The union over these choices is the set of upward errors. The downward errors have the same description with signs changed. Strict error and closed noise enter at different steps.

For the converse put $W=NN^NN$. Give each member of a countable open basis of $W^2$ a distinct integer index $n>=0$. For $c in W$ form $C_c$ by deleting each basic open set with $c_n!=0$. Every closed set arises this way. The relation
$ D=lr({(c,w) : (c,w) in C_c}) $
is closed because a deletion is an open condition. Its first projection $A$ cannot be Borel. Otherwise $W without A$ is a projection of a closed set $C_c$, by taking the graph, in reverse order, of a continuous map from $W$ onto the complement, or the empty set. This gives $c in A$ exactly when $c in W without A$.

Transfer $D$ by Borel isomorphisms from $W$ to the nondegenerate intervals $I=[0,(1-epsilon)/2]$ and $J=[0,delta]$. Such isomorphisms exist by the isomorphism theorem for uncountable standard Borel spaces. We obtain a Borel set $T subset.eq I times J$ with non-Borel first projection $H$. Write $u=x_1$, $v=x_2$ if present and $v=0$ otherwise. Use the 1-Lipschitz signal
$ f(x)=(u/2,1-(u+v)/2,0,...,0). $
Send the ordinary midpoint bins of #see(2), which alone recover to tolerance. Replace the reconstruction by the all-ones vector precisely on the Borel test
$ y_1+y_2=1+2 delta, quad (2(y_1-delta),y_3) in T. $
The equality forces $v=0$ and both first perturbations to equal $+delta$. Hence $u in H$. Conversely, if $v=0$ and $u in H$, choose $y_3$ witnessing membership, and both first perturbations at the upper endpoint. The replacement causes strict error since $1-u>= (1+epsilon)/2>epsilon$. Thus $E=lr({x:v=0,u in H})$. Restriction to the first axis recovers $H$, so $E$ is non-Borel. For $r>=2$ it lies on a volume-null face.

Two variations give the full assertions. To prescribe any positive alphabet size, shrink $I$ to the interval with right endpoint $min(epsilon,(1-epsilon)/2)$. Use a constant tag, decode by zero, and retain the replacement test. On the first axis restricted to the new $I$, zero is always good. The same calculation gives the non-Borel section $H$, irrespective of errors elsewhere.

To get a null exception for a given prior, return to midpoint bins. Embed $W times W$ by a Borel isomorphism into $I$. The images of $lr({z}) times W$, for $z in W$, are uncountably many pairwise disjoint Borel sets. At most countably many have positive mass under the first marginal. Choose one of zero mass and use the Borel copy of $W$ there in place of the first isomorphism when forming $T$. Then $H$ is still non-Borel and is contained in the chosen null set. Its Borel cover lifts to the required exceptional set, also when $r=1$. #done

#lead[Public seeds]
Suppose $r,k>=1$ and $delta>0$. For a nonempty standard Borel seed space $Y$, *all* jointly Borel strategies have Borel sets of failing seeds at each input exactly when $Y$ is countable. They all have Borel failure sets on the whole product exactly when also $k<=2$. For countable $Y$, use countable unions of deterministic sections times singletons, and consider constant families for necessity. If $r=0$, $k=0$ or $delta=0$, both measurability statements always hold.

Indeed, identify an uncountable $Y$ with $RR$ by a Borel isomorphism. Use the same $T$, with its first projection inside a Borel null set for the given seed law. Use the zero signal and the midpoint tags. At seed $theta$ replace the reconstruction by all ones if $(theta,y_1) in T$. At input zero the failing seeds are exactly $H$. At any input they belong to the same Borel null set. For fixed seed, either the replacement is impossible or all inputs can trigger it, so each deterministic failure set is Borel. The whole product cannot be Borel, by the section at zero. This also explains why completion appears in §9.1 even with one noisy coordinate.

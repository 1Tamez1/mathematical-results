#import "style.typ": *
= Piecewise affine queries and exact side information <sec-rank>

Let $P subset.eq RR^d$ be a nonempty compact convex set. Both parties know the exact value $S x$ of a fixed linear map into $RR^b$. The target of reconstruction is $v(x) in RR^a$, and the decoder now receives the tag, $S x$ and the noisy signal. The analog map must be $L$-Lipschitz on $P$ in the original metric. All other rules and both orders of quantification are those of #see(1). Suppose $v$ is continuous and given by $v(x)=V_i x+b_i$ on a finite closed cover $P_i$ of $P$.

Put $T=spanop(P-P)$ and $W=T inter ker S$. A piece is *full* if it contains a ball of positive radius relative to the affine span of $P$. Define
#eq(46,[$ r=max_(i " full") dim V_(i)(W). $])

#title[Theorem 8][Rank on the unobserved directions]
#emph[The all-points and worst-prior sizes have the orders in Theorem 1 with source dimension $r$. Constants may depend on the fixed problem and $k$. A single prior, uniform in affine parameters on a cube in a fixed side fiber, proves the worst-prior lower bounds for every $k,L,epsilon,delta,p$. At $r=0$ the side value alone determines the query. At $delta=0$, a single message suffices whenever $k>=2$, or when $k>=1$ and $p>0$.
]

== Full pieces and regularity

The full pieces cover $P$. To see this at $x in P$, take the open neighborhood obtained by avoiding every closed piece missing $x$. Its intersection with $P$ contains a relative ball. Indeed $P$ contains a simplex spanning its affine hull, hence a relative ball, and moving a sufficiently small positive fraction of the way from $x$ toward that ball preserves a scaled ball in the neighborhood by convexity. A finite closed cover of a relative ball has a member containing a relative ball. Otherwise successively shrink to a smaller positive-radius ball disjoint from each closed member, an impossibility. The member so obtained must contain $x$. It follows that we can keep just the full pieces. This argument includes a polyhedral subdivision with all its ties. On a full piece different affine descriptions agree on its ball and thus have identical linear parts on $T$.

The function $v$ is Lipschitz. For $x,y in P$ put $d_0=norm(x-y)_infinity$. On their segment the continuous distance from $v(x)$ to $v(z)$ takes every value from zero to $norm(v(x)-v(y))_infinity$. For each piece $i$, these distances for $z in P_i$ on the segment lie in the interval centered at $norm(v(x)-(V_i x+b_i))_infinity$ of radius $norm(V_i) d_0$. Here and below matrix norms are the induced operator norms. Summing interval lengths proves a Lipschitz bound $2 sum_i norm(V_i)$. This does not require the intersections of the pieces with the segment to be intervals.

== A common chart

Choose one linear map $A:RR^a->RR^r$ injective on each $U_i=V_(i)(W)$. For clarity, the map only has to be injective separately on each subspace. At each step choose a row functional nonzero on every current nonzero subspace. One can avoid the finitely many proper hyperplanes of functionals annihilating one chosen nonzero vector per subspace. Over the reals their union has measure zero. Intersect each subspace with the row kernel. Every positive dimension drops by one. After $r$ rows all the remaining spaces are zero, as required.

Translate and rescale $A v$ by a fixed positive scalar to give a map $y:P->X_r$ with Lipschitz constant at most one. For instance subtract coordinate minima, then divide by one plus the maximum of the coordinate ranges and a Lipschitz bound. These choices do not vary with the piece. On piece $i$, a difference $z in T$ with $S z=0$ and $A V_i z=0$ has $V_i z=0$. Consequently the linear map $V_i$ on $T$ factors through $z mapsto (S z,A V_i z)$. The induced linear map on the image is well defined by this kernel inclusion. Extend it to the full product by a basis extension, undo the translation and scaling, and restore the offsets using any point of the piece. Thus for finitely many affine maps $H_i$ and a common $C>=1$ we have
#eq(47,[$ norm(v(x)-H_(i)(S x,z))_infinity<= C norm(y(x)-z)_infinity
    quad (x in P_i, z in RR^r). $])

Use the cube code on $y$ at accuracy $epsilon/C$. Send its tag and the first containing piece in a fixed ordering. The piece index is Borel by closedness. The signal is the one cube signal composed with $y$, so the sensitivity and the closed noise radius are unchanged. Apply #seeq(47) to the cube reconstruction. Given a prior, choose the cube code for its pushforward under $y$, and take the preimage of the Borel exceptional set. This works also for an all-points guarantee. Ambient Borel extensions off a closed domain can be made with a constant default.

== A hard cube with fixed side value

Choose a maximizing piece $i$ and a closed relative ball in it with center $x_0$ and radius $rho>0$. Lift a basis of $V_(i)(W)$ through $V_i$ to obtain $J:RR^r->W$ and $H:RR^a->RR^r$ with $H V_i J=I_r$. Define
#eq(48,[$ t=(min{1,rho})/(1+norm(J)), quad
    phi(u)=x_0+t J u, quad B(z)=t^(-1) H(z-v(x_0)). $])
The image of $X_r$ lies in the ball, since $norm(u)_infinity<=1$. The map $phi$ is nonexpanding, $S phi(u)=S x_0$, and $B(v(phi(u)))=u$. With $J_0=max{1,norm(H)/t}$, any code restricted along $phi$, followed by $B$ and clipping to $X_r$, is a cube code at accuracy $min{1,J_0 epsilon}$. This includes every perturbation of the original radius. Apply it to the fixed pushforward of uniform measure under $phi$ for the worst-prior lower bound, or use every point of the slice in the all-points problem.

To compare the resolutions, each relevant price $F(N)$ satisfies
#eq(49,[$ F(x)<=c^r F(y) quad "when " 1<=x<=c y, quad y,c>=1. $])
Indeed after replacing $N^(r-k)$ by one when $k>r$ under the outer maximum, all powers of $N$ have exponents between zero and $r$, with nonnegative coefficients independent of $N$. The estimate is preserved by finite minima and maxima. This includes the special zero-noise prices. The chart costs at most a factor $C^r$ times the number of pieces and the slice at most $J_0^r$. This proves both orders, including scales where $J_0 epsilon>=1$.

At $r=0$ the chart takes only one value. On each side fiber the finitely many expressions #seeq(47) therefore give only finitely many values of $v$. The fiber is convex, hence connected, and $v$ is continuous, so its value is constant there. It induces a continuous function on the side image. For each closed set in the value space its preimage under the induced function is the side image of a compact set. Extend by zero off the compact side image. This gives a Borel side-only decoder, with exact recovery on $P$.

For the exact one-symbol assertion at zero noise, use one nonexpanding, invertibly rescaled copy of the *ambient* input in $X_d$. Decode it to sufficiently small accuracy by #see(7), undo the scaling and apply a Lipschitz extension of $v$ to $RR^d$. Such an extension is obtained coordinatewise by the supremum-of-cones formula with the Lipschitz bound above and without truncation. These two fixed operations multiply errors by a bounded factor. Thus no piece label is needed. #done

#lead[Finite tests and public seeds] At $delta>0$ the test grid of #seeq(4) at accuracy $min{1,J_0 epsilon}$ pushed forward by $phi$ is uniform on distinct sites in a single fiber. Its passing size has the same order as the problem's worst-prior size. Indeed restrict along #seeq(48) to obtain the grid lower bound, then use #seeq(49) and the upper family from #seeq(47) at the smaller cube tolerance. This gives a replacement family with $p P_"seeds"$ bounded by a fixed constant and a fixed-factor increase in alphabet, at unchanged problem tolerances. The certificates pull back by the chart. For arbitrary standard Borel seeds, compose the jointly Borel cube rules with the fixed feature and piece index. The signal has a joint Borel extension using clipping of the feature. Conversely the side value and query are Borel on the closed domain. Failure is the projection of the Borel relation where the reading is within the noise radius and the query error exceeds tolerance. The argument of #see(9) selects a seed for the hard prior. This proves the public order, also for zero noise. The ambient one-message construction uses no piece label and carries over with the same seed. These are sample bounds on the achievable alphabet. A given passing encoder can behave quite differently between samples.

== Why the rank is intrinsic

One can start with the whole finite closed subdivision, including lower-dimensional seams. Continuity of a function given consistently by affine formulas follows here as well. The inverse image in $P$ of a closed set is a finite union of intersections of closed pieces with closed affine preimages. The preceding full-piece argument therefore supplies precisely the data used in #seeq(46).

The rank in #seeq(46) is both the *smallest* possible dimension of a nonexpanding chart as in #seeq(47) with a finite Borel label and the *largest* dimension of a recoverable cube in a single side fiber. The chart and the slice are allowed to be nonlinear. More precisely, for a chart of dimension $ell$ allow any Borel labels in $[B]$ and Borel decoder functions satisfying #seeq(47) with $C>0$. For a slice of dimension $h$ require a nonexpanding map $phi:X_h -> P$ with constant side and a Borel rule $H$ and $J>0$ such that
$ norm(u-H(z))_infinity <= J norm(v(phi(u))-z)_infinity quad (u in X_h, z in RR^a). $

To compare any such pair, take a positive integer $n$ and use the exact digital codes of #see(2) on the feature cube at error $1/(2 J n C)$. Send the label as well. By #seeq(47) this costs query error at most $1/(2 J n)$. Now restrict along the slice, use the fixed side and apply $H$. This is an all-points digital code on $X_h$ at error $1/(2n)$. The exact packing bound of #see(2) gives
$ n^h<=B ceil(J C n)^ell <= B ceil(J C)^ell n^ell. $
Choosing $n=B ceil(J C)^ell+1$ rules out $h>ell$. Our two constructions attain $ell=h=r$. In particular two subdivisions of the same query give identical ranks. Rank zero is equivalent to exact side-only recovery by a Borel rule continuous on the side image. For the converse direction such a rule gives a zero-dimensional chart with one label.

== Scalar channels with a modulus

There is a simultaneous form of Theorems 7 and 8. Require $abs(f(x)-f(y))<=omega(min{1,norm(x-y)_infinity})$. At positive rank, the scalar all-points and worst-prior prices in #see(10) apply with $r$ given by #seeq(46). The fixed side-fiber law and constants can be chosen before $omega$. At rank zero exact side-only recovery still works.

Both #seeq(47) and #seeq(48) use nonexpanding maps into their respective signal domains. Composition preserves the modulus, including for distances exceeding one since the scalar range has diameter one. It remains to compare the accuracy scales in #seeq(42). For $0<=x,y<=1$, $c>=1$, $y<=c x$, monotonicity and the decreasing chord slopes give $omega(y)<=c omega(x)$, also at $x=0$. Hence if $0<a,b<=1$ and $b<=c a$, then at $delta>0$
$ delta/(max{delta,omega(p a)}) <= c dot delta/(max{delta,omega(p b)}). $
Multiplying by $a^(-(r-1))$ costs at most $c^r$ compared with the term at $b$. Thus #seeq(49) holds for the entire price, including its power or constant branches at zero noise. The same proof by chart and slice applies. For $delta=0$, if $p>0$ or the slope at zero is infinite, the ambient chart again avoids any label overhead and gives exactly one symbol in the worst-prior problem.

== Clipped linear probabilities

Let $q_(i)(x)$ be finitely many linear scores, for instance probabilities of specified conjunctions under a finite table of rows with weights $x$. A conjunction score sums exactly the weights of the rows satisfying it. With floor $c$ consider $v_(i)(x)=max{0,q_(i)(x)-c}$. For any subset $I$ use $Q_I$ for the matrix of the corresponding rows. Then
#eq(50,[$ r=max_(x in P) rank(Q_(I(x))|_W), quad I(x)=lr({i:q_(i)(x)>c}). $])
Equivalently maximize over all row sets simultaneously strictly above the floor somewhere in $P$.

#lead[Proof] For each $I$ take the closed region where $q_i>=c$ for $i in I$ and $q_i<=c$ otherwise. On this region use the affine formula keeping the rows in $I$ and inserting zeros elsewhere. Full regions cover $P$ by the previous argument. Given a point, take a full region $I$ containing it. The strictly active rows form a subset of $I$, so their rank on $W$ cannot be larger. Conversely take a full region realizing the maximum in #seeq(46) and the center of a relative ball in it. For each retained row tied at $c$ there, the two opposite directions along every $z in T$ stay in the region for small steps. The linear part of this row must vanish on $T$. Dropping it leaves the rank unchanged. This proves #seeq(50) with the strict inequality as written. #done

Suppose $t>c$ and the estimate $z$ has maximum error at most $epsilon$. Certify options with $z_i>=t-c+epsilon$. Each certified option satisfies $q_i>=t$, and every option with $q_i>=t+2 epsilon$ is certified, including equality. If a stricter option exists, selecting a least-cost certified option for any fixed bills gives cost no larger than the optimum at $t+2 epsilon$. Break ties by a fixed ordering, and allow a default when nothing is certified. The finite comparison rule is Borel. At a good point this conclusion holds for every admissible reading.

For $0<=c<t<=1$ the same estimate $t-c$ is compatible with $q=t$ and with $q=max{c,t-epsilon}<t$. Thus a positive numerical tolerance alone need not settle an exact comparison. Bounds for recovering the full vector do not automatically bound the cost of a single threshold decision. The channel error $delta$ has no role as a probability of review failure.


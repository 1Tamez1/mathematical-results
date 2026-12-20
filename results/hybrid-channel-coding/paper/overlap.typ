#import "style.typ": *
= Multiscale cubical overlap <sec-overlap>

Let $X$ be the cubical complex on $lr({0,dots,q-1})^r$, $q>=1$. Its elementary faces have unit intervals on some axes and single integer coordinates on the others. Let $Y$ be the unit cubical lattice on $ZZ^k$. Work over $F2$, with finite chains. The boundary of an elementary face is the sum of its facets. The augmentation of a chain is the sum of its vertex coefficients. We consider graded chain maps $F:C_*(X)->C_*(Y)$ preserving augmentation. Write $F^sigma$ for the cochain extracting the coefficient of a target face $sigma$.

For an $h$-cochain $alpha$ on $X$ and a set $I$ of $h$ axes, choose independent uniform grid coordinates, two on each axis in $I$ and one on each other axis. Let $Q_I$ be the product of the corresponding intervals and vertices, regarded as a chain of elementary faces. A collapsed active interval gives zero. Define
#eq(8,[$ abs(alpha)_h = sum_(abs(I)=h) Pr[alpha(Q_I)=1]. $])
This sums over orientations without normalization. Evaluation is by parity, so a box hitting the support can still have value zero. Subadditivity follows because an odd sum contains a nonzero summand. This is a norm on cochains of the given degree. Indeed every elementary face has positive probability of being sampled on its own orientation, by choosing each active pair to be its two adjacent endpoints. Thus zero norm implies vanishing on every such face.

#title[Theorem 3][A separate mesh at each degree]
#emph[Suppose the image support is contained in an axis-parallel cube of real side $T>=1$. For $h=dim sigma$, suppose
$ abs(F^sigma)_h <= g_h + b_sigma, quad sum_(dim sigma=h) b_sigma <= D_h, $
with nonnegative bounds. The latter inequality may be imposed on every finite subsum. The cube bounding the image is in the maximum metric. For positive integer meshes with $R_0=1$, $R_i divides R_(i+1)$ and $R_(k+1)=R_k$, let $t=floor(T)$ and $cal(H)_k=(2k+1)^k (k+2)^2$. Then
#eq(9,[$ 1 <= cal(H)_k lr(( sum_(h=0)^k g_h R_(h+1)^(k-h) + D_0 +
    sum_(1<=h<=k, R_h<=t) D_h/R_h^h )). $])
This includes dyadic meshes. Enlarging the cutoff to $4k T$ gives the stated inequality. Dropping the cutoff gives an inequality for every finite image support.
]

== From boxes to ordered tuples

We also need #seeq(9) for a different source complex. Take a nonempty finite set $V$ and use *all ordered tuples* of $h+1$ elements as the $h$-cells, including repetitions. The boundary deletes one entry in every possible position and adds. Deleting any two positions in either order gives zero in the square. For a cochain $c$ use its mass $mu_(h)(c)$, the probability of value one on independent uniform entries. Both subadditivity and
$ mu_(h+1)(d c) <= (h+2) mu_(h)(c) $
follow by a union bound, where $d$ is coboundary. If $d c=0$ and $h>0$, set $b_(z)(v_0,dots,v_(h-1))=c(z,v_0,dots,v_(h-1))$. Expanding $d c$ on the tuple with $z$ prepended gives $d b_z=c$. The mean mass of $b_z$ over $z$ is exactly $mu_(h)(c)$, so there is a filling of no greater mass. A closed vertex cochain is constant, by testing pairs.

Here is the precise relation to #seeq(8). Take $V$ to be the vertices of $X$. Contract $X$ to a vertex $z$ by the operator $K_z$ which sweeps one axis at a time. In the summand for axis $i$, project all earlier axes to their anchor coordinates, join the current vertex to $z_i$ by the intervening edges, and keep later axes unchanged. Projection or sweeping sends an interval on that axis to zero. On a line the boundary of the path is the sum of its endpoints, and the paths from the ends of an edge to the anchor add to that edge. The product rule therefore telescopes to
$ partial K_z + K_z partial = 1 + pi_z, $
where $pi_z$ sends vertices to $z$ and all higher cells to zero. Define $Q(v)={v}$ as a vertex chain, and $Q(v_0,dots,v_h)=K_(v_0) Q(v_1,dots,v_h)$ for $h>0$. This is an augmentation-preserving chain map. For a pair its boundary consists of the endpoints. In higher degree $pi_(v_0)$ kills the tail chain, and induction gives exactly the face deletions.

Separate the last coordinate, writing $v_i=(x_i,u_i)$. For $h>0$ the product rule gives
#eq(10,[$ Q(v_0,dots,v_h) = Q(x_0,dots,x_h) times {u_h}
     + Q(x_0,dots,x_(h-1)) times [u_(h-1),u_h]. $])
Indeed $K_((x,u))(a times b)=K_x a times b + pi_x a times K_u b$. For a pair these two terms give #seeq(10). For a longer tuple apply this rule to the two terms for the tail. The first tail factor in the first term has positive degree, and $K_u$ kills the interval in the second term. This leaves precisely #seeq(10).

Expanding in all coordinates gives one box for each active set. Each inactive coordinate uses one uniform entry and each active coordinate uses two distinct entry positions with independent values. The choices use independent coordinate variables on different axes. No independence between different boxes is required. Consequently
$ mu_(h)(alpha compose Q) <= abs(alpha)_h. $
The case $h=0$ is equality. This argument also covers $h>r$, with the empty sum zero. It transfers the full hypothesis of #seeq(9) to the ordered tuples by precomposition, without replacing the cubical parity by a support count.

#lead[Direct cubical estimates] We give a second argument, which uses #seeq(8) throughout. The boundary facets of a sampled box give
$ abs(d alpha)_(h+1)<=2(r-h)abs(alpha)_h quad (0<=h<=r). $
Indeed, each $h$-set of axes has $r-h$ possible additional axes and two endpoints each. A repeated pair of endpoints cancels in the boundary. For $h>0$ the contraction gives
$ d alpha=0 quad ==> quad d(alpha compose K_z)=alpha, quad
  bb(E)_z abs(alpha compose K_z)_(h-1)<=abs(alpha)_h. $
To see the expectation bound, choose an independent uniform vertex $z$. A possibly nonzero term in the sweep of an $(h-1)$-box with active set $J$ must sweep an axis $i$ outside $J$, with no earlier axis in $J$. Any earlier interval would have been collapsed to zero. Consequently for a prescribed output orientation $I$, there is just one possible pair $i=min I$, $J=I without lr({i})$. The resulting box uses $z$ on earlier axes, the input vertex and anchor coordinate as independent endpoints on axis $i$, and the original independent samples on later axes. This is exactly the law in #seeq(8), including degeneracies. Sum the union bound over $J$ and then over the possible sweeps. Each $I$ is charged only once, which proves the estimate with constant one. In particular there is a filling with norm at most $abs(alpha)_h$.

== A coefficient that cannot be small

The finite source $X$ has finitely many elementary cells. If the image lies in a cube based at $o in RR^k$ of side $T$, translate by $-ceil(o)$ coordinatewise. All image cells and their facets now belong to the grid $lr({0,dots,t})^k$. Use this finite target. For an arbitrary finite support one can first choose a sufficiently large bounding cube.

#title[Lemma 4][Unavoidable coefficient]
#emph[For an augmentation-preserving chain map $U$ on ordered tuples with this target, some face satisfies
$ 1 <= (2k+1)^k mu_(dim sigma)(U^sigma). $
The same holds for the cubical norm of a map on $X$.
]

#lead[Proof] Put $eta=max_sigma mu_(dim sigma)(U^sigma)$ and descend from $h=k$ to $0$. For every $h$-face form
$ v_sigma=U^sigma+sum_(tau succ sigma) b_tau, $
where $tau succ sigma$ ranges over immediate cofaces, and $b_tau$ fills the already corrected $v_tau$. This is closed. Indeed $d U^sigma=sum_(tau succ sigma) U^tau$ by the chain law. In the sum of the $v_tau$ these terms cancel and every codimension-two incidence occurs twice. At positive degree choose $d b_sigma=v_sigma$ with mass bounded by that of $v_sigma$. Since there are at most $2k$ immediate cofaces, induction bounds each corrected mass by $(2k+1)^(k-h) eta$. If $(2k+1)^k eta<1$, all corrected vertex cochains are constant zero. Their sum is the constant one by augmentation, since every edge filling occurs twice. This contradiction proves the assertion. Precompose with $Q$ for the cubical version. Alternatively, run the same descent directly with #seeq(8), using the constant-one filling and connectedness of the vertex graph. This gives the identical lower bound. #done

== The change of mesh

We now prove #seeq(9) on ordered tuples. Denote the map again by $F$. Work on the finite target just obtained. Use independent random offsets $u$ on the axes, each uniform in $lr({0,dots,R_k-1})$, and the *same* offsets in all degrees. For $R=R_i$ send a vertex coordinate $x$ to
$ d_(i)(x) = cases(max{0,R floor((x+u)/R)-u} quad & R<=t, 0 & R>t). $
The map is nondecreasing and $d_(i)(x)<=x<d_(i)(x)+R_i$. Send an edge to the path between the images of its endpoints. This commutes with boundary. Taking products gives a chain map $P_i$ on the original fine target grid, with $P_0=1$.

For $i>=1$ define $H_i$ to sweep from $P_(i-1)$ to $P_i$. In the term for one axis, use the new projection in earlier coordinates, the path from $d_(i-1)(x)$ to $d_(i)(x)$ on a vertex of this axis and zero on an edge, and the old projection in later coordinates. The same one-dimensional calculation as for $K_z$ gives
$ partial H_i+H_i partial=P_(i-1)+P_i. $
For an edge this uses that the four paths around the two old and two new endpoints sum to zero on a line. Define
#eq(11,[$ U_0=F_0, quad U_h=P_h F_h + H_h F_(h-1) partial quad (1<=h<=k), $])
and set $U_h=0$ above $k$. Taking boundary at degree $h$ cancels the two $P_h$ contributions and the remaining homotopy term vanishes by $partial^2=0$. The result is $P_(h-1) F_(h-1) partial=U_(h-1) partial$. At degree $k+1$, $F_k partial=0$ and $partial^2=0$ give the required equality as well. Augmentation is unchanged.

#lead[Row counts] Fix an output $h$-face. At most $R_h^(k-h)$ input faces contribute to its coefficient through $P_h$. On each interval axis a monotone rounding has at most one input edge crossing a specified output cut. On a point axis at most $R_h$ vertices round to the specified vertex. For $H_h$ there are at most $k R_h^(k-h+1)$ input faces. Choose the sweeping coordinate in at most $k$ ways. For its specified edge $[j,j+1]$ to occur, the original point must satisfy $j<=x<j+R_h$, by the displacement bounds at both meshes. On all other axes the preceding argument applies with meshes at most $R_h$.

#lead[Which errors can contribute] Mark every vertex. Mark a positive-dimensional $i$-face exactly when $R_i<=t$ and each of its active edges $[j,j+1]$ satisfies $R_i divides j+1+u$ on that axis. These marks suffice both for $P_i$ and for $H_(i+1)$. Indeed an active edge can contribute only by crossing a boundary in the rounding at mesh $R_i$ or $R_(i+1)$, and the first mesh divides the second. An active edge on the swept axis is killed. If $R_i>t$ both projections collapse all edges. For $R_i<=t$, independence across axes and divisibility into $R_k$ give marking probability $R_i^(-i)$.

Let $B$ be the sum of $b_sigma$ over *all* marked faces. Its expectation is at most the last two terms in parentheses in #seeq(9). Choose one offset with $B$ at most this expectation. Write $A=sum_(i=0)^k g_i R_(i+1)^(k-i)$. For any output coefficient in #seeq(11), the first term has mass at most $A+B$ by the row count and $R_h<=R_(h+1)$. In the second term, before coboundary, the mass is at most $k A+B$. In both estimates an input coefficient in a given row occurs with multiplicity at most one after parity reduction. This is why the total $B$ is charged only once per row. Coboundary costs at most $h+1<=k+1$. Thus every coefficient mass is bounded by
$ A+B+(k+1)(k A+B) <= (k+2)^2 (A+B). $
Applying Lemma 4 completes the proof of Theorem 3. #done

#lead[Second proof in the original norm] Apply #seeq(11) directly to the cubical source. The chain law, row counts, marks and choice of offset use only the target operators and remain valid. In degree $h>=1$ the final coboundary now costs $2(r-h+1)<=2r$ when $h<=r$. Above the source dimension the coefficient norm is zero. At $h=0$ there is no sweep charge. Thus the coefficient bound is
$ A+B+2r(k A+B)<=(1+2r(k+1))(A+B). $
The direct cubical proof of Lemma 4 gives #seeq(9) with $cal(H)_k$ replaced by $(2k+1)^k (1+2r(k+1))$. This proves the claimed dimensional order by a second route, sharing the target geometry. The first route has the advantage that its constant works uniformly in the source dimension.


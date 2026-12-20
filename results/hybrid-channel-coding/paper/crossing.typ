#import "style.typ": *

== A connected fiber and an exact integer bound <sec-cross>

Write $q=ceil(1/(2 epsilon))$. Two sharper results locate the one-message boundary, which cannot in general be read off from an order estimate.

#title[Spanning fiber][Arbitrary continuous maps]
#emph[If $k<r$ and $f:X_r -> RR^k$ is continuous, some fiber contains a compact connected set meeting two opposite faces of the cube. In particular every all-points code needs at least $q$ messages, even at zero noise. For $r=k+1$ and $delta<=epsilon$ this is the exact all-points minimum. For $0<delta<=epsilon$ it is also the exact zero-risk minimum, both for normalized volume and for the worst prior.
]

#lead[Discrete crossing]
Take a vertex labeling $F$ of the source grid of side $n>=1$ by vertices of a target grid of dimension $k$. Assume any two vertices in a common elementary source cube have labels at sup distance at most one. For a target vertex $v$ consider the set
$ H_v=lr({x:norm(F(x)-v)_infinity<=1}). $
Join source vertices at sup distance at most one. We claim that some $H_v$ contains a path from side $x_i=n$ to side $x_i=0$ for some axis $i$.

Use the cubical chain extension in #see(4), denoted by $U$. For an elementary source face $a$ let $x_a$ be its lower vertex. The hull property says that for each $y$ with $U(a,y) != 0$, every vertex $v$ of $y$ lies within one step of the labels of *all* vertices of $a$. The same holds for $y$ in the image of any facet of $a$, by the same rectangular containment. Thus all these source vertices belong to a single component of $H_v$.

Suppose there is no crossing. For each source vertex $x$, axis $i$ and target vertex $v$ define $chi_i^(x)(v)$ to be one if $x$ is in a component of $H_v$ meeting $x_i=n$, and zero otherwise. On $H_v$ the bit is zero on side zero and one on side $n$. We work over #F2. At a fixed $x$, start with the target cocycle $g_0^x$ equal to one on vertices and zero elsewhere. In any fixed order of axes construct
$ w_i^(x)(y)=chi_i^(x)(v_y) g_(i-1)^(x)(y), quad g_i^x=d w_i^x quad (1<=i<=r), $
where $v_y$ is the lower vertex of $y$ and $d$ is coboundary. These are homogeneous cocycles $g_i^x$ of degree $i$. They depend on the bits only at the vertices of the face on which they are evaluated. If any of the first $i$ bits is constant on that face, $g_i^x$ vanishes there. For the new bit, the coboundary is a constant times $d g_(i-1)^x=0$. An earlier constant bit gives zero on every facet by induction.

For such vertex-dependent cochains use the pullback
$ (P w)(a)=sum_y w^(x_a)(y) U(a,y). $
We still have $P g_i=d P w_i$. In computing $d P w_i$ at $a$, each summand from a facet $b$ with $U(b,y) != 0$ permits replacing $x_b$ by $x_a$. Indeed the bits agree on all vertices of $y$ by the hull observation. We can now commute with the boundary by the chain law for $U$ at the single fixed vertex $x_a$.

Sum $P g_r$ over the top source cubes. By Stokes this equals the sum of $P w_r$ on the boundary, because interior facets occur twice. On the first $r-1$ pairs of sides the earlier constant bits force zero. On the last pair the contribution is zero at side zero and $P g_(r-1)$ at side $n$. Restrict the source chain map to this last side. It still preserves boundaries and augmentation. Repeat, dropping axes in reverse order. The final sum is one by augmentation at a vertex. But $g_r^x=0$ for all $x$ since the target has no $r$-cells. This proves the discrete claim.

#lead[Passage to a connected set]
Rescale the range injectively into $X_k$. For $u>0$ take $m>=3/u$ an integer and use labels $floor(m f)$ on the grid $x/(n+1)$ for $x in lr({0,dots,n})^r$. By uniform continuity take $n$ large enough for the unit-step hypothesis and $1/(n+1)<=u$. Along the discrete path just obtained, all values of $f$ are within $3/m<=u$ of that at its side-zero endpoint. Its steps have size at most $u$, and its other endpoint has coordinate at least $1-u$.

Send $u$ to zero and extract a subsequence with a fixed axis and both endpoints converging, say to $x,y$. They have coordinates zero and one on that axis, and $f(x)=f(y)$. For every $d>0$ we can join $x$ to $y$ by a finite walk of steps at most $d$ inside the inverse image of the closed $d$-ball about $f(x)$. Append the two limit endpoints to a sufficiently late path and use continuity. We claim $x,y$ belong to the same connected component of the fiber.

Otherwise a relatively clopen set separates them, since in a compact Hausdorff space the component of a point is the intersection of its clopen neighborhoods. The resulting two compact sets are a positive distance apart. Use open neighborhoods of radius one third of that distance. For all small $d$ the whole inverse image of the $d$-ball lies in their union, by compactness of the complement. A walk of steps smaller than the gap cannot pass between the two neighborhoods. This contradiction proves the claim. The component is closed in the compact fiber and its coordinate projection covers the full interval.

At the common reading, projecting the $M$ reconstruction balls onto this axis covers $[0,1]$ by intervals of length $2 epsilon$. This gives $M>=q$. When $r=k+1$ and $delta<=epsilon$, transmit the first $k$ coordinates unchanged and use $q$ midpoint labels for the last. For positive noise #seeq(31) transfers the same lower bound to full-volume success. #done

== The exact scalar obstruction on a square <sec-square>

#title[Sharp form in two dimensions][The full-measure criterion]
#emph[For $r>=2$ and $k=1$, every Lipschitz code which succeeds almost surely for normalized volume at $p=delta=0$ has $M>=q$. Thus for $r=2$, $k=1$ and $0<=delta<=epsilon$ the three minima for all points, zero-risk worst prior and full-volume success are all exactly $q$.
]

#lead[A finite separator]
Color a $q$ by $q$ array red and blue. Suppose $d<q$ sites are marked and for every pair of differently colored sites the coordinate rectangle they span contains a mark. It suffices to assume this for pairs in a common row or column. Some color occupies at most $d(d+1)/2$ sites.

Indeed some row and some column contain no mark. Both are monochromatic and their colors coincide at their intersection. Call this color blue. Order all rows starting from that blue row, taking the rows above it successively and then the rows below it successively. Every row on the way from the initial row to a given row occurs no later than that row. In a row containing red, let $d_i$ count all marks in the rows up through this one. Each red site needs a distinct such mark in its column, by comparison with the initial row. Also this row has at least one mark by comparison with the entirely blue column. Hence the $d_i$ on rows containing red are distinct integers between one and $d$. Their sum proves the bound.

#lead[An exact cut]
Assign real values to the sites and let $T=q(q-1)/2$. Either some value occurs at least $q$ times or, off any prescribed null set, we can cut the list into a lower part and an upper part each larger than $T$. To see this take the first value at which the cumulative count exceeds $T$. It reaches at most $T+q-1$. There is a larger value since $q^2=2T+q$, and any cut strictly between the chosen value and the next works. For either coloring by such a cut at least $q$ marks are necessary.

#lead[Application to a scalar]
Use a square array on two input axes with spacing strictly larger than $2 epsilon$ and the remaining coordinates fixed. It can be chosen with every vertex good and every chord almost everywhere good by exactly the translation argument of §7.3. Explicitly, take $a=q-1$ and a positive integer $b$ with $b/(a b+1)>2 epsilon$, possible because $2a epsilon<1$. Use sites of indices $0,b,dots,a b$ on the two axes of the translated grid with $a b+1$ levels. Exclude from the scalar cuts the null union of the images of the bad parameters on the finitely many chords. This step uses Lipschitz continuity on the chords.

Assign each site its scalar value. A tie of size $q$ requires $q$ messages by strict separation and the good vertices. In the other case fix the cut just constructed. For each message mark the site obtained by rounding the corresponding decoder center at that reading to the nearest site on each of the two axes. This uses at most $M$ marks. If two sites are on opposite sides, their chord contains a good point with output exactly the cut, by continuity and the excluded levels. Its decoder center is within $epsilon$ of the chord. Rounding places the mark inside the spanned coordinate rectangle, since the mesh is strictly greater than $2 epsilon$. The separator bound implies $M>=q$. Projection gives equality in the asserted cases. #done

#note[For every $k<r$, a single message suffices for all points exactly when $epsilon>=1/2$. For zero risk, a single message suffices under the worst prior or normalized volume exactly when $epsilon>=1/2$ or both $delta=0$ and $k>=2$. This uses the scalar result above, #seeq(31), the digital case and the ray construction. At zero risk a finite public seed has the all-points threshold, and an unrestricted public seed has the prior threshold by #see(9).]


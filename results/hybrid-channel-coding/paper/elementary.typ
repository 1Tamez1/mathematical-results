#import "style.typ": *
= Counting, sampling and the uniform code <sec-count>

== Exact regimes

For any code the alphabet must be nonempty, since even $X_0$ contains a point. When $epsilon >= 1/2$, the constant reconstruction $(1/2,dots,1/2)$ works. When $k>=r$ and $delta<=epsilon$, pad the identity map with zeros, then keep the first $r$ readings. Each construction uses one symbol. The empty input needs just one symbol at every scale.

There is an exact formula when $k=0$ or $delta>=1/2$. In either case every possible analog signal admits the common reading $(1/2,dots,1/2)$. With
$ q=ceil(1/(2 epsilon)), quad B=q^r, quad M_all=B, quad M_p=ceil((1-p)B), $
the last two equalities follow as follows. Use the $q$ equally spaced points including the endpoints on each axis if $q>1$, or a singleton otherwise. Distinct product points have distance at least $1/(q-1)>2 epsilon$ in the first case. On a good subset the messages must be distinct, by the common reading. The uniform prior on these $B$ points proves the lower bound. Conversely, cover by the $B$ equal closed boxes of side $1/q$. Assign each point to the first containing box in a fixed order and use the midpoints as estimates. In a cyclic ordering of the boxes, retain $M=ceil((1-p)B)$ consecutive boxes, with a uniform starting position. Each input is retained for exactly $M$ of the $B$ starts. On retained boxes transmit the position in this list. Else send a default symbol. The rules are Borel. Averaging over a prior selects a start of failure mass at most $p$. This also proves the same exact answer with public randomness, by averaging in the reverse direction on the finite packing. The common reading argument includes $delta=1/2$.

== A fixed grid and its translates

For $delta>0$ define
#eq(4,[$ t=ceil((2k+1)/delta), quad n=floor(max{N,L t}), quad q=n+1, quad cal(G)=q^(-1){0,dots,n}^r. $])
Use the uniform law on all $q^r$ points. It depends on $r,k,L,epsilon,delta$ alone. The following two reductions preserve all tolerances and the size of the alphabet.

1. A worst-prior code budget gives a code for this law. With the uniform finite measure, a Borel certificate is equivalent to deleting at most $p q^r$ vertices, provided the rules are Borel. For the reverse implication certify just the retained finite set.
2. Suppose a code passes for normalized Lebesgue measure, with exceptional Borel set $E$. Use $z$ uniform in $[0,1/q)^r$. The mean fraction of grid points $x$ for which $x+z in E$ is $vol(E)$, since the translated fundamental boxes partition $[0,1)^r$. Here the translate $z$ is common to the entire grid. Fix one with fraction at most $p$ and compose both encoder maps with $x mapsto min(1,x+z)$ coordinatewise. Subtract $z$ from the decoder output. The preprocessing is nonexpanding and agrees with translation at every grid point. This proves transfer from the continuous uniform prior to #seeq(4). It works for any positive integer $q$, including $q=1$. The excluded outer boundary is null only in this sampling computation.

The finite converse below needs the analog map on good and bad vertices alike. It can ignore all measurability assumptions on a passing code. In particular these reductions use no implication from success on a fixed grid to success of the same code elsewhere.

== The two volume inequalities

Two good points with the same tag and a common admissible reading have distance at most $2 epsilon$. Any subset of the grid of this diameter has at most $(2 epsilon q+1)^r$ points, by coordinate spans. As $1/q<=epsilon$, its fraction is at most $(3 epsilon)^r$.

Group analog vectors by their integer parts after multiplication by $ceil(1/delta)$. There are at most $(3/delta)^k$ groups. Within a group the signal of any one member is an admissible reading for every other. Alternatively group the *inputs* by the same rule with multiplier $ceil(L/delta)$, so that one output reading is again common to each group. Counting by message and group gives both bounds at the same time,
#eq(5,[$ 1-p <= M(3 epsilon)^r min{(3/delta)^k, ((3L)/delta)^r}. $])
Together with $M>=1$ and $p<=1/2$, this proves all lower bounds for $k>=r$ at positive noise. For $k<=r$, $(N delta/L)^r <= N^r delta^k$. For $delta>=epsilon$ we also have $N^r delta^k=N^(r-k) (N delta)^k>=N^(r-k)$. Thus in the dimension-reducing case the remaining converse is entirely at $0<delta<=epsilon$.

== A countable restoration table

Here and below the following device avoids any measurable-selection assumption on inverse fibers. At positive noise, round each real reading $y$ to
$ rho_(delta)(y) = floor(y/delta) in ZZ^k $
componentwise, even for readings outside the unit cube. For each pair of a message and a rounded reading choose one consistent input, if any. Consistency may include any specified sufficient conditions used on the sending side. It requires the pair to be attainable for this input by some error in the allowed closed ball. Return the chosen input, or a fixed default on empty entries. This is a Borel decoder, since its table has countable domain. It suffices to prove that consistent inputs in one entry have distance at most $epsilon$. More generally a fixed reconstruction can be used at each entry. The central estimate is
#eq(6,[$ rho_(delta)(y)=rho_(delta)(y') quad ==> quad norm(f(x)-f(x'))_infinity < 3 delta $])
for readings respectively admissible at $x,x'$. Each reading is within $delta$ of its true signal and readings in one half-open bin are strictly less than $delta$ apart. The strict inequality survives noises at both endpoints. In dimension zero the distance is zero.

== Projection with residues

Let $a=ceil(N)$, so $N<=a<=2N$ and $a+1<=3N$. Use the ordinary digit $b_(i)(x)=floor(a x_i)$, in $0,dots,a$ including the possible singleton $x_i=1$. For $r=k+m$, project to the first $k$ inputs. Send the remaining $m$ digits completely, and the first $k$ modulo
$ D=floor(4 a delta)+2. $
For equal table entries, #seeq(6) makes corresponding projected coordinates differ by less than $3 delta$. Their digits differ by less than $3a delta+1<D$. Congruence forces equality, so all digits match and the input distance is at most $1/a<=epsilon$. This uses
#eq(7,[$ D^k (a+1)^m <= (4a delta+2)^k (a+1)^m less N^m max{1,(N delta)^k}. $])
For zero noise receive the projected coordinates exactly and send just the other digits. These are all-points upper bounds. The projected map is admissible for every $L>=1$.

The lower bound still missing for all points at zero noise will follow by compactness from the positive-noise converse. We next prove that converse, including its dependence on the allowed fraction of exceptions.


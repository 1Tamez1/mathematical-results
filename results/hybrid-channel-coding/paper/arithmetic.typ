#import "style.typ": *

== A direct choice of parameters and seeds <sec-tools>

We can compute the whole design for $k<=r$, $delta>0$ from rational parameters. It has the claimed order and uses one decoder common to every seed. The code at these parameters still works on the full real cube, including irrational inputs and real errors. For rational inputs and readings, all operations admit exact rational or integer implementations.

#lead[Generating the seeds]
Use the polynomial signal of §5.6. For each $1<=j<=k$ with $p>0$, set $C=binom(r,j)$, $P=ceil(C/p)$ and let $b$ be the least positive integer with $b^j>=P$. Bisection on $[0,P]$ finds $b$. For seed $0<=t<P$, take the polynomial $V_t$ whose coefficients are its $j$ low base-$b$ digits, in ascending order. For $b=1$ the only seed is zero. Put
$ U=1+sum_(i=0)^(j-1) r^i, quad S=U b, quad h_i=V_(t)(i+1) quad (0<=i<r). $
Each bank is an integer in $[0,S)$. Two seeds agreeing on $j$ positions have equal polynomials, by the root bound. Since both are below $b^j$, they are equal. Thus the same counting argument gives at most $C$ flagged seeds per point. We have specified the family without any packing search.

#lead[Comparing alphabets]
Include projection #seeq(7) first, with one seed. Use $a=ceil(N)$, $s=k-j+1$ and $C_s=1+sum_(i=0)^(s-1) k^i$. For the stage with the above banks set
$ B=floor(min lr({1/(4 delta C_s (a+2)), L/(8 delta C_s r a k S)})). $
These two fractions come from the exact range and speed requirements in §5.6. Discard the stage if $B=0$. Otherwise its packet alphabet has size
$ H 2^(k s) lr((1+floor((a+1)^m/B^s))). $
Compare the integers and keep the first smallest. The packet fields form one message by ordinary mixed radix. Under projection, with modulus $D_0=floor(4a delta)+2$, compute $v=floor(a(y_ell+delta))$ on a received axis, truncated at zero. Then $q_ell<=v<q_ell+D_0$ for every allowed reading. The bin of residue $c$ is $c+D_0 floor((v-c)/D_0)$, using zero for negative differences on impossible data. This comparison never uses a fractional power of $p$.

#lead[Why the integer comparison suffices]
For a feasible gain #seeq(18) put $Y=R a delta$ and let $S_0$ denote the minimal slot count in §5.1. We have $p P<=2C<=2C^2<=p S_0^j$, so $b<=S_0$ and $S Y<=2 U K L$. Take $D=16 r k C_s U K$. When $R<=D$, projection satisfies #seeq(19). When $R>D$, §5.6 shows that $floor(R/D)$ is feasible, hence the computed $B$ is at least this large. The resulting alphabet obeys #seeq(19) with the extra factor $2^(k s)$. The minimizer costs no more. Apply #seeq(25) as before. In all cases $p P$ stays bounded by a dimension constant.

The exact program first computes the chosen design. Given a seed and source it returns the wire values, the integer message and a flag. The flag is a Borel certificate and need never be communicated. Only the integer message and the received vector enter the decoder. On arbitrary readings the program returns the ambient estimates before optional clipping. Thus a prior-dependent choice of seed by averaging requires no change at the receiver. Exact computation is claimed for the arithmetic operations. Selecting a good seed for an arbitrary Borel prior remains the measure-theoretic existence statement of §5.5. #done


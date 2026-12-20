#import "style.typ": *
= Probability vectors and the uniform simplex law <sec-simplex>

Write
$ Delta_r=lr({x in [0,1]^(r+1):sum_(i=0)^r x_i=1}), quad
  B_r=lr({y in X_r:sum_i y_i<=1}). $
Use the maximum metric on all $r+1$ probability coordinates. Let $pi$ discard coordinate zero and $C(y)=(1-sum_i y_i,y)$ restore it. The uniform probability on $Delta_r$ is normalized volume in these affine coordinates. Any other affine coordinate system multiplies all volumes by the same constant, which cancels on normalization. Equivalently it is the image by $C$ of $r!$ times Lebesgue measure on $B_r$. The normalization is proved below.

#title[Simplex corollary][Theorem 1 for a probability vector]
#emph[The all-points and worst-prior sizes on $Delta_r$ have the orders in Theorem 1 with dimension $r$. The uniform law on the whole simplex already gives the worst-prior lower bounds. The upper bounds hold even if every reconstruction, including at readings never sent, must be a probability vector. All one-symbol noiseless upper bounds transfer with this convention.
]

== Two nonexpanding maps

For the upper bound send $pi(x)$ through a cube code at accuracy $epsilon/(r+1)$. Given any tail estimate, clip each entry to $[0,1]$ to give $y$ and then return
#eq(51,[$ C lr((y/(max{1,sum_i y_i}))). $])
This continuous rule always gives a probability vector. Put $e=norm(y-pi(x))_infinity$. The tail sums differ by at most $r e$. If $sum_i y_i>1$, the reduction of any tail entry is at most $sum_i y_i-1<=r e$, and the new coordinate zero has error at most $r e$ too. When the denominator is one, the tail is unaltered and the same sum bound applies. Thus the final error is at most $(r+1)e$. There is no label cost. Push the prior forward and pull the exceptional set back as in #see(11).

For a lower bound embed $u in X_r$ by $C(u/(r+1))$. This map is nonexpanding also in coordinate zero, where its Lipschitz constant is at most $r/(r+1)$. Recover the cube by $(r+1)pi$ and clipping. The restriction argument at accuracy $min{1,(r+1)epsilon}$ gives the desired orders by #seeq(49), even for unrestricted decoder outputs. It also gives a finite testing law at positive noise by taking the embedded grid. A fixed subcube prior alone would not prove the claim for uniform simplex volume, since conditioning on a small subcube may consume the entire exception allowance.

== Sorting and gaps

For $u in X_r$ write $z_1<=dots<=z_r$ for the ordered entries, $z_0=0$ and $y_i=z_i-z_(i-1)$ for $1<=i<=r$. Let
#eq(52,[$ Psi(u)=C(y), quad y=(z_1-z_0,dots,z_r-z_(r-1)). $])
For $r=0$ take the empty tail and the sole probability vector. Sorting is nonexpanding in the maximum norm. Indeed if all coordinates change by at most $a$, at least $i$ new entries are at most the old $i$-th order statistic plus $a$. Interchange the two inputs for the reverse inequality. The gap map has Lipschitz constant at most two and $C$ at most $r+1$, so $Psi$ has Lipschitz constant at most $b=2(r+1)$.

Under uniform cube measure, sorting gives $r!$ times Lebesgue measure on the ordered chamber. For any Borel subset of the chamber, the sorting preimage is the union of its coordinate permutations, which preserve volume. Pairwise intersections of distinct permutations lie in the finite union of hyperplanes of ties, each null. The running-sum map $y mapsto (sum_(j<=i) y_j)_i$ takes $B_r$ bijectively to the ordered chamber. Its lower triangular matrix has diagonal one, so it preserves Lebesgue measure. Its inverse is the gap map. Consequently the law of #seeq(52) is exactly the claimed uniform law on $Delta_r$. This computation also proves its mass is one.

Now suppose a simplex code passes for this law. Precompose its signal with $Psi$ and divide the result by $b$ to retain the sensitivity bound. Use the resulting cube code at noise $delta/b$. Multiply the reading by $b$ at the receiver before applying the simplex decoder. Its noise is within the original *closed* ball. Append a sorting permutation to the tag, using a fixed first choice on ties. The label is Borel by finitely many closed comparisons. From the simplex estimate take the tail, form running sums, undo the permutation and clip. At error $epsilon$ on the simplex this costs at most $min{1,(r+1)epsilon}$ in the cube. It works for all ties. Ties were ignored only when evaluating volumes. The exception set pulls back with exactly its original probability. Thus at most $r! M$ symbols pass for the continuous uniform cube law at these adjusted parameters.

For the worst-prior price $F$ of Theorem 1, with other parameters suppressed, we have
#eq(53,[$ F(N,delta)<=b^(r+k) F(N,delta/b) quad (b>=1). $])
For positive noise all nonnegative noise powers in the expression are at most $max{r,k}$ and the order operations preserve the bound. At zero noise the two prices are identical. Use #seeq(49) and #seeq(53) to conclude the uniform-simplex lower bound. In particular neither the law nor the allowed risk needed an adjustment depending on the resolution. #done

#lead[Scalar moduli] The same conclusions apply to #see(10) with the simplex as source. In the sorting argument, dividing by $b$ preserves the modulus since $omega(min{1,b t})<=b omega(t)$ for $0<=t<=1$. Decreasing $delta>0$ to $delta/b$ changes #seeq(42) by at most a factor $b$. For the fraction in #seeq(42) this follows by decreasing the denominator as well. The zero-noise law is unchanged. The accuracy comparison just proved in #see(11) applies. Formula #seeq(51) gives the same strict output guarantee and keeps the one-message branches exact. At dimension zero a constant answer is exact for every modulus.


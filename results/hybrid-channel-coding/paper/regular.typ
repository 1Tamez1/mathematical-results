#import "style.typ": *

== How fine must a regular test be? <sec-resolution>

The test in #seeq(39) has a specific resolution. Here is a stronger statement that measures the loss at *every* resolution. For an integer $q>=1$ let $M(q)$ be the minimum for the uniform law on $lr({0,1,dots,q-1})^r/q$. Keep $delta>0$. Write $T(S,a)$ for the expression for $M_p$ in Theorem 1 with $N=S$ and noise $a$, at the given $r,k,L,p$. Put
$ e=max{epsilon,1/q}, quad S=1/e=min{N,q}, quad
  Delta=max{delta,min{1,L/q}}. $

#title[Proposition][Regular grids at arbitrary resolution]
#emph[With constants independent also of $q$,
$ M(q) asym max{1,T(S,Delta) (delta/Delta)^k}. $
]

#lead[Borel rules for a finite test] On a finite set the message rule extends by a constant elsewhere. Each observation determines the subset of grid points whose closed noise balls contain it. These finitely many membership patterns give a Borel partition of observation space. In each nonempty part fix a representative. For any received message, return the old decoder evaluated at that representative. This preserves every good grid point, even when the original digital rules were arbitrary. We can therefore work with arbitrary finite choices on the test and keep the original signal on the whole cube.

#lead[Lower bound] Let a code with $M$ messages pass the test. For a uniform input $x$ use the lower corner $v$ of its half-open cell of side $1/q$. The ignored top boundary has measure zero and the corners are exactly uniform. The signal remains $f(x)$. Send the old message at $v$ and, per coordinate $i$, the residue of $b_i=floor(f_(i)(v)/delta)$ modulo $b=floor(8 Delta/delta)+2$. These are Borel tags, constant on cells. Under noise $Delta$, with observation $y$, put $t_i=floor(y_i/Delta)$. Since $abs(f_(i)(x)-f_(i)(v))<=Delta$,
$ abs(b_i delta-t_i Delta)<=delta+Delta+Delta+Delta<=4 Delta. $
At most one nonnegative integer in this interval of possible indices has the given residue, since $b delta>8 Delta$. A countable table recovers the indices, with arbitrary default on impossible data. The old decoder can be used at $(b_i delta)_i$, within $delta$ of $f(v)$. Clip its output. The new error is at most $min{1,2e}$ throughout every cell of a good corner. Thus
$ T(S,Delta) less 2^r M b^k less M (Delta/delta)^k. $
Here the loss $2^r$ follows by changing resolution by at most two in Theorem 1. Every term has degree in $S$ at most $r$ and the minima and maxima preserve the inequality.

#lead[Upper bound] Apply Theorem 1 to the grid law at accuracy $e/3$ and noise $Delta$. Its alphabet has size $A less T(S,Delta)$ by the same degree bound. Let $B=1$ if $Delta<=32 delta$ and otherwise $B=floor(Delta/(16 delta))$. Embed the old labels in a product of an alphabet of size $ceil(A/B^k)$ and $k$ digits in $lr({0,dots,B-1})$. Send the first component digitally. If $B=1$, retain the old signal. Otherwise $Delta<=L/q$, and at grid vertices replace the old scalar output $z$ in a coordinate carrying digit $i$ by
$ z' = 4 delta (B floor(z/(8 delta B))+i). $
This is in $[0,1]$ and differs from $z/2$ by at most $4 delta B<=Delta/4$. For distinct vertices at distance $d>=1/q$ the new difference is at most $L d/2+Delta/2<=L d$. Extend the prescribed values to the whole cube componentwise by the envelope of #see(5).

At any reading choose a passing vertex consistent with that reading and the digital message if one exists. Two candidates have new signal coordinates differing by at most $2 delta$. For $B>1$ the levels are spaced by $4 delta$, so equal levels force equal digits and original coordinates within $Delta$ of one another. There is a common old reading, for instance the first original signal. For $B=1$ the received reading itself works. Both candidates therefore have the same old message and are within $2e/3$ of one another. If $e=epsilon$ this suffices. If $e=1/q$, the vertices must coincide. The finite Borel replacement applies, and $Delta<=32 delta B$ proves the alphabet bound. #done

#lead[Sharpness] When $q>=max{N,L/delta}$ the displayed order is the continuum order. Conversely fix $0<k<r$ and $p=0$. If $epsilon<=z<=1$, $delta<=z epsilon$ and $q<=z L/delta$, then $delta/Delta<=z$. The three terms of the grid order reduce to
$ 1, quad S^r delta^k, quad S^(r-k) (delta/Delta)^k. $
Each is at most $z N^(r-k)$. Hence $M(q) less z M_p$. In particular along a sequence with $epsilon -> 0$ and $delta/epsilon -> 0$, a comparison by a fixed factor forces $q$ at least a constant multiple of $L/delta$. This explains the fine mesh in #seeq(4) even for a code allowed to depend on the law.

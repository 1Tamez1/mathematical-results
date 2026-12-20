#import "style.typ": *
#pagebreak()
== The effective modulus without concavity <sec-gauge>

The following extension also clarifies why the chord inequality matters in #seeq(42). Assume only that $omega$ is nondecreasing on $[0,1]$, vanishes at zero and tends to zero there from the right. It can have jumps elsewhere. Set
$ c=min lr({1,inf_(0<s<=1) omega(s)/s}), quad
  G(t)=inf_(0<s<=1) omega(s)(1+t/s). $

#title[Proposition][Arbitrary nondecreasing moduli]
#emph[If $c=0$, all signals are constant and the exact digital formulas of #see(2) apply. If $c>0$, set $psi=G/c$ and $a=min{1,2 delta/c}$. The all-points order, worst-prior order and uniform-law order are those for $psi$ with noise $a$ and unchanged $epsilon,p$. In particular use #seeq(42) with those replacements when $delta>0$. At zero noise one message suffices for positive $p$. At $delta=p=0$ the worst-prior order is $N^m$ unless $omega(t)/t -> infinity$ at zero, in which case one message suffices. All constants depend only on $r$.
]

#lead[Proof] Split a segment of length $t$ into $floor(t/s)+1$ equal parts. Each image step costs at most $omega(s)$, so every admissible signal obeys $G$. For $t in [0,1]$ we have $c t<=G(t)<=2 omega(t)$ by the slope bound and the choice $s=t$ for $t>0$. At zero use the assumed limit. The infimum of these affine functions is nondecreasing and concave. The chord inequality gives subadditivity on the interval, hence $abs(G(x)-G(y))<=G(abs(x-y))$ and continuity. Also $G(t)<=2 inf_(0<s<=1) omega(s)/s$ since $s+t<=2$. Together with the unit range this bounds the signal diameter by $2c$. Thus $delta>=c$ already gives a common reading and the exact digital minima, including the case $c=0$.

For $c>0$, $psi$ satisfies the original assumptions. To use a $psi$-code at noise $a<1$, multiply its signal by $c/2$ and undo this at the receiver. The variation is at most $G/2<=omega$. If $a=1$, send a constant signal and run the old decoder at zero. Conversely, for an $omega$-code send
$ 1/2+(f(x)-f(0))/(4c) $
at noise $a/8$. The diameter bound keeps this in the unit interval. Its modulus is bounded by $psi$, and undoing the affine change gives noise at most $c a/2<=delta$. Both simulations preserve every good point, the Borel rules and the alphabet. Replacing $a$ by $a/8$ costs at most a factor eight in each price. For $0<t<=1$ one has
$ t inf_(0<s<=t) omega(s)/s <= G(t) <= 2t inf_(0<s<=t) omega(s)/s. $
For the lower bound split the infimum defining $G$ at $t$ and use monotonicity on $s>t$. For the upper bound restrict to $s<=t$. This proves the claimed divergence criterion even when the ratio has no limit. #done

#lead[A fixed counterexample to direct substitution] Take $e_0=1/2$, $e_(n+1)=e_n^2/2$ and
$ omega(x)=max lr({x,sup_(n>=0) max lr({0,min lr({e_n,2(x-e_(n+1))/e_n})})}). $
The tail after $n$ contributes at most $e_(n+1)$, so this is a continuous nondecreasing function. At $e_n$ the earlier ramps vanish and later ones are at most $e_n$, giving $omega(e_n)=e_n$. Yet $omega(e_n^2)>=e_n$, so the slope ratio oscillates. With $s=e_n$ the segment bound gives variation at most $e_n+t$, hence at most $t$. The admissible maps are exactly the 1-Lipschitz maps. For $r=2$, $p=epsilon=e_n$ and $delta=e_n^2$, direct substitution of $omega$ into #seeq(42) gives one while the correct order is $1/e_n$, unbounded. This example violates concavity.

#import "style.typ": *

== Fixing the receiver before the prior <sec-receiver>

#title[Strengthening of Theorems 1 and 10][Private encoder randomness]
#emph[Require a single Borel receiver $g:[M] times RR^k -> X_r$, fixed before the prior. Let the signal and the tag rule be chosen after the prior. The least alphabet still has order $M_p$. The same order holds when both encoder rules are chosen by a hidden standard Borel seed, independently of the input, subject to the original pointwise risk bound. Thus a receiver does not need to know either the law of the input or the realized seed.
]

For an equiprobable hidden seed with finite support the order is $M_p$ at $p>0$, and the minimum is exactly $M_all$ at $p=0$. One may impose $p P<=D_(r,k)$ on the finite construction. In particular, with positive noise the one-test comparison holds even with this restriction and an uninformed receiver, increasing the dimensional constant if necessary. Entropy lower bounds for the public model continue to apply to hidden choices. The randomness counted in that case is required only at the encoder.

#lead[Proof]
For the lower bound select one original seed by §9.1 for each given prior. The receiver is unchanged. Forgetting the requirement on the receiver now gives the original worst-prior problem. With zero allowed failures every atom must still give an all-points design.

For positive noise use the polynomial construction of §5.7. The seed affects the times of the slot transitions, the signal and, possibly, the transmitted tag. The arithmetic for decoding residues and the interpolation nodes uses only fixed channel indices, the received values and the tag. In particular the bank selected by the seed is never an input to the decoding operation. The projection fallback and the extra-coordinate program of §6.4 are deterministic. When $p=0$ use just one all-points code. These constructions give the required dimension bounds, and composition with coordinate clipping gives a common receiver on *all* readings. Clipping also commutes with the rational implementation.

At zero noise there is a small adjustment to #see(7). After inverting the mark, always use the corner $c/a$, projected onto the cube, irrespective of the shift $u$. In fact, for $0<=u<=1$,
$ c_i=floor(a x_i+u) quad ==> quad -1<c_i-a x_i<=1. $
The error is at most $1/a<=epsilon$. For $p>0$, $k>=1$ and $r>=1$ take the finite scalar family there, so the positive height cutoff is fixed before the prior. For $p=0$ and $k>=2$ take the two-coordinate family with a uniform shift on $[0,1]$. Each of these regimes uses exactly one symbol. For the other cases use the all-points construction. These exhaust the parameters, with the singleton source immediate. #done

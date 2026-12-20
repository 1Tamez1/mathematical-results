#import "style.typ": *
#maketitle[SENDING A PROBABILITY VECTOR THROUGH \ NOISY COORDINATES: THE CENTRAL PROOF][
A sender transmits $r$ coordinates in a unit cube through $k$ noisy coordinates and one of $M$ digital messages. The analog map has bounded range and Lipschitz constant and is common to all messages. The decoder must succeed for every allowed disturbance at each point it covers. We determine the least alphabet up to dimensional factors, both for recovery everywhere and for recovery outside a prescribed mass under any given Borel law.
]

#heading(level:1, numbering:none, outlined:false)[Introduction]

This paper contains the proof of the main theorem of _Sending a probability vector through noisy coordinates_, in the same repository. The first sections and their equations have the same numbers in both papers. Let $N=1/epsilon$ for a tolerance $epsilon$, let $L$ bound the Lipschitz constant, $delta$ the noise and $p>0$ the discarded mass. For $1<=k<r$ the least alphabet is
$ M_p asym max lr({1,N^r delta^k,N^(r-k) min lr({1,min_(1<=j<=k)(N delta E_j)^(s_j)})}), $
where $E_j=max{1,1/(L p^(1/j))}$ and $s_j=k-j+1$.

The proof pairs a cubical obstruction with a code that can continue to decode during some of its transitions. The lower bound is the finite encoder inequality #seeq(12), with the scale extracted in #seeq(16) and the permitted gain #seeq(18). The matching choice in the upper bound is #seeq(25). The remaining cases use folding and a separate argument for null sets. The uniform law witnesses the lower bound, and a single finite test covers all positive noise levels.


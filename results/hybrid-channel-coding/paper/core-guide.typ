#import "style.typ": *
= Sources and verification <sec-guide>

This paper is the central proof from the full version of _Sending a probability vector through noisy coordinates_ and retains its theorem numbers. The full version also includes the explicit polynomial and folded algorithms, exact finite results and additional applications.

#lead[Mathematical context]
The filling descent follows the method of #link("https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/morse2_gafa.pdf")[Gromov] and #link("https://arxiv.org/pdf/1506.04558#page=5")[Dotterrer, Kaufman and Wagner]. Section 3 proves the needed estimates for the parity norm. The extension and thinning in §5 use the ideas of #link("https://doi.org/10.1090/S0002-9904-1934-05978-0")[McShane] and #link("https://doi.org/10.1002/j.1538-7305.1952.tb01393.x")[Gilbert]. For the analytic-set representation in §9, see #link("https://sites.math.rutgers.edu/~ds2005/Anush%20DST%20lecture%20notes.pdf#page=44")[Tserunyan, Proposition 12.2]. The longer edition gives full references and comparisons.

#lead[Checking]
The local project pins Lean 4.24.0 and Mathlib. Run #raw("lake exe cache get && lake build") in the directory #raw("lean"). The program #raw("Foundation.lean") replays all required proofs, including library dependencies, in an empty Lean environment. The only allowed axioms are #raw("propext"), #raw("Classical.choice") and #raw("Quot.sound").

#lead[Provenance] The arguments in this paper were developed and written with extensive use of AI systems under the direction of the author. They have been checked internally but have not been refereed. The principal statements are proved in the accompanying Lean project. Corrections are welcome through the issue tracker of the repository that hosts this paper.

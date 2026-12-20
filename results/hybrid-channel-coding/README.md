# Sending a probability vector through noisy coordinates

Diego Tamez · 20 December 2026

[Full paper](noisy-coordinates-full.pdf) · [Central proof](noisy-coordinates-central-proof.pdf) · [Typst source](paper/) · [Theorems in Lean](DECLARATIONS.md) · [Verification](verification/line-check.md)

A sender observes a point of the unit cube in $r$ dimensions. The sender transmits a symbol from a finite alphabet and the value of one Lipschitz map with $k$ bounded real coordinates. If each real coordinate can change by at most $\delta$, how many symbols suffice to recover the point to precision $\varepsilon$?

Theorem 1 determines the least alphabet up to factors depending only on the dimensions. It treats recovery everywhere and recovery outside a set of probability at most $p$ for a given source law. The code may depend on that law. The uniform distribution already gives the worst order. The case $\delta=p=0$ requires separate treatment because a null set may be discarded.

The shorter paper gives the central argument. The full paper includes probability simplices, general moduli of continuity, side information, explicit constructions and results on maps of grid skeletons.

## Reproduction

The [Lean statement](lean/Statement.lean) prints the main types and the axiom lists for selected results. The project specifies Lean 4.24.0 and pins its Mathlib revision. With Elan and Typst installed, run the following from this directory.

```sh
(cd lean && lake exe cache get && lake build && lake env lean Statement.lean)
typst compile paper/noisy-coordinates-full.typ
typst compile paper/noisy-coordinates-central-proof.typ
```

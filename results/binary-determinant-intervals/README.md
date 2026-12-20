# Intervals of binary determinants and inverse entries

Diego Tamez · 20 December 2026

[Paper](binary-determinant-intervals.pdf) · [LaTeX source](paper/binary-determinant-intervals.tex) · [Theorems in Lean](DECLARATIONS.md) · [Verification](verification/line-check.md)

Let $M(n)$ be the largest absolute determinant of an $n$ by $n$ matrix with entries in $\{0,1\}$. A gap in the set of determinants of order $n$ need not persist when the order increases. How many extra rows and columns suffice to realize every integer between $-M(n)$ and $M(n)$?

For $n\ge 2$ and $|D|\le M(n)$ there is a binary matrix $U$ of order $n+\lceil 10^{10}\log n\rceil$ with determinant one and an entry $(U^{-1})_{js}=D$. Replacing row $s$ by the unit row $e_j^\top$ gives a binary matrix with determinant $D$. For $0\le D\le M(n)$ a separate Lean proof reduces the constant to $8.9$. The logarithm is natural.

The paper also gives deterministic constructions that do not require a maximizing input matrix. The [order-1024 example](examples/example-1024.json) stores a witness for $2^{1024}$.

## Reproduction

Each directory has its own Lean 4.24.0 toolchain file and Mathlib manifest. With Elan installed, run the following from this directory.

```sh
(cd lean && lake exe cache get && lake build && lake env lean Statement.lean)
(cd lean-sharper-constant && lake exe cache get && lake build && lake env lean Statement.lean)
python3 examples/threshold.py
(cd paper && tectonic binary-determinant-intervals.tex)
```

The Python check uses integer elimination on the stored matrix. The [construction code](examples/constructions.py) also permits regeneration with `python3 examples/threshold.py --regenerate`. The two Lean projects contain their own proofs and can be built independently of the Python examples.

# Uniqueness of the maximal affine body in dimension three, and limit shapes of random points and lattice polytopes

Diego Tamez · 20 December 2026

[Paper](manuscript/affine-surface-area-maximizer-3d.pdf) · [LaTeX source](manuscript/main.tex) · [Verification record](verification/line-check.md)

For a convex body $K$ in three dimensions, maximize the integral of the fourth root of Gauss curvature over the boundary of a convex subset of $K$. Theorem 1.1 gives uniqueness without smoothness or symmetry assumptions on $K$. The argument adds parallel sections at equal relative heights and uses concavity of affine surface area divided by the square root of the width.

Theorems 1.2 and 1.3 concern concentration on the family of maximizers in every fixed dimension. The proof for uniform random points uses the [convex-position limit law](../barany-convex-position-limit/). Section 7 gives the lattice counting argument, including the passage from a local paraboloid to a general convex body. In dimension three the two models have the same unique limit shape. This gives a proposed affirmative answer to [Bárány, Bureaux and Lund, Section 6, Question 1](https://arxiv.org/pdf/1610.06400#page=17) for every three-dimensional container. For fixed positive Hausdorff tolerance the respective exponential speeds are $n$ and $n^{3/2}$.

## Reproduction

Compile the manuscript from this directory with `(cd manuscript && tectonic main.tex)`. The resulting file is `manuscript/main.pdf`.

Run `python3 verification/check_identities.py` with NumPy and SciPy installed. The [checks](verification/check_identities.py) include the section formula, affine scaling, the stability inequalities and the lattice rescaling. The verification record gives the external counting and equidistribution results.

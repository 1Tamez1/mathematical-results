# Mathematical papers

**Diego Tamez**

The papers below are preprints. Each entry links to the manuscript, its source and a record of the checks performed. The arguments and exposition were developed with extensive use of AI systems under my direction. They have not been refereed.

## Convex geometry and probability

Two questions of Bárány motivate the first three papers. Which convex subset of a given body has the greatest affine surface area? How does that maximum determine the probability that a random sample is in convex position? [Bárány’s formula (3.1)](https://users.renyi.hu/~barany/cikkek/79.pdf#page=5) concerns the probability. [Bárány, Bureaux and Lund, Section 6, Question 1](https://arxiv.org/pdf/1610.06400#page=17) asks for a limit shape when every lattice polytope in the container is equally likely.

### Uniqueness of the maximal affine body in dimension three, and limit shapes of random points and lattice polytopes

Every convex body in three dimensions has a unique convex subset of largest affine surface area. This gives a common limit shape for two models of random polytopes.

[Paper](results/affine-surface-area-maximizer-3d/manuscript/affine-surface-area-maximizer-3d.pdf) · [Source and instructions](results/affine-surface-area-maximizer-3d/) · [Verification](results/affine-surface-area-maximizer-3d/verification/line-check.md)

### The maximal affine body of the four-dimensional cube

A computer-assisted argument for uniqueness in the four-dimensional cube and all sufficiently close convex containers. In the cube the area deficit has a sharp quadratic lower bound.

[Paper](results/affine-surface-area-maximizer-4-cube/manuscript/affine-surface-area-maximizer-4-cube.pdf) · [Source and instructions](results/affine-surface-area-maximizer-4-cube/) · [Verification](results/affine-surface-area-maximizer-4-cube/verification/line-check.md) · [Supplement](results/affine-surface-area-maximizer-4-cube/supplement/) · [Certificates](results/affine-surface-area-maximizer-4-cube/verification/certificates/)

### The limit law for random points in convex position

An asymptotic formula for the probability that every point of a uniform sample is a vertex, in every fixed dimension $d\ge 2$.

[Paper](results/barany-convex-position-limit/manuscript/barany-convex-position-limit.pdf) · [Source and instructions](results/barany-convex-position-limit/) · [Verification](results/barany-convex-position-limit/verification/line-check.md)

### The convex-position constant in high dimension

The expansion of the dimension-dependent constant through its additive constant term.

[Paper](results/convex-position-constant-high-dimension/manuscript/convex-position-constant-high-dimension.pdf) · [Source and instructions](results/convex-position-constant-high-dimension/) · [Verification](results/convex-position-constant-high-dimension/verification/line-check.md)

### Generic uniqueness of maximal affine bodies

In every dimension $d\ge3$, uniqueness holds on a dense $G_\delta$ set of convex bodies in the Hausdorff metric.

[Paper](results/generic-uniqueness-affine-maximizers/manuscript/generic-uniqueness-affine-maximizers.pdf) · [Source and instructions](results/generic-uniqueness-affine-maximizers/) · [Verification](results/generic-uniqueness-affine-maximizers/verification/line-check.md)

### The probability that Gaussian points are in convex position

A conditional asymptotic formula and fluctuation law for planar Gaussian samples, with numerical enclosures of the leading constant and a proposed first correction.

[Paper](results/gaussian-convex-position/manuscript/gaussian-convex-position.pdf) · [Source and instructions](results/gaussian-convex-position/) · [Verification](results/gaussian-convex-position/verification/line-check.md)

### Local and global large deviations for vertex counts of random polytopes in a ball

A proposed proof of the concentration exponent conjectured by [Calka and Schreiber](https://doi.org/10.1239/aap/1143936139), with a common local rate for independent and Poisson samples in every fixed dimension. A separate conditional result treats a positive fraction of vertices in dimension three.

[Paper](results/vertex-deviations-ball/manuscript/vertex-deviations-ball.pdf) · [Source and instructions](results/vertex-deviations-ball/) · [Verification](results/vertex-deviations-ball/verification/line-check.md) · [TRANSFER notes](results/vertex-deviations-ball/supplement/)

## Linear algebra and information theory

### Intervals of binary determinants and inverse entries

Every integer up to the maximum absolute determinant in either sign is realized after a logarithmic increase in matrix order.

[Paper](results/binary-determinant-intervals/binary-determinant-intervals.pdf) · [Source and instructions](results/binary-determinant-intervals/) · [Verification](results/binary-determinant-intervals/verification/line-check.md) · [Lean declarations](results/binary-determinant-intervals/DECLARATIONS.md)

### Sending a probability vector through noisy coordinates

The minimum digital alphabet for recovery with bounded disturbances and a prescribed exceptional mass.

[Paper](results/hybrid-channel-coding/noisy-coordinates-full.pdf) · [Source and instructions](results/hybrid-channel-coding/) · [Verification](results/hybrid-channel-coding/verification/line-check.md) · [Lean declarations](results/hybrid-channel-coding/DECLARATIONS.md)

## Verification and corrections

The written proofs are proposals for mathematical review. Their verification records explain the steps checked, external results used and limitations of the calculations. Numerical tests of individual identities have a narrower scope than a proof.

For papers with Lean proofs, the declaration index identifies the formal statements. Each project includes its toolchain and dependency manifest. A successful build checks the declarations under the listed axioms. Correspondence with the prose still requires reading the statements.

From the repository root, run `python3 -IB tools/check_references.py` with Python 3.10 or later to check the [local references](tools/check_references.py), including the lines linked from both Lean indexes. Each paper has separate instructions for its mathematical checks.

To report an error, [open an issue](https://github.com/1Tamez1/mathematical-results/issues/new) with the paper title, version, page and equation or theorem number. To cite a paper, give the author, title, manuscript date and a link pinned to the commit consulted.

The manuscripts, proofs and code are distributed under the [Apache License 2.0](LICENSE).

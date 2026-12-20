# The maximal affine body of the four-dimensional cube

Diego Tamez · 20 December 2026

[Paper](manuscript/affine-surface-area-maximizer-4-cube.pdf) · [LaTeX source](manuscript/main.tex) · [Verification record](verification/line-check.md)

For the cube $K=[-1,1]^4$, the paper gives the enclosure

$$
27.74524626463 < \max_{L\subseteq K}\Omega(L) < 27.74524626505
$$

for the maximum of generalized affine surface area. Theorems 1.1 and 1.2 concern uniqueness and quadratic stability in this cube. Theorem 1.3 extends uniqueness to all convex bodies sufficiently close in Hausdorff distance, without a symmetry assumption. The size of the neighborhood is existential. The argument leaves open uniqueness for an arbitrary four-dimensional container.

The [supplement](supplement/) gives the analytic estimates, the proof of the comparison and the finite covering argument. The [computational appendix](verification/certificates/) contains the coefficients, programs and original records for all seven stages. The [verification record](verification/line-check.md) distinguishes repeated calculations from archived runs.

## Reproduction

Compile the manuscript from this directory with `(cd manuscript && tectonic main.tex)`. The resulting file is `manuscript/main.pdf`.

Run `python3 -IB verification/certificates/check_records.py` to inspect the recorded results and repeat the short exact calculations. The [full procedure](verification/certificates/) also requires NumPy and a C++17 compiler. The independent [identity tests](verification/identity_tests.py) and [trial calculation](verification/trial_body_test.py) use NumPy and mpmath.

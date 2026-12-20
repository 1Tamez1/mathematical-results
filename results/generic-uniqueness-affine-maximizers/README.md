# Generic uniqueness of maximal affine bodies

Diego Tamez · 20 December 2026

[Paper](manuscript/generic-uniqueness-affine-maximizers.pdf) · [LaTeX source](manuscript/main.tex) · [Verification record](verification/line-check.md)

Theorem 1.1 concerns Baire category in the space of convex bodies. At a container with a unique maximizer, all choices of maximizers of converging containers converge to it. The paper also treats the relative problem in classes invariant under prescribed reflections.

The proof selects a maximizing body by its support function near the contacts. The [regularity supplement](../affine-surface-area-maximizer-4-cube/supplement/Lat-R2-Gauges.md) treats arbitrary containers. Its assertions R6–R8 supply the analytic input. The [contact and symmetry argument](../affine-surface-area-maximizer-4-cube/supplement/Lat-G1-Collars.md) gives further details.

## Reproduction

Compile the manuscript from this directory with `(cd manuscript && tectonic main.tex)`. The resulting file is `manuscript/main.pdf`.

Run `python3 verification/check_identities.py` with the Python standard library. The [checks](verification/check_identities.py) test the central chart formula, the weighted inequality and affine scaling.

# The probability that Gaussian points are in convex position

Diego Tamez · 20 December 2026

[Paper](manuscript/gaussian-convex-position.pdf) · [LaTeX source](manuscript/main.tex) · [Verification record](verification/line-check.md)

Let $P_n$ be the probability that all $n$ points of a nonsingular planar Gaussian sample are vertices of their hull. The proposed equivalent is

$$
P_n\sim K_*\left(\frac{2e\pi^2}{n^2}\right)^n,\qquad K_*=0.02233334122253040395217\ldots
$$

Theorems 1.1 and 1.2 use a [localization estimate](supplement/localization.md). The [ordered-edge calculation](supplement/closed-polygons.md) derives the limiting Gaussian integral. The [likelihood moment calculation](supplement/likelihood-moments.md) explains the need for restricting the integral to a neighborhood of the circle. The [inverse-power expansion](supplement/correction.md) gives a proposed derivation of the stronger uniform estimate required for the first correction. The manuscript keeps that estimate as a separate hypothesis.

## Reproduction

Compile the manuscript from this directory with `(cd manuscript && tectonic main.tex)`. The resulting file is `manuscript/main.pdf`.

Run `python3 verification/check_constants.py` with the Python standard library. The [interval calculation](verification/check_constants.py) uses [directed arithmetic](verification/directed.py) to enclose two constants. The analytic passage to the limit requires separate verification.

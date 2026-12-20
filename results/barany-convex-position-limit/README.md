# The limit law for random points in convex position

Diego Tamez · 20 December 2026

[Paper](manuscript/barany-convex-position-limit.pdf) · [LaTeX source](manuscript/main.tex) · [Verification record](verification/line-check.md)

Let $P_n(K)$ be the probability that $n$ independent uniform points in a convex body $K$ are all vertices of their convex hull. Let $A(K)$ be the largest affine surface area of a convex body contained in $K$. Theorem 1.1 gives a proposed proof of the limit conjectured by [Bárány, equation (3.1)](https://users.renyi.hu/~barany/cikkek/79.pdf#page=5).

$$
\lim_{n\to\infty} n^{2/(d-1)} P_n(K)^{1/n}
= c_d\,\frac{A(K)^{(d+1)/(d-1)}}{|K|}.
$$

Here $d\ge 2$ is fixed, $|K|$ denotes volume and $0<c_d<\infty$ depends only on the dimension. The planar value is $e^2/4$. The proof defines $c_d$ by an ordered pair of limits for points near a paraboloid. Theorem 1.2 bounds the probability with a closed restriction on the hull. It is the step needed to pass from the probability estimate to concentration on the maximizing bodies.

## Reproduction

Compile the manuscript from this directory with `(cd manuscript && tectonic main.tex)`. The resulting file is `manuscript/main.pdf`.

Run `python3 verification/check_identities.py` with the Python standard library. The [checks](verification/check_identities.py) test identities and finite inequalities used in the proof. The passage to the limit is analytic.

# The convex-position constant in high dimension

Diego Tamez · 20 December 2026

[Paper](manuscript/convex-position-constant-high-dimension.pdf) · [LaTeX source](manuscript/main.tex) · [Verification record](verification/line-check.md)

The [limit law](../barany-convex-position-limit/) defines $c_d$ for each fixed dimension. With $q=d-1$ and Euler's constant $\gamma$, Theorem 1.1 gives

$$
4\pi e\,c_{q+1}=q+5\log q+\log(\pi/4)-2\gamma+o(1).
$$

The limits are taken in order. First the number of points tends to infinity at fixed local tolerance, then the tolerance tends to zero, and finally the dimension tends to infinity. The estimate gives no error bound for a specified small dimension.

## Reproduction

Compile the manuscript from this directory with `(cd manuscript && tectonic main.tex)`. The resulting file is `manuscript/main.pdf`.

Run `python3 verification/check_identities.py` with NumPy and SciPy installed. The [checks](verification/check_identities.py) cover the normalizations, several integral identities and simulations of the local model.

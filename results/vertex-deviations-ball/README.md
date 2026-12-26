# Local and global large deviations for vertex counts of random polytopes in a ball

Diego Tamez · 26 December 2026 · Unrefereed preprint

[PDF](manuscript/vertex-deviations-ball.pdf) · [LaTeX](manuscript/main.tex) · [Proof and check record](verification/line-check.md) · [Supplementary notes](supplement/)

Let $V$ count hull vertices of independent uniform points in a solid Euclidean ball. Use a sample of size $N$ or a Poisson sample of mean $N$. Put $T=N^{(d-1)/(d+1)}$ for fixed $d\ge 2$. The proposed theorem gives a common rate function $I$ for the two laws, including the individual probabilities

$$
\log \Pr(V=k)=-T I(k/T)+o(T)
$$

uniformly on compact positive ranges of $k/T$. Equation (5) gives the concentration exponent proposed after Theorem 2 of [Calka and Schreiber (2006)](https://lmrs.univ-rouen.fr/sites/lmrs.univ-rouen.fr/files/styles/vertcontr.pdf#page=2). No claim of historical priority is made.

Sections 1–4 contain the rate argument. Section 5 separately derives a conditional relative equivalent for $N/k$ bounded in dimension three. It states the two extra asymptotic inputs explicitly. The supplementary research notes include the derivation of the volume tilt, with dependencies on the separate CELL programme. The onset of the estimates is implicit.

## Guide to the TRANSFER collection

- [T11](supplement/notes/TRANSFER-v11-Plane.md) studies planar conditioning. [T12](supplement/notes/TRANSFER-v12-Deletion.md) gives the uniform deletion bound.
- [T49](supplement/notes/TRANSFER-v49-ProportionalEquivalent.md) treats the three-dimensional proportional regime, including the first tail correction and coefficient extraction.
- [T50](supplement/notes/TRANSFER-v50-DeepCaps.md) and [T51](supplement/notes/TRANSFER-v51-Rate.md) give the localization and large-deviation arguments.
- [T60](supplement/notes/TRANSFER-v60-JointRate.md) treats the joint law of volume and vertex count. [T67](supplement/notes/TRANSFER-v67-AngularEntropy.md) treats unusually small counts.

## Reproduction

From this directory, run the following with Tectonic, Python 3 and GNU coreutils.

```sh
(cd manuscript && tectonic main.tex && mv main.pdf vertex-deviations-ball.pdf)
sha256sum -c verification/SHA256SUMS
python3 verification/check_identities.py
```

The paper and notes were developed with extensive AI assistance under the author's direction. Details and limitations are in the verification record.

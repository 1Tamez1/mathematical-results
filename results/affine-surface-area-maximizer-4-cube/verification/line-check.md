# Verification record for the four-dimensional cube

Equation numbers in the first column belong to the [paper](../manuscript/main.tex). Numbers in the other columns belong to the linked supplementary notes. This is a comparison of the argument with its supporting calculations. Several analytic inputs are long proofs in their own right. They have not been independently refereed or formalized.

| Location | Check and supporting argument |
|---|---|
| Theorem 1.1 and (2.1) | Compactness and upper semicontinuity give a maximizer. A ball excludes a thin maximizer. The stationarity condition follows directly from maximality. [J1](../supplement/J1-Stationary.md) establishes the contacts, symmetry and free regularity used later. |
| (2.2) | Multiplying the surface Jacobian by the fifth root of the curvature cancels the normal length and leaves the factor $p^{-3}$. The a.e. statement uses [S1](../supplement/S1-Stability.md). |
| (2.3)–(2.5) | Differentiating the determinant and the power of the gauge twice gives the trace square, negative trace of the square and mixed term. Two integrations by parts give the free density. The contact contributions are separate. |
| (3.1), Lemma 3.1 | Matched the homogeneous section, polynomial and nonpolynomial coefficients with [F20, §2](../supplement/F20-AxisEnd.md). The segment to the first face crosses the section exactly once. The leading term follows from $R^2$ asymptotic to $9s/4$. |
| (3.2) | [F20](../supplement/F20-AxisEnd.md) covers the axis end. [F21](../supplement/F21-TrialCheck.md) covers the sixteen other panels. The free pairing uses a radial primitive. The scalar discrepancy includes the mass of all eight contacts. |
| Lemma 4.1, (4.1)–(4.2) | [F17](../supplement/F17-RayCoercivity.md) gives the two expressions for the Hessian. [F22, (4)–(9)](../supplement/F22-FixedRoot.md) supplies the matrix inequalities and pressure errors. The trace bound gives 0.08. The final coefficient is 0.0064409, greater than 0.006. |
| Proposition 4.2, (4.5) | The construction uses continuation. The interior estimate, uniform weighted bounds and openness argument are in [F16, §§3–6](../supplement/F16-TrialContinuation.md) with the thresholds of [F19](../supplement/F19-TrialTolerances.md). Inversion at the ends and the stress criterion require [F15](../supplement/F15-TrialInverse.md). |
| (4.3)–(4.4) | Integrating the Hessian along feasible segments gives the factor 0.003. Dividing the weak error by 0.006 gives the energy bound. Squaring it before division by 0.012 gives an area gain below $5\cdot10^{-23}$. The spectral conclusion uses [J2, assertion J1](../supplement/J2-Critical.md). |
| Area enclosure | The vertex sum and mass calculation in [F27](../supplement/F27-Global.md) are reproduced by [mass.py](certificates/7-compact-region/mass.py). Dividing the scalar error by 2.4 and adding the area gain gives an error below $2.03\cdot10^{-10}$. |
| (5.1)–(5.3) | Compared the covariance normalization and Legendre transform with [F14, §§1–2](../supplement/F14-PressureError.md). The ratio exponents are $B/a$ and $B/(1+a)$. Inverting the two Hessian bounds gives the full target matrix interval. |
| (5.4)–(5.6), Lemma 5.1 | [F14, §§3–4](../supplement/F14-PressureError.md) gives the boundary estimates, vanishing pressure and four divergence terms. The flux exponent at a free face is positive. The vertex integral has exponent greater than $-1$. |
| Lemma 6.1, (6.1) | [F24](../supplement/F24-ExtremeRatios.md), [F25](../supplement/F25-EqualWeights.md) and [F26](../supplement/F26-Harmonic.md) distinguish extreme ratios, the strict neighborhood of equality and the physical axis region. The physical and weight coordinates differ. |
| (6.2) | Applying Hadamard to both matrices reduces the test to three diagonal entries. The eight weights multiplied by 125 give exponents 64, 16, 4 and 1 according to subset size. The ratio exponent becomes 10. |
| Compact remainder | [F27, parts A–D](../supplement/F27-Global.md) specifies all alternative tests, the transfer to the true stationary solution, rounding and subdivision. The [record check](certificates/check_records.py) confirmed all 54 final exits and reconstructed the totals. |
| Equality in Theorem 1.1 | The integral has nonpositive left side for a maximizer. Strictness is needed only near equal weights. Continuity along dual rays propagates equality. The vertex values fix the additive constant, as in [F23, §5](../supplement/F23-CompactTest.md). |
| Theorem 1.2 | [J2, (2)](../supplement/J2-Critical.md) applies with no moments and includes nonsmooth competitors. Compactness gives the global bound. A two-sided free perturbation excludes every smaller power. |
| Theorem 1.3 | Inclusions by dilates of the cube give convergence of maximizers. For two maximizers of the same perturbed container the wall distance is zero. [L1, (1)–(3)](../supplement/L1-Coalescence.md) would produce a nonzero vector in the full kernel. |
| Corollary 1.4 | Dividing the two [convex-position estimates](../../barany-convex-position-limit/) gives exponent $5/3$. The [lattice counting argument](../supplement/Lat-T1-Transfer.md) gives speed $n^{12/5}$. Both concern fixed tolerances. |

## Computational checks

The [reproduction instructions](certificates/) separate a check of the records from a complete rerun. The release checks reproduced the scalar, polynomial and mass calculations and both axis-end implementations.

A fresh run of [stage 2](certificates/2-trial/run.sh) on arm64 macOS with Python 3.12.16, NumPy 2.2.6 and Apple Clang 21.0.0 passed all sixteen panels. The [complete trial log](certificates/2-trial/recorded/trial.log) matched byte for byte, including the final line `verified 144909 7170 7711 4847226`. Its SHA-256 digest is `42683f6463db9befdcf3203f9b8016c6ab978f8eedbe0f1a1c393e682a9611ff`.

All nine final field files matched their expected SHA-256 digests. A partial rerun produced successful state lines for 24 of the 54 final blocks, including panel 15. The full totals quoted in the manuscript are from the archived computation.

With NumPy and mpmath installed, run `python3 identity_tests.py` and `python3 trial_body_test.py` from this directory. The first passed 24 checks, including the coefficient-dependent mass calculation. The second passed four checks using an independent evaluation on samples. Neither test establishes a uniform interval bound.

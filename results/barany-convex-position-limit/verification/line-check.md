# Line check for the limit-law manuscript

This record covers the mathematical manuscript as compiled on 20 December 2026. “Proof audit” means that the displayed claim was re-derived from the definitions and the preceding lines. “Citation check” means that the cited external result was matched to the stated use. The numerical script in this directory checks only the elementary identities listed in its header. None of these checks is a referee report or a formal verification.

| Location | Claim or step | Check | Outcome and repair |
|---|---|---|---|
| (1.1), (1.2) | Planar limit and previously known order estimate | Citation check against Bárány, *Sylvester's question* (1999) and *A note on Sylvester's four-point problem* (2001) | Bibliographic data and page ranges agree with the published records. These are used as prior results, not reproved here. |
| (1.3) | Main limit law for every convex body | Proof audit via Propositions 6.1 and 7.1 and the compactness argument in Section 8 | Follows from the two propositions and the existence of the constant. |
| (1.4) | Localized upper bound for a closed family of hulls | Proof audit in Section 8, using a finite Hausdorff cover | The finite-cover and nth-root argument is valid. |
| (2.1) | Identities for $a,p,b$ | Symbolic derivation and check_identities.py | Passed for dimensions 2 through 14. |
| (2.2), (2.3) | Support-function Hausdorff formula and volume formula for $P_n(K)$ | Definition check | Both are direct consequences of the support function and the uniform product measure. |
| Lemma 2.1 | Exposure characterization, openness, heredity, affine invariance | Proof audit | Strict separation gives the exposing normals. Openness follows by retaining the same strict inequalities. |
| Definition 2.2 and (2.4) | The common supporting body formulation $\mathcal W_n(L,\delta)$ | Definition check | The definition is consistent with the hull implication in (2.5). |
| (2.5) | A convex-position list whose hull is near $L$ belongs to $\mathcal W_n(L,\delta)$ | Proof audit | Take the hull itself as the supporting body and use the exposing normals. |
| Lemma 2.3 | Borel measurability of $\mathcal W_n$ and closed-family hull events | Proof audit using compact projections and continuity of finite convex hulls | Passed. The proof correctly uses a countable union of compact projections. |
| Proposition 2.5 | Box upper bound $ \lvert\mathcal C_n\cap S^n\rvert\le (B_d\lvert S\rvert n^{-a})^n$ | Proof audit of nested hull construction | Passed. The argument reduces to a cube and bounds each shell by the parallel-body estimate. |
| Lemma 2.6 | Linear growth of the volume of $P+tB$ | Fubini/line-section derivation | Passed. Projection volumes are uniformly bounded because all intermediate sets stay in a fixed ball. |
| Lemma 2.7 | Approximation of a finite hull by at most $r$ points | Carathéodory and support-function calculation re-derived | Passed. The $\delta^2/4$ support error gives the claimed $r^{-a}$ rate. |
| Lemma 3.1 | Convex graph charts cover the boundary | Convexity, ball containment, and compactness audit | Passed. The boundary left on chart rims is a lower-dimensional graph and has zero surface measure. |
| (3.2)--(3.4) | Area formula, Alexandrov expansion, and curvature formula | Citation check for Alexandrov differentiability and area formula, followed by coordinate calculation | The coordinate determinant calculation gives $\kappa=\det H/(1+\lvert\nabla\varphi\rvert^2)^{(q+2)/2}$. The cited differentiability and area results are standard external inputs. |
| Lemma 3.3 | Trace measure dominates $\operatorname{tr}H\,du$ and $F$ is integrable | Distributional second-difference argument and AM-GM | Passed. Fatou's lemma gives the measure domination and hence integrability. |
| Lemma 3.4 | Oscillation over a cube controlled by local trace mass | Convex spherical means and divergence theorem audit | Passed. The $q=1$ interpretation as two-point spherical means is covered. |
| Lemma 3.5 | Residual boundary boxes satisfy the $b$-power cost estimate | Hölder calculation checked symbolically and geometrically | Passed. Grid boxes have bounded overlap and the enlargement error can be made arbitrarily small. |
| (3.8)--(3.12) | Affine normalization and determinant identities | Direct determinant calculation and check_identities.py | Passed for random diagonal positive matrices and dimensions 1 through 7. |
| Lemma 3.7 | Normalized graph converges to a quadratic and supporting slopes are clamped | Alexandrov expansion and one-sided convexity inequalities | Passed. The $\eta^2/32$ tolerance yields the stated $\eta/2$ slope bound. |
| Definition 4.1 and (4.1) | Local configuration volume $V_k(\eta)$ | Definition and openness check | Passed. Nonemptiness follows from the quadratic identity. |
| Proposition 4.2 | Replication inequality and existence of $c_d$ | Cell replication re-derived, including the cross-cell margin | Passed. The margin at separation $4\eta t$ is $2\eta^2t^2>0$. The $V_0=1$ remainder case is included. |
| (4.2) | Quadratic identity $Q(v)-Q(u)-u\cdot(v-u)=\lvert v-u\rvert^2/2$ | check_identities.py with 5000 seeded samples | Passed. |
| Lemma 5.1 | Upper multinomial allocation bound | Stirling and multinomial expansion audited | Passed. The factors $e^{-a}$ cancel exactly. |
| Lemma 5.2 | Lower multinomial allocation bound | Choice $k_i/n\to m_i^b/\sum m_j^b$ and exponent calculation | Passed. The weighted product identity was also checked numerically. |
| Lemma 6.2 | Stability of supporting pairs under Hausdorff perturbation | Compactness/subsequence proof | Passed. Continuity of support functions gives the limiting supporting pair. |
| Proposition 6.1 | Local upper bound near a fixed convex set | Eight-step proof audit, including degenerate curvature tiles and residual boxes | Passed conditional on the cited Alexandrov and Vitali covering theorems. Parameter order is recorded in Remark 6.4. |
| Lemma 6.3 | Finite disjoint Vitali selection with eccentricity control | Greedy selection and tail-cover argument | Passed. The proof uses only boundedness and the stated diameter-volume bound. |
| Proposition 7.1 | Lower bound using interior tiles | Tile insertion and exclusion argument audited | Passed. The insertion is inside $\operatorname{int}L$, and the half-space intersection supplies the common supporting body. |
| Lemma 7.2 | Different tiles do not interfere | Coordinate margin, nearest-boundary argument, and disjoint chart pieces | Passed. The constants $5\eta$, $6\eta^2$, and $6\bar h^2$ are sufficient under the stated choices. |
| Corollary 8.1 | Upper semicontinuity of affine surface area and existence of a maximizer | Apply the two local bounds and compactness | Passed. The conclusion uses the positivity of $c_d$ proved in Proposition 4.2. |
| Theorem 1.2 | Localized probability bound | Measurability lemma, finite cover, and nth-root sum estimate | Passed. Empty families and zero affine surface area are treated separately. |
| Theorem 1.1 | Main limit law | Upper bound from Theorem 1.2 and lower bound from a maximizing body | Passed. Affine scaling is checked in the following remark. |
| Final planar remark | $c_2=e^2/4$ from the cited planar theorem and Valtr's triangle formula | Citation check and Stirling calculation | The manuscript explicitly says this value is imported from Bárány and is not independently derived. |

## External inputs and remaining limits

The proof uses Alexandrov's almost-everywhere second-order differentiability theorem, the area formula for Lipschitz graphs, Carathéodory's theorem, Blaschke's selection theorem, the standard Vitali selection lemma, and the classical affine-surface-area upper-semicontinuity theory. Their hypotheses are stated where used and the references are listed in the manuscript. They are not reproved in full. The numerical script does not check the geometric covering arguments, the limiting allocation estimates, or any asymptotic statement. The manuscript claims only the nth-root limit and the localized upper bound, with no rate or full asymptotic equivalent.

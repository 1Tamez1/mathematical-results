# Verification record

This record follows the final section and equation numbers in manuscript/main.tex. A calculation marked “re-derived” was checked from the definitions and preceding displayed formulas. The Python program in this directory supplies deterministic numerical evidence for selected identities. Numerical evidence is evidence and not proof. Results imported from another paper are identified as imported. No formal proof assistant was used.

| Location | Claim checked | Method and outcome |
|---|---|---|
| (1.1) | Planar limit normalization | Re-derived from the cited planar theorem. The triangle test in check_identities.py agrees with $`e^2/4`$ at the stated tolerance. |
| (1.2) | General limit-law normalization | Imported from Theorem 1.1 of [the limit law](../../barany-convex-position-limit/). The manuscript uses fixed $`d`$, then $`n\to\infty`$, normalization. |
| Theorem 1.1 and (1.3) | $`4\pi e c_{q+1}=q+5\log q+\log(\pi/4)-2\gamma+o(1)`$ | Re-derived from Theorem 2.2, (2.4), and the Stirling calculation. The final algebra was evaluated by the script for $`q=10^3,\ldots,10^6`$. |
| Corollary 1.2 and (1.4) | Euclidean-ball specialization | Re-derived using $`\Omega(B^d)=d\omega_d`$, the gamma-ratio expansion, and Theorem 1.1. The script checks $`d=10^4,10^5`$. |
| (2.1) | Gumbel density and tail identities | Checked by direct integration and integration by parts. The script obtains the Gumbel mean $`\gamma`$ to numerical tolerance. |
| (2.2) | Local witness inequalities | Checked directly from the strict inequalities and existential witnesses. The subsequent argument uses labelled Lebesgue volume. |
| Proposition 2.1 and (2.3) | Local formula for $`c_{q+1}`$ | Imported precisely from Definition 4.1 and Proposition 4.2 of [the limit law](../../barany-convex-position-limit/). The order is $`n\to\infty`$ at fixed $`\xi`$, taking the limsup or liminf first, and then $`\xi\downarrow0`$. |
| Theorem 2.2 and (2.4) | High-dimensional logarithmic asymptotic for both local limits | Lower bound is proved in Section 3 and upper bound in Sections 4--9. The proof does not assume equality of the two $`n`$-limits before taking $`\xi\downarrow0`$. |
| Stirling calculation after (2.4) | Conversion from (2.4) to (1.3) | Re-derived with $`\log\omega_q^{2/q}=\log(2\pi e/q)-q^{-1}\log(\pi q)+O(q^{-2})`$. The exponential remainder is $`O((\log q)^2/q)`$ after multiplication by $`q`$. |
| (3.1) | Lower-bound target | This is the lower-bound form of the target in Theorem 2.2. It is the quantity proved by Proposition 3.1 and the following sublist argument. |
| Proposition 3.1 and (3.2)--(3.5) | A sampled index is good with probability $`1-O(q^{-2})`$ | Steps 1--5 were re-derived. The active-index estimate (3.3), Gordon comparison (3.4), and moment formula (3.5) are all exposed. Gordon's theorem is imported from the cited references. |
| (3.6) | Lower finite-$`q`$ volume bound | Re-derived from the good-sublist probability, the law of large numbers, the label count, and $`dz=(R^2/q)\,dt`$. |
| Lower-bound conclusion after (3.6) | Limit $`-2(\log2+\gamma)`$ | Re-derived from $`m=q/2+C_T+o(1)`$, $`qA_{T,q}/m\to2A_T`$, $`\rho=q^{-3/2}`$, then $`\beta\uparrow(2eA_T)^{-1}`$ and $`T\to\infty`$. |
| (4.1) | Upper-bound parameters | Checked $`R\to0`$ at fixed $`q`$, $`S/R=q^{5/q}`$, $`\tau=R^2/q`$, and $`\lambda=n/r`$. |
| Proposition 4.1 and (4.2)--(4.4) | Finite convex-layer cover, width and spherical flux | Checked the construction and its four stated properties. The covering estimate used in the proof is attributed to Rogers. |
| Lemma 4.2 and (4.5)--(4.6) | Flux and proximal Lipschitz bounds | Re-derived first for smooth functions by the divergence theorem and then by convolution. Monotonicity of the subgradient gives (4.5), and the support gap gives (4.6). |
| Lemma 4.3 | Rogers-type cube cover and tree | Re-derived from the periodic grid, expected uncovered grid count, scaling, and a spanning tree of intersecting cover sets. |
| Lemma 4.4 and (4.7) | Rounded support function | Re-derived from the rounding errors and $`\epsilon/(2\eta)<1`$. |
| Lemma 4.5 and (4.8)--(4.9) | Prediction and greedy-cover counts | Re-derived from the parameter Lipschitz bounds, the integral increment over a ball, and the subset-count estimate. |
| Lemmas 5.1--5.3 and (5.1) | Class, continuity and contact characterization | Re-derived from the bounded convex class and lower-envelope definition. The contact identity is used after the finite-base approximation. |
| Proposition 5.4 | Poisson comparison | Re-derived from the finite-base limit and bounded convergence. Poisson convergence and contact continuity are used as stated, without formal verification. |
| Proposition 6.1 and (6.1)--(6.2) | Change-of-measure bound | The triangular-map calculation was checked term by term. The constants $`J`$, $`1-g_a(0)`$, and $`\int tg_a'`$ follow by integration by parts. |
| Lemma 7.1 and (7.1) | Unique empty-paraboloid simplex | Re-derived from strict convexity and general-position probability one. |
| Proposition 7.2 and (7.2)--(7.7) | Joint simplex law, determinant density and Mecke formula | Re-derived by the change of variables from $`(c,H)`$, the barycentric determinant, and Mecke's formula. The squared determinant moment is checked by Monte Carlo for $`q=3,5`$. |
| (7.8)--(7.9) | Empty-simplex events and large-$`q`$ mark approximation | Re-derived from the Poisson intensity and dominated convergence. |
| Lemmas 7.3--7.4 and (7.10)--(7.11) | Height and centre asymptotics | Re-derived by rotational invariance and the displayed density. The Gumbel mark integral and the $`r\lvert c\rvert^2`$ expression are tested numerically. |
| Proposition 8.1 and (8.1)--(8.3) | Local allocation rule, row and load budgets | Checked the barycentric rule, locality, load budget and expected cost in the order used by the proof. The overload discard step is probabilistic, not formal, verification. |
| Lemmas 8.2--8.4 and (8.4) | Locality, retained probability/cost and variance | Re-derived from the empty-simplex radius, Mecke's formula, covariance overlap, and Chebyshev. The two variance bases $`0.8b_0^2`$ and $`b_0^3\sqrt{b_0^2-0.16}`$ are checked by the script. |
| Proposition 9.1 and (9.1)--(9.2) | Final exponential moment bound | Re-derived from allocation, the pointwise convexity estimate, the width estimate, and spherical flux. The signs in the integrated estimate were checked before extending the integration domain. |
| Final proof of Theorem 2.2 | Upper bound and limit order | Re-derived by taking $`n\to\infty`$ at fixed $`q,\xi`$, then $`\xi\downarrow0`$, and finally $`q\to\infty`$. The factorial term $`(n!)^{1/n}\sim n/e`$ is included. |
| Section 10, ball proof | Affine surface area of the ball and gamma ratio | Holder's inequality, surface-area monotonicity, and total curvature are invoked with the cited convex-geometry references. The gamma-ratio expansion and final exponent were independently checked. |
| Section 10, final remark | Affine-isoperimetric comparison | Imported affine isoperimetric inequality, cited to Lutwak and Hug. This remark is not used in the proof of Theorem 1.1. |

## Verification run

On 20 December 2026, python3 verification/check_identities.py completed in under one minute with RESULT: all checks passed. It tests the planar normalization, the conversion to (1.3), simplex moments, a direct empty-simplex simulation, Gumbel and allocation identities, toy Poisson inequalities, the lower-bound integral, and the variance and cover bases. The tests use a fixed seed. They do not establish the analytic estimates, Proposition 2.1 imported from [the limit law](../../barany-convex-position-limit/), or the cited probabilistic and convex-geometric theorems.

## Scope and limitations

The theorem is conditional on Proposition 2.1, which is the local formula from [the limit law](../../barany-convex-position-limit/), and on the cited versions of Gordon's comparison theorem, Poisson convergence, Mecke's formula, and the convex-geometric inequalities. The proof gives no explicit threshold $`q_0`$, no rate in the $`o(1)`$, and no fixed-dimension numerical value of $`c_d`$. The manuscript makes no claim about a regime in which $`d`$ and $`n`$ grow together. The numerical program is not a substitute for refereeing or formal verification.

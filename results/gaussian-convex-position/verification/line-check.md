# Verification record

Theorems 1.1 and 1.2 assume the fixed-neighborhood estimate in Proposition 3.1. The [localization supplement](../supplement/localization.md) supplies a proposed argument for that estimate. Proposition 5.1 needs an additional uniform remainder bound. See the [expansion supplement](../supplement/correction.md), particularly Section 4. The numerical checks address only the arithmetic.

| Location | Claim | Check | Outcome and qualification |
|---|---|---|---|
| Theorem 1.1 | $P_n\sim K_*(2e\pi^2/n^2)^n$ | Traced (2.2), (2.4), localization, localized integrability, and mode-by-mode Gaussian integration. | Conditional on Proposition 3.1 and the stated binning approximation. |
| Theorem 1.2 | Conditional support-field limit and Fourier variances | Re-derived the bridge covariance and completed squares in the real orthonormal Fourier basis. | Supported at the central fluctuation scale under the same localization and localized integrability inputs. |
| Equation (2.1) | $g(x)=4xe^{-2x}$ | Direct polar-coordinate/Jacobian calculation for $f(z)=\pi^{-1}e^{-\lvert z\rvert^2}$. | Correct. |
| Equation (2.2) and Lemma 2.1 | Ordered-edge change of variables, including the last edge | Checked the triangular vertex-to-edge map, polar Jacobian, $x_i=nr_i/T$, angular sorting, and two Cartesian closing equations. | Correct away from null degeneracies. The closing edge has no extra integration factor. |
| Equation (2.3) | Definitions of $Y_n,C_n,L_n,H_n,V_n$ | Checked the scaling $Y_n=\sqrt n(z_i-u(\theta_i))$, radian derivative convention, and $dY_n=t\,dL_n$. | Correct after revision. All primes and derivatives are with respect to radians. |
| Density convention before (2.2) | Density notation $\delta_0(S_n)$ | Replaced the ambiguous event notation by $\rho_n(0)\mathbb E[\cdot\mid S_n=0]$. | Correct. It is not a probability of a measure-zero event. |
| Equation (2.4) | $\rho_n(0)=n/[\pi(3n/2-1)]$ | Fourier inversion of $(1+\lvert \xi\rvert^2/4)^{-3/2}$. | Correct. |
| Lemma 2.3 | Reference bridge covariance | Used Donsker's theorem, multivariate CLT, and local Fourier inversion after retaining a positive fraction of labels. | Analytic proof. Uniformity in the exact slice is stated at the level used by the leading argument. |
| Proposition 3.1 | Fixed-neighborhood localization | Re-derived the compact ordered-simplex variational bound, pointwise Gaussian radial inequality, shell allocation, and outlier contradiction. | The binning and tail estimates remain analytic inputs to be reviewed. |
| Proposition 3.2 and (3.1) | Localized $L^p$ integrability | Checked the block likelihood, exact finite jump, exponential mark margin, omitted-block closure density, compensated-process tail, and seam translation Jacobian. | Supports the localized bound. No global $L^p$ bound is claimed. |
| Remark 2.2 | Failure of unlocalized higher moments | Re-derived the perimeter inequality and the two-spike lower construction. | Explains why localization is necessary and is not used as a proof of the main equivalent. |
| Equation (4.1) | Limiting bridge integral | Combined (2.2), (2.4), 3.1 and 3.2 with dominated convergence. | Correct under the stated inputs. |
| Equation (4.2) | Higher-mode factor | Completed the square for one real coefficient using covariance matrix $\left(\begin{smallmatrix}1&1\\1&3/2\end{smallmatrix}\right)$. | One real coefficient gives the square root. The sine/cosine pair gives the product. |
| First harmonic | Translation factor | Used $h_{1,c}=a_1/\sqrt2$, $h_{1,s}=a_2/\sqrt2$, $da=2\,dh_{1,c}dh_{1,s}$, and $\int e^{-4h^2/3}dh=\sqrt{3\pi}/2$. | The whole first pair contributes $3\pi/2$. No additional factor $4$ occurs. |
| Equation (1.2) | Infinite product convergence | Used $D_k\ge(k^4+1)/6$, giving factors $1+O(k^{-2})$. | Correct. |
| Proposition 5.1 and (5.2) | First correction $b_1$ | Checked midpoint decomposition and Green-kernel contractions against the deterministic interval program. | Conditional only. The required uniform cumulant remainder is an explicit hypothesis. |
| Numerical value in 5.1 | Enclosure of $b_1$ | Ran `python3 check_constants.py`, using exact mark moments and directed rational intervals. | Encloses $-7.438423588674245333205<b_1<-7.438423588674245333204$. This checks arithmetic, not the asymptotic expansion. |
| Section 6 | Uniform support-field tightness and Hausdorff transfer | Used Fourier tail summability, continuity of the limiting path, short normal gaps on the localization event, and two directed Hausdorff bounds. | Supports the central fluctuation result under the same analytic inputs. |
| Bárány citation | Historical planar convex-position comparison | Checked the published title and pages. | I. Bárány, *Ann. Probab.* 27 (1999), 2020--2034. |

## Reproducibility

From this directory, run `python3 check_constants.py`. The run is deterministic and took about two seconds in the preparation environment. The script checks the displayed numerical intervals only. It does not formalize the ordered-edge map, localization, the exact density slice, or the cumulant remainder required for the conditional correction.

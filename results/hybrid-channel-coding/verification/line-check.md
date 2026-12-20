# Verification of the coding bounds

The [declaration index](../DECLARATIONS.md) follows the arguments of both papers. The links below identify the checks on the formulation of Theorem 1.

| Step | Check |
|---|---|
| Parameters | [The main declaration](../lean/Channel/Conclusion.lean) quantifies over dimensions first, then a comparison factor at least one, then the sensitivity, precision, noise and exception budget. The factor is uniform in the last four parameters. |
| Error | [The restatement](../lean/Statement.lean) prints the pointwise condition on the receiver. Its quantifier over admissible disturbances includes the boundary of the noise ball. |
| Prior | The order of the law and code quantifiers is the one in the paper. Testing a fixed code against all point masses would instead require success at every point. |
| Lower bound | [The finite converse](../lean/Channel/DirectCost.lean) and [the multiscale overlap inequality](../lean/Channel/DirectOverlap.lean) supply the obstruction. The [rate comparison](../lean/Channel/DirectRates.lean) uses the uniform measure. |
| Upper bound | [The finite family](../lean/Channel/Certified.lean) and [averaging over shifts](../lean/Channel/Average.lean) allow a choice for each prior. [The Borel construction](../lean/Channel/Borel.lean) treats measurability. |
| Positive exception budget | For $1\le k<r$ the image of the integer interval from $1$ to $k$ supplies the terms of the minimum. The additional value $N^{r-k}$ is inserted before taking that minimum. The outer maximum also includes $1$ and $N^r\delta^k$. |
| Degeneracies | The cases $k=0$ and $r\le k$ precede the exceptional cases. For positive noise and $p=0$ the all-points order applies. For $p=\delta=0$, a [single coordinate](../lean/Channel/ScalarZero.lean) and [several coordinates](../lean/Channel/Rays.lean) have different behavior. |
| Minimum | The conclusion uses `IsLeast` for the admissible alphabet sizes, so existence and attainment accompany the order inequalities. |

The release build completed with 2,975 jobs including dependencies. All 15 axiom reports in [Statement.lean](../lean/Statement.lean) listed only `propext`, `Classical.choice` and `Quot.sound`. These checks apply to the named formal results. They do not certify every informal explanation or establish priority. The separate [kernel replay program](../lean/Foundation.lean) is provided for further checking.

# Verification of the binary matrix results

The [declaration index](../DECLARATIONS.md) links the paper's intermediate claims to Lean. The comparisons below concern the principal conclusions. A successful build establishes the formal statements. The translation between those statements and the paper is a separate mathematical check.

| Step | Check |
|---|---|
| Maximum | Both restatements use the supremum of the natural absolute value of the determinant over all Boolean matrices of order $n$. The conversion sends true to one and false to zero. The identity matrix supplies a nonzero example. |
| Quantifiers | In the [signed statement](../lean/Statement.lean), $n\ge2$ and an arbitrary integer $D$ satisfying $\lvert D\rvert\le M(n)$ precede the existential witnesses. The matrix may depend on $D$. The second restatement replaces the maximum by any supplied binary matrix. |
| Order | The term added to $n$ is the natural ceiling of $10^{10}$ times the real natural logarithm. The proof of [the combined estimate](../lean/Proof/Combined.lean) reserves a coordinate for the negative sign and pads smaller orders with an identity block. |
| Inverse | The formal conclusion includes binary entries and determinant one. Thus the integral matrix is invertible over the integers. In the chosen indexing the required entry is in row $j$, column $s$. |
| Determinant | Expanding the matrix after replacing row $s$ by $e_j^\top$ leaves the $(s,j)$ cofactor, equal to the $(j,s)$ entry of the inverse. The restatements check both the updated binary entries and the determinant. |
| Same order | [The logarithmic gap estimate](../lean/Proof/Combined.lean) compares the maximum with the two initial intervals before increasing the order. The Hadamard comparison assumes an available Hadamard order no greater than $n+1$. |
| Smaller constant | The [second statement](../lean-sharper-constant/Statement.lean) assumes $0\le D\le M(n)$. The final [case split](../lean-sharper-constant/Constants/Stitch.lean) covers $2$ through $509$, $510$ through $65535$, and $n\ge65536$ without gaps. Its proof is supplied in Lean only. |
| Stored example | [Exact elimination](../examples/threshold.py) checked the 1,024 rows, 88,148 ones, $Uv=e_0$, $v_{1007}=2^{1024}$, $\det U=1$ and the determinant after row replacement. This checks one construction. |

The two `Statement.lean` files print the axioms of their principal declarations. The signed build completed with 3,195 jobs including dependencies. Its three displayed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The build for nonnegative targets completed with 3,397 jobs. The axiom report for `BD.Optim.below_nine` lists the same three axioms. Use the [reproduction commands](../README.md#reproduction) to inspect the statements and repeat the checks.

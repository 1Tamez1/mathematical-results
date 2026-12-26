# Proof map and verification record

26 December 2026 · Unrefereed. This is a dependency and consistency record. No independent line-by-line audit of the assembled article or machine-checked proof is claimed.

| Manuscript | Source and checks |
|---|---|
| Section 1, (1)–(5) | [T51](../supplement/notes/TRANSFER-v51-Rate.md). The normalization is by the expected-count scale, with fixed relative deviation and fixed dimension. Compare the conjecture following Theorem 2 of [Calka and Schreiber](https://doi.org/10.1239/aap/1143936139). The statement includes the case where the lower event is empty. |
| Section 2, (D1)–(D5) | [T12](../supplement/notes/TRANSFER-v12-Deletion.md). Deleting a label costs one power of hull volume. The insertion region supplies that power. The multiplicity bound and label argument from T1 are included in the text. |
| Section 3, (L1)–(L4) | [T50](../supplement/notes/TRANSFER-v50-DeepCaps.md). Empty caps are disjoint, while the enlarged covering caps may overlap. The subset count uses an assignment before dropping constraints. |
| Section 4, (6)–(10) | [T51](../supplement/notes/TRANSFER-v51-Rate.md). The layer height is held fixed as the sample size grows. The lower bound tilts the finite patch model. The exact mass uses a one-sided comparison and, for Poisson input, truncation of the total count. |
| Section 5 | [T49](../supplement/notes/TRANSFER-v49-ProportionalEquivalent.md). The label decomposition, substitution, tail estimate and half-count specialization are given in the article. The ball expansion and the tilted moment expansion are explicit hypotheses here. The notes use separate CELL inputs including P688, G689 and S702. Their complete proofs are outside this upload. |

## Checks performed

- Compared the 68 source notes byte for byte by SHA-256 with the internal admission record. The [manifest](SHA256SUMS) preserves those digests. File identity alone does not establish mathematical validity.
- Built the 11-page manuscript using Tectonic 0.15.0. Checked for missing glyphs, unresolved references and overfull boxes. Inspected extracted PDF text and page counts.
- Ran the repository reference checker and [finite consistency tests](check_identities.py). The tests cover scaling identities in dimensions 2 through 100, factorial and label factors, and a finite planar analogue of the label decomposition with sampling without replacement. They do not test large-deviation limits.

The original working notes preserve their local labels, internal cross-references and preliminary estimates. For proportional counts use T49 over earlier partial estimates. For the concentration theorem use the assembled article. The comparison with published work does not establish priority.

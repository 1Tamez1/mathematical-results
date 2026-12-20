import Constants.Stitch
/-! The smaller constant, restated using Mathlib definitions only. The `example`
is accepted only if `BD.Optim.below_nine` proves exactly this statement. Only
nonnegative targets `D` are covered. -/
open Matrix

/-- maximum |det| over n×n matrices with entries in {0,1}, written without project code. -/
noncomputable def maxDet01 (n : ℕ) : ℕ :=
  Finset.univ.sup fun a : Fin n → Fin n → Bool =>
    (Matrix.det (Matrix.of fun i j => if a i j then (1:ℤ) else 0)).natAbs

example {n : ℕ} (hn : 2 ≤ n) {D : ℤ} (h0 : 0 ≤ D) (hd : D ≤ (maxDet01 n : ℤ)) :
    let N := n + ⌈(8.9:ℝ) * Real.log (n:ℝ)⌉₊
    ∃ (U : Matrix (Fin N) (Fin N) ℤ) (s j : Fin N),
      (∀ i k, U i k = 0 ∨ U i k = 1) ∧ U.det = 1 ∧ U⁻¹ j s = D ∧
      (∀ i k, U.updateRow s (Pi.single j 1) i k = 0 ∨ U.updateRow s (Pi.single j 1) i k = 1) ∧
      (U.updateRow s (Pi.single j 1)).det = D :=
  (BD.Optim.below_nine hn).entry h0 hd

#print axioms BD.Optim.below_nine

import Proof
/-! Restatement of the transfer theorem using Mathlib definitions only.
The `example` is accepted only if `BD.Combined.interval` proves exactly this statement, with
every project definition unfolded by hand: 0/1 entries, the maximum |det| over all 0/1
matrices of order n, the order n + ⌈10^10 ln n⌉, det U = 1, the inverse entry, and the
row-replacement realisation. -/
open Matrix

/-- maximum |det| over n×n matrices with entries in {0,1}, written without project code. -/
noncomputable def maxDet01 (n : ℕ) : ℕ :=
  Finset.univ.sup fun a : Fin n → Fin n → Bool =>
    (Matrix.det (Matrix.of fun i j => if a i j then (1:ℤ) else 0)).natAbs

example {n : ℕ} (hn : 2 ≤ n) {D : ℤ} (hd : |D| ≤ (maxDet01 n : ℤ)) :
    let N := n + ⌈(10000000000:ℝ) * Real.log (n:ℝ)⌉₊
    ∃ (U : Matrix (Fin N) (Fin N) ℤ) (s j : Fin N),
      (∀ i k, U i k = 0 ∨ U i k = 1) ∧ U.det = 1 ∧ U⁻¹ j s = D ∧
      (∀ i k, U.updateRow s (Pi.single j 1) i k = 0 ∨ U.updateRow s (Pi.single j 1) i k = 1) ∧
      (U.updateRow s (Pi.single j 1)).det = D :=
  BD.Combined.interval hn hd

/-- the same, quantified over any 0/1 matrix A of order n instead of the maximum. -/
example {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i k, A i k = 0 ∨ A i k = 1)
    {D : ℤ} (hd : |D| ≤ |A.det|) :
    let N := n + ⌈(10000000000:ℝ) * Real.log (n:ℝ)⌉₊
    ∃ (U : Matrix (Fin N) (Fin N) ℤ) (s j : Fin N),
      (∀ i k, U i k = 0 ∨ U i k = 1) ∧ U.det = 1 ∧ U⁻¹ j s = D := by
  intro N
  have key : |A.det| ≤ (maxDet01 n : ℤ) := by
    let a : Fin n → Fin n → Bool := fun i k => decide (A i k = 1)
    have hA' : A = Matrix.of fun i j => if a i j then (1:ℤ) else 0 := by
      ext i k; rcases hA i k with h | h <;> simp [a, h]
    have := Finset.le_sup (f := fun a : Fin n → Fin n → Bool =>
      (Matrix.det (Matrix.of fun i j => if a i j then (1:ℤ) else 0)).natAbs) (Finset.mem_univ a)
    rw [hA', ← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr this
  obtain ⟨U, s, j, h1, h2, h3, -, -⟩ := BD.Combined.interval hn (hd.trans key)
  exact ⟨U, s, j, h1, h2, h3⟩

#print axioms BD.Combined.interval
#print axioms BD.Combined.gaps
#print axioms BD.Combined.distance

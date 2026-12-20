import Proof.MixedRadix

/-! Interpretation of the solution column as a primitive integral
kernel generator, including the target zero. -/
namespace BD
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

variable {n : ℕ} {U : Square n} {s : Fin n}

lemma source_column (det : U.det = 1) (s : Fin n) : U *ᵥ (U⁻¹).col s = pick s := by
  ext i
  have inv := U.mul_nonsing_inv (show IsUnit U.det by rw [det]; exact isUnit_one)
  change (U * U⁻¹) i s = _
  rw [inv,one_apply,pick,Pi.single_apply]

lemma solve_unit (det : U.det = 1) (z : Fin n → ℤ) (a : ℤ)
    (hz : U *ᵥ z = a • pick s) : z = a • (U⁻¹).col s := by
  have inv := U.nonsing_inv_mul (show IsUnit U.det by rw [det]; exact isUnit_one)
  rw [←one_mulVec z,←inv,←mulVec_mulVec,hz,mulVec_smul,pick,mulVec_single_one]

theorem column_kernel (det : U.det = 1) (src : U s = pick s) :
    U⁻¹ s s = 1 ∧
    ∀ z : Fin n → ℤ, (∀ i ≠ s, U i ⬝ᵥ z = 0) ↔ z = z s • (U⁻¹).col s := by
  have e := source_column det s
  constructor
  · have t := congrFun e s
    change U s ⬝ᵥ (U⁻¹).col s = pick s s at t
    simpa [src,pick] using t
  intro z
  constructor
  · intro h
    apply solve_unit det
    ext i
    change U i ⬝ᵥ z = _
    by_cases q : i=s
    · subst i; simp [src,pick]
    simp [h i q,pick,q]
  intro h i ne
  have t := congrFun e i
  change U i ⬝ᵥ (U⁻¹).col s = pick s i at t
  rw [h,dotProduct_smul,t]
  simp [pick,ne]

theorem replaced_column (det : U.det = 1) (s j : Fin n) :
    U.updateRow s (pick j) *ᵥ (U⁻¹).col s = U⁻¹ j s • pick s := by
  ext i
  change U.updateRow s (pick j) i ⬝ᵥ (U⁻¹).col s = _
  by_cases q : i=s
  · subst i; simp [pick]
  have e := congrFun (source_column det s) i
  change U i ⬝ᵥ (U⁻¹).col s = pick s i at e
  rw [updateRow_ne q,e]
  simp [pick,q]

theorem mixed_kernel {k D : ℕ} (L : List ℕ) (valid : Valid L k)
    (budget : cost L + 3 + 2*k ≤ n) (target : D < volume L) :
    ∃ (U : Square n) (s j : Fin n) (v : Fin n → ℤ), Binary U ∧ U.det = 1 ∧
      U s = pick s ∧ j ≠ s ∧ v = (U⁻¹).col s ∧ v s = 1 ∧ v j = D ∧
      (∀ z : Fin n → ℤ, (∀ i ≠ s, U i ⬝ᵥ z = 0) ↔ z = z s • v) ∧
      U.updateRow s (pick j) *ᵥ v = (D:ℤ) • pick s ∧
      ((∀ d ∈ L, 2 ≤ d) → ∑ i ∈ univ.erase j, |v i| ≤ 6*(D:ℤ)+2^(k+1)) := by
  obtain ⟨U,s,j,b,h,e,r,ne,_,_,_,l⟩ := mixed_radix L valid budget target
  obtain ⟨one,ker⟩ := column_kernel h r
  exact ⟨U,s,j,_,b,h,r,ne,rfl,one,e,ker,by rw [replaced_column h,e],l⟩

end
end BD


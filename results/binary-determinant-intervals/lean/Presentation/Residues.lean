import Presentation.Capacity

/-! Rounding a row in the lattice of the other rows. A single unimodular
completion, with no bound at all on its completing row, supplies bounded
rows attaining every determinant through a prescribed cofactor. -/
namespace Presentation.DetRange
open Matrix Finset
noncomputable section
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ} {s j : X}
    {B d : ℤ}

def translateRow (A : Matrix X X ℤ) (c : X → ℤ) := ∑ i, c i • A i

omit [DecidableEq X] in
lemma translate_entry (c : X → ℤ) (y : X) :
    translateRow A c y = ∑ i, c i * A i y := by
  simp [translateRow,Finset.sum_apply]

lemma translate_dot (c x : X → ℤ) (src : A *ᵥ x = pick s) :
    translateRow A c ⬝ᵥ x = c s := by
  have eq : translateRow A c = c ᵥ* A := by
    ext y
    rw [translate_entry]
    rfl
  rw [eq,← dotProduct_mulVec,src]
  simp [pick]

def Limits (A : Matrix X X ℤ) (s : X) (B : ℤ) :=
  ∀ i, i ≠ s → ∀ y, |A i y| ≤ B

lemma linear_error (sz : Limits A s B) (nn : 0 ≤ B)
    {r : X → ℤ} {m : ℤ} (zero : r s = 0)
    (bound : ∀ i, |r i| ≤ |m|) (y : X) :
    |∑ i, r i * A i y| ≤ |m| * (Fintype.card X * B) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ i ∈ (univ : Finset X), |r i * A i y| ≤ |m| * B := by
    intro i _
    by_cases v : i = s
    · subst i; rw [zero,zero_mul,abs_zero]
      exact mul_nonneg (abs_nonneg _) nn
    rw [abs_mul]
    exact mul_le_mul (bound i) (sz i v y) (abs_nonneg _) (abs_nonneg _)
  have e := sum_le_card_nsmul _ _ _ h
  simp only [card_univ,nsmul_eq_mul] at e
  exact e.trans (le_of_eq (by ring))

lemma scaled_row {W : ℤ} (det : A.det = 1) (sz : Limits A s B) (nn : 0 ≤ B)
    (nz : (A⁻¹) j s ≠ 0) (hd : |d| ≤ W * |(A⁻¹) j s|) :
    ∃ c : X → ℤ, c s = d ∧ ∀ y, |translateRow A c y| ≤ W + Fintype.card X * B := by
  let m := (A⁻¹) j s
  let c (i : X) := d * (A⁻¹) j i / m
  let r (i : X) := d * (A⁻¹) j i % m
  have p : m ≠ 0 := nz
  have eq (i : X) : m * c i + r i = d * (A⁻¹) j i := Int.mul_ediv_add_emod _ _
  have cs : c s = d := Int.mul_ediv_cancel d p
  have rs : r s = 0 := by
    have e := eq s
    rw [cs,mul_comm m] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  have rm (i : X) : |r i| ≤ |m| := by
    unfold r
    rw [abs_of_nonneg (Int.emod_nonneg _ p)]
    exact (Int.emod_lt_abs _ p).le
  refine ⟨c,cs,fun y => ?_⟩
  have id : m * translateRow A c y + ∑ i, r i * A i y =
      d * (1 : Matrix X X ℤ) j y := by
    rw [translate_entry,← A.nonsing_inv_mul (by rw [det]; exact isUnit_one),mul_apply,
      mul_sum,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc,← add_mul,eq, mul_assoc]
  have target : |m * translateRow A c y| ≤ |m| * (W + Fintype.card X * B) := by
    have z : |d * (1 : Matrix X X ℤ) j y| ≤ |m| * W := by
      rw [one_apply,mul_comm |m| W]
      split
      · rwa [mul_one]
      rw [mul_zero,abs_zero]
      exact (abs_nonneg d).trans hd
    rw [eq_sub_of_add_eq id,mul_add]
    exact (abs_sub _ _).trans (add_le_add z (linear_error sz nn rs rm y))
  rw [abs_mul] at target
  exact le_of_mul_le_mul_left target (abs_pos.mpr p)

lemma short_row (det : A.det = 1) (sz : Limits A s B) (nn : 0 ≤ B)
    (nz : (A⁻¹) j s ≠ 0) (hd : |d| ≤ |(A⁻¹) j s|) :
    ∃ c : X → ℤ, c s = d ∧ ∀ y, |translateRow A c y| ≤ 1 + Fintype.card X * B :=
  scaled_row (W:=1) det sz nn nz (by rwa [one_mul])

theorem short_determinant (det : A.det = 1) (sz : Limits A s B) (nn : 0 ≤ B)
    (nz : (A⁻¹) j s ≠ 0) (hd : |d| ≤ |(A⁻¹) j s|) :
    ∃ u : X → ℤ, (∀ y, |u y| ≤ 1 + Fintype.card X * B) ∧ (A.updateRow s u).det = d := by
  obtain ⟨c,h,bd⟩ := short_row det sz nn nz hd
  refine ⟨_,bd,?_⟩
  rw [translateRow,det_updateRow_sum,h,det,smul_eq_mul,mul_one]

end
end Presentation.DetRange


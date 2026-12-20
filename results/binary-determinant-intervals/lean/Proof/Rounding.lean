import Proof.Rectangular

/-! Centered integral rounding in the lattice argument. This realizes
the stronger height mentioned after the finite transfer theorem, even for a negative
cofactor, without assuming bounds on the completing row. -/
namespace BD
open Finset Matrix Presentation.DetRange
open scoped Classical
noncomputable section

lemma nearest_division (x m : ℤ) (nz : m ≠ 0) :
    ∃ c : ℤ, 2 * |x-m*c| ≤ |m| := by
  let c := x/m
  have e : m*c + x%m = x := Int.mul_ediv_add_emod _ _
  have p := Int.emod_nonneg x nz
  have t := Int.emod_lt_abs x nz
  by_cases a : 2 * (x%m) ≤ |m|
  · exact ⟨c,by rw [abs_of_nonneg (by omega)]; omega⟩
  rcases lt_or_gt_of_ne nz with h|h
  · rw [abs_of_neg h] at a t ⊢
    refine ⟨c-1,?_⟩
    rw [mul_sub,mul_one,abs_of_nonpos (by omega)]; omega
  rw [abs_of_pos h] at a t ⊢
  refine ⟨c+1,?_⟩
  rw [mul_add,mul_one,abs_of_nonpos (by omega)]; omega

variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ} {s j : X}
    {B d W : ℤ}

lemma centered_error (sz : Limits A s B) {r : X → ℤ} {m : ℤ}
    (zero : r s = 0) (bound : ∀ i, 2 * |r i| ≤ |m|) (y : X) :
    2 * |∑ i, r i * A i y| ≤ |m| * (((Fintype.card X:ℤ)-1)*B) := by
  have c : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨s⟩
  have size : ((univ.erase s).card:ℤ) = (Fintype.card X:ℤ)-1 := by
    simp [Int.natCast_sub (show 1 ≤ Fintype.card X from c)]
  rw [← add_sum_erase _ _ (mem_univ s),zero,zero_mul,zero_add]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℤ)≤2))
  rw [mul_sum]
  have term (i : X) (hi : i ∈ univ.erase s) : 2 * |r i * A i y| ≤ |m| * B := by
    rw [abs_mul,←mul_assoc]
    exact mul_le_mul (bound i) (sz i (mem_erase.mp hi).1 y) (abs_nonneg _) (abs_nonneg _)
  apply (sum_le_card_nsmul _ _ _ term).trans
  rw [nsmul_eq_mul,size]
  exact le_of_eq (by ring)

theorem centered_row (det : A.det = 1) (sz : Limits A s B)
    (nz : A⁻¹ j s ≠ 0) (hd : |d| ≤ W * |A⁻¹ j s|) :
    ∃ c : X → ℤ, c s = d ∧
      ∀ y, 2 * |translateRow A c y| ≤ 2*W + ((Fintype.card X:ℤ)-1)*B := by
  let m := A⁻¹ j s
  have g : m ≠ 0 := nz
  choose c u using (fun i => nearest_division (d*A⁻¹ j i) m g)
  let r (i : X) := d*A⁻¹ j i-m*c i
  have cs : c s = d := by
    have t : 2 * |d*m-m*c s| ≤ |m| := u s
    rw [mul_comm d,← mul_sub,abs_mul,← mul_assoc,mul_comm (2:ℤ),mul_assoc] at t
    have z := le_of_mul_le_mul_left (show |m| * (2*|d-c s|) ≤ |m| * 1 by simpa using t)
      (abs_pos.mpr g)
    have e : |d-c s| ≤ (0:ℤ) := by omega
    rw [abs_le] at e
    omega
  have rs : r s = 0 := by unfold r m; rw [cs,mul_comm d,sub_self]
  refine ⟨c,cs,fun y => ?_⟩
  have eq (i : X) : m*c i + r i = d*A⁻¹ j i := by unfold r; ring
  have id : m * translateRow A c y + ∑ i, r i * A i y =
      d * (1 : Matrix X X ℤ) j y := by
    rw [translate_entry,← A.nonsing_inv_mul (by rw [det]; exact isUnit_one),mul_apply,
      mul_sum,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc,← add_mul,eq,mul_assoc]
  have one : |d * (1 : Matrix X X ℤ) j y| ≤ W*|m| := by
    rw [one_apply]
    split
    · rwa [mul_one]
    rw [mul_zero,abs_zero]
    exact (abs_nonneg d).trans hd
  apply le_of_mul_le_mul_left _ (abs_pos.mpr g)
  have e := centered_error (r:=r) (m:=m) sz rs u y
  have z : |m * translateRow A c y| ≤ W*|m| + |∑ i, r i * A i y| := by
    rw [eq_sub_of_add_eq id]
    exact (abs_sub _ _).trans (add_le_add one le_rfl)
  rw [abs_mul] at z
  linarith only [e,z]

end
end BD


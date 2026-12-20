import Presentation.BoxPrism

/-! The transpose of the boundary on the source. It allows recursive
extension over cells while summing over actual facets only. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {m n k r d e i : ℕ} {S : Cells Y}

variable [Fintype Y]


def dual (S : Cells Y) (f : Y → Bit) (y : Y) :=
  ∑ z, if y ∈ S.up z then f z else 0

def baseBit (S : Cells Y) (y : Y) : Bit := if y ∈ S.base then 1 else 0

lemma dual_ext {f g : Y → Bit} {y : Y}
    (p : ∀ z, y ∈ S.up z → f z = g z) : dual S f y = dual S g y := by
  apply sum_congr rfl
  intro z _
  split
  · next e => exact p _ e
  rfl

lemma dual_zero {f : Y → Bit} {y : Y}
    (p : ∀ z, y ∈ S.up z → f z = 0) : dual S f y = 0 := by
  apply sum_eq_zero
  intro z _
  split
  · next e => exact p _ e
  rfl

lemma dual_ne {f : Y → Bit} {y : Y} (p : dual S f y ≠ 0) :
    ∃ z, y ∈ S.up z ∧ f z ≠ 0 := by
  by_contra! h
  exact p (dual_zero h)

lemma dual_low {y : Y} (p : S.dim y = 0) (f : Y → Bit) : dual S f y = 0 :=
  dual_zero fun _ t => by have := S.rises t; omega

lemma dual_apply (S : Cells Y) (f g : Y → Bit) :
    (∑ y, dual S f y * g y) = ∑ z, f z * act S.up g z := by
  simp only [dual,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [act,mul_sum]

lemma dual_atom (S : Cells Y) (f : Y → Bit) (x : Y) :
    dual S f x = ∑ z, f z * act S.up (atom x) z := by
  simp [dual,atom_act]

lemma dual_twice (S : Cells Y) (f : Y → Bit) (x : Y) : dual S (dual S f) x = 0 := by
  rw [dual_atom,dual_apply]
  apply sum_eq_zero
  intro z _
  change f z * (∑ w ∈ S.up z, ∑ v ∈ S.up w, atom x v) = 0
  rw [S.square,mul_zero]

lemma dual_base (S : Cells Y) (x : Y) : dual S (baseBit S) x = 0 := by
  rw [dual_atom]
  simp only [baseBit,ite_mul,zero_mul,one_mul,← sum_filter]
  simpa only [mem_filter,mem_univ,true_and,filter_mem_eq_inter,univ_inter,act]
    using S.ends (atom x)

lemma dual_sum (S : Cells Y) (f : Y → ι → Bit) (x : Y) (a : Finset ι) :
    (∑ z ∈ a, dual S (fun y => f y z) x) = dual S (fun y => ∑ z ∈ a, f y z) x := by
  unfold dual
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  split <;> simp_all

end
end Presentation.Mesh

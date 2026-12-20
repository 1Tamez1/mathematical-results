import Presentation.BoxProduct

/-! A product rule for the sum of the two composites with the boundary. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {Z : Type*} {S : Cells Y} {T : Cells Z}
variable {P H : ℕ → Y → Finset Y} {Q K : ℕ → Z → Finset Z}
variable {M A : Y → Finset Y} {N B : Z → Finset Z}
variable {k l d e : ℕ}

def difference (S : Cells Y) (M : Y → Finset Y) (f : Y → Bit) (y : Y) :=
  act S.up (act M f) y + act M (act S.up f) y

lemma grid_formula (S : Cells Y) (T : Cells Z) (M : Y → Finset Y)
    (N : Z → Finset Z) (f : Y × Z → Bit) (y : Y) (z : Z) :
    difference (S.prod T) (cross M N) f (y,z) =
    (∑ b ∈ N z, difference S M (fun a => f (a,b)) y) +
    ∑ a ∈ M y, difference T N (fun b => f (a,b)) z := by
  change act (both S T) _ _ + act (cross M N) (act (both S T) f) _ = _
  rw [both_apply,cross_apply]
  simp only [cross_apply,both_apply,sum_add_distrib]
  have swap (U V : Y → Finset Y) :
      (∑ a ∈ U y, ∑ c ∈ V a, ∑ b ∈ N z, f (c,b)) =
        ∑ b ∈ N z, ∑ a ∈ U y, ∑ c ∈ V a, f (c,b) := by
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [swap S.up M,show (∑ b ∈ T.up z, ∑ a ∈ M y, ∑ c ∈ N b, f (a,c)) =
          ∑ a ∈ M y, ∑ b ∈ T.up z, ∑ c ∈ N b, f (a,c) from sum_comm]
  have sw : (∑ a ∈ M y, ∑ b ∈ N z, ∑ c ∈ S.up a, f (c,b)) =
      ∑ b ∈ N z, ∑ a ∈ M y, ∑ c ∈ S.up a, f (c,b) := sum_comm
  rw [sw]
  simp only [difference,act,sum_add_distrib]
  ac_rfl

lemma Motion.same (p : Motion S P H) (i : ℕ) (f : Y → Bit) (y : Y) :
    difference S (P i) f y = 0 := by
  rw [difference,p.commute,cancel]

lemma prod_commute (p : Motion S P H) (q : Motion T Q K)
    (i j : ℕ) (f : Y × Z → Bit) (v : Y × Z) :
    difference (S.prod T) (cross (P i) (Q j)) f v = 0 := by
  rcases v with ⟨y,z⟩
  simp [grid_formula,p.same,q.same]

lemma prod_start (p : Motion S P H) (q : Motion T Q K)
    (i : ℕ) (f : Y × Z → Bit) (v : Y × Z) :
    difference (S.prod T) (cross (H (i+1)) (Q i)) f v =
      act (cross (P i) (Q i)) f v + act (cross (P (i+1)) (Q i)) f v := by
  rcases v with ⟨y,z⟩
  simp only [grid_formula,q.same,sum_const_zero,add_zero,cross_apply]
  simp only [difference,p.path,sum_add_distrib]
  unfold act
  exact congrArg₂ (·+·) sum_comm sum_comm

lemma prod_end (p : Motion S P H) (q : Motion T Q K)
    (i : ℕ) (f : Y × Z → Bit) (v : Y × Z) :
    difference (S.prod T) (cross (P (i+1)) (K (i+1))) f v =
      act (cross (P (i+1)) (Q i)) f v + act (cross (P (i+1)) (Q (i+1))) f v := by
  rcases v with ⟨y,z⟩
  simp only [grid_formula,p.same,sum_const_zero,zero_add,cross_apply]
  simp only [difference,q.path,sum_add_distrib]
  rfl

end
end Presentation.Mesh

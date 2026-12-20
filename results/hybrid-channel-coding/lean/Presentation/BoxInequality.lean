import Presentation.BoxGrid

/-! A separate mesh in every degree, with an explicit constant and
exact cutoff for meshes longer than the target line. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {S : Cells Y} {n m k : ℕ} {R : ℕ → ℕ} {g D : ℕ → ℝ} {β : Y → ℝ}

def uniformCost (k : ℕ) (g : ℕ → ℝ) (R : ℕ → ℕ) :=
  ∑ i ∈ range (k+1), g i * (R (i+1):ℝ)^(k-i)

def discount (n : ℕ) (R : ℕ → ℕ) (i : ℕ) : ℝ :=
  if n < R i ∧ 0 < i then 0 else ((R i : ℝ)^i)⁻¹

def errorCost (n k : ℕ) (D : ℕ → ℝ) (R : ℕ → ℕ) :=
  ∑ i ∈ range (k+1), D i * discount n R i

def ByDegree [Fintype Y] (S : Cells Y) (β : Y → ℝ) (D : ℕ → ℝ) :=
  ∀ i, ∑ z ∈ univ.filter (fun z => S.dim z = i), β z ≤ D i

lemma sum_limit [Fintype Y] (t : Depth S k) (p : ByDegree S β D) :
    (∑ z, β z * weight S R n z) ≤ errorCost n k D R := by
  have b : ∀ i ∈ univ, S.dim i ∈ range (k+1) :=
    fun i _ => mem_range.mpr (Nat.lt_succ_of_le (t i))
  rw [← sum_fiberwise_of_maps_to b]
  apply sum_le_sum
  intro i _
  calc
    _ = ∑ z ∈ univ.filter (fun z => S.dim z = i), β z * discount n R i := by
      exact sum_congr rfl fun z a => by rw [← (mem_filter.mp a).2]; rfl
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (p i) (by unfold discount; split <;> positivity)

lemma sum_light (hg : ∀ i, 0 ≤ g i) :
    Light k g (fun i => (R i:ℝ)) (uniformCost k g R) := by
  intro i a
  exact single_le_sum (f:=fun i => g i * (R (i+1):ℝ)^(k-i))
    (fun j _ => mul_nonneg (hg j) (by positivity)) (mem_range.mpr (Nat.lt_succ_of_le a))

abbrev Box (n k : ℕ) := Tuple (PathCell n) k

theorem overlap_bound [Fintype X] [Nonempty X]
    {F : Box n k → Co X} {β : Box n k → ℝ}
    (scale : Scales R m) (hm : 0 < m) (h : Sends (grid n k) F)
    (q : Covered (grid n k) F (price (grid n k) g β))
    (hg : ∀ i, 0 ≤ g i) (hb : ∀ z, 0 ≤ β z) (p : ByDegree (grid n k) β D) :
    1 ≤ factor (2*k) k * (uniformCost k g R + errorCost n k D R) := by
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let d := grids n scale k
  have v : 0 ≤ uniformCost k g R :=
    sum_nonneg fun i _ => mul_nonneg (hg i) (by positivity)
  have f := multiple d.law (fun t => (d.count t).mesh scale.mono)
    (d.sparse scale.pos) (grid_degree n k) (grid_depth n k) h q hg v (sum_light hg) hb
  exact f.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (sum_limit (grid_depth n k) p))
      (by unfold factor; positivity))

end
end Presentation.Mesh

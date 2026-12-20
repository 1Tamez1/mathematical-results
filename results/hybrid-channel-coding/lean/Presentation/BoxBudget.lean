import Presentation.BoxDilute

/-! A quantitative lower bound in terms of the uniform allowance
and the exceptional mass of a particular set of rounding maps. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {S : Cells Y} {F G : Y → Co X} {d k l : ℕ} {a b : ℝ}

variable {P H : ℕ → Y → Finset Y}

variable {R g : ℕ → ℝ} {β : Y → ℝ}
variable [Fintype Y]

def factor (d k : ℕ) := (d+1:ℝ)^k * (k+2 : ℝ)^2

lemma MeshSize.limit (e : MeshSize S P H R k) (t : Depth S k)
    (u : ∀ i, 0 ≤ g i) (ha : 0 ≤ a) (w : Light k g R a) (v : ∀ z, 0 ≤ β z) (y : Y) :
    charge S P H (price S g β) y ≤ (k+2:ℝ)^2 * (a + spent S P H β) := by
  have b := spent_nonneg S P H v
  have d : (S.dim y:ℝ) ≤ k := by exact_mod_cast t y
  unfold charge
  refine (add_le_add (e.projection t u w v y) (mul_le_mul (add_le_add d le_rfl)
    (e.sweep t u ha w v y) (by exact sum_nonneg fun z _ => add_nonneg (u _) (v _))
    (by positivity))).trans ?_
  have h : (0:ℝ) ≤ k:= by positivity
  apply sub_nonneg.mp
  rw [show (k+2:ℝ)^2 * (a + spent S P H β) -
      (a + spent S P H β + (k+1:ℝ)*(k*a + spent S P H β)) =
      (3*k+3:ℝ)*a + ((k:ℝ)^2 + 3*k+2)*spent S P H β by ring]
  positivity

theorem Motion.estimate [Fintype X] [Nonempty X] (h : Motion S P H)
    (e : MeshSize S P H R k) (degree : Degree S d) (depth : Depth S k)
    (p : Sends S F) (q : Covered S F (price S g β))
    (u : ∀ i, 0 ≤ g i) (ha : 0 ≤ a) (w : Light k g R a) (v : ∀ z, 0 ≤ β z) :
    1 ≤ factor d k * (a + spent S P H β) := by
  obtain ⟨y,c⟩ := h.obstruction e.toSteps degree depth p q
  rw [factor,mul_assoc]
  exact c.trans (mul_le_mul_of_nonneg_left (e.limit depth u ha w v y) (by positivity))

end
end Presentation.Mesh

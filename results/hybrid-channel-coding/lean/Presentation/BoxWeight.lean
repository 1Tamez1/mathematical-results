import Presentation.BoxMove

/-! The dimension-dependent bound before averaging. A common upper bound
for all the charges below does not depend on the input cardinality. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {S : Cells Y} {F G : Y → Co X} {d k l : ℕ} {a b : ℝ}

variable {P H : ℕ → Y → Finset Y}

def charge (S : Cells Y) (P H : ℕ → Y → Finset Y) (w : Y → ℝ) (y : Y) :=
  (∑ z ∈ P (S.dim y) y, w z) + (S.dim y+1 : ℝ) * (∑ z ∈ H (S.dim y) y, w z)

structure Steps (S : Cells Y) (P H : ℕ → Y → Finset Y) : Prop where
  same : ∀ {i y z}, z ∈ P i y → S.dim z = S.dim y
  one : ∀ {i y z}, z ∈ H i y → S.dim z + 1 = S.dim y

def Depth (S : Cells Y) (k : ℕ) := ∀ y, S.dim y ≤ k

lemma Depth.below (q : Depth S k) (F : Y → Co X) : Below S F k :=
  fun y u => ((q y).not_gt u).elim

variable [Fintype X] [Nonempty X] {w : Y → ℝ}

def Covered (S : Cells Y) (F : Y → Co X) (w : Y → ℝ) :=
  ∀ y, mass (S.dim y+1) (F y) ≤ w y

lemma Steps.covered (e : Steps S P H) (q : Covered S F w) :
    Covered S (move S P H F) (charge S P H w) := by
  intro y
  unfold move charge
  refine (mass_add _ _ _).trans (add_le_add ?_ ?_)
  · refine (mass_sum _ _ F).trans (sum_le_sum (fun z t => ?_))
    rw [← e.same t]
    exact q z
  exact (mass_cob _ _).trans (mul_le_mul_of_nonneg_left
    ((mass_sum _ _ F).trans (sum_le_sum fun z t => by rw [← e.one t]; exact q z))
      (by positivity))

theorem Motion.obstruction [Fintype Y] (h : Motion S P H) (e : Steps S P H)
    (degree : Degree S d) (depth : Depth S k) (p : Sends S F) (q : Covered S F w) :
    ∃ y, 1 ≤ (d+1 : ℝ)^k * charge S P H w y := by
  obtain ⟨y,c⟩ := (h.sends p).overlap (depth.below _) degree
  exact ⟨y,c.trans (mul_le_mul_of_nonneg_left (e.covered q y) (by positivity))⟩

end
end Presentation.Mesh

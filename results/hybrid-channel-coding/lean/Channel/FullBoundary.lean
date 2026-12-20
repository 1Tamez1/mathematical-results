import Channel.FullCriterion
import Channel.StarOrders

/-! The complete noise threshold for the minimum number of tags in
codimension one and at the three-cube plateau. The equality in the
speed bound is allowed. The packing endpoint is excluded. -/
namespace Channel.Saturation
open Finset Presentation.Mesh MeasureTheory Channel.Packing Channel.Digital
open scoped Classical
noncomputable section

variable {n m r k M : ℕ} {a b h L ε δ : ℝ} {C : RealCode r k M L}

theorem floor (l : 1 ≤ L) (t : 0 < ε) (v : ε < 1/2) (d : 0 < δ)
    (o : 0 < k) (j : k ≤ r) (z : M = perAxis ε ^ (r-k))
    (p : ∀ B, UniformBudget r k L ε δ 0 B → M ≤ B) :
    M ≤ Domain.Mvol r k L ε δ 0 ∧
    (Domain.Mvol r k L ε δ 0 = M ↔ Allows L ε δ) ∧
    (Matches r k L ε δ M ↔ Allows L ε δ) := by
  rcases le_or_gt 1 ((perAxis ε:ℝ)*(2*δ)) with h|h
  · rw [z]
    exact Saturation.exact l t v d o j h
  have b := cheap t l d.le h.le
  have a : AllPoints r k L ε δ M := by
    rw [z]
    exact upper j l t (by linarith) b
  have g := transfer t d.le l a p
  exact ⟨g.2.2.1.ge,iff_of_true g.2.2.1 b,iff_of_true g b⟩

theorem one_less (l : 1 ≤ L) (t : 0 < ε) (v : ε < 1/2) (d : 0 < δ)
    (o : 0 < k) :
    let q := perAxis ε
    q ≤ Domain.Mvol (k+1) k L ε δ 0 ∧
    (Domain.Mvol (k+1) k L ε δ 0 = q ↔ Allows L ε δ) ∧
    (Matches (k+1) k L ε δ q ↔ Allows L ε δ) := by
  apply floor l t v d o (by omega) (by simp)
  rintro B ⟨C,c⟩
  exact Crossing.uniform_code (by omega) c l t d

theorem three (l : 1 ≤ L) (u : 1/4 ≤ ε) (v : ε < 1/2) (d : 0 < δ) :
    let P := δ < 1/2 ∧ 4*δ ≤ 1 + L*(4*ε-1)
    4 ≤ Domain.Mvol 3 1 L ε δ 0 ∧
    (Domain.Mvol 3 1 L ε δ 0 = 4 ↔ P) ∧ (Matches 3 1 L ε δ 4 ↔ P) := by
  have t : 0 < ε := by linarith
  have g : perAxis ε = 2 := by
    rw [perAxis,Nat.ceil_eq_iff (by decide)]
    have q : 0 < 2*ε := by linarith
    rw [lt_div_iff₀ q,div_le_iff₀ q]
    push_cast
    constructor <;> linarith
  have s : 4 = perAxis ε ^ (3-1) := by rw [g]; decide
  have y := floor (r:=3) (k:=1) l t v d (by decide) (by decide) s
    (fun _ q => GuardCut.volume l t.le v d q)
  have f : Allows L ε δ ↔ δ < 1/2 ∧ 4*δ ≤ 1 + L*(4*ε-1) := by
    unfold Allows
    rw [g]
    dsimp only
    push_cast
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  rw [f] at y
  exact y

end
end Channel.Saturation

import Presentation.SlotBridge
import Mathlib.Tactic.FieldSimp

/-! Rescale a real grid witness to satisfy both physical resource
constraints. The loss is independent of every precision parameter. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}
variable {p K W D R Y : ℝ}
variable {M : ℕ} {x η : ℝ}

def conversion (k : ℕ) (η : ℝ) := 20*(2*(k:ℝ)+3)/η

def improvement (k : ℕ) (η ε x : ℝ) := η * ε * x / (2*(2*(k:ℝ)+3))

lemma conversion_low (k : ℕ) (a : 0 < η) (e : η ≤ 1) : 1 ≤ conversion k η := by
  rw [conversion,le_div_iff₀ a]
  linarith [Nat.cast_nonneg (α:=ℝ) k]

lemma converted (k : ℕ) (a : 0 < η) :
    2*(5*ε)*x = conversion k η * improvement k η ε x := by
  unfold conversion improvement
  have t : 0 < 2*(k:ℝ)+3 := by positivity
  field_simp
  ring

lemma from_window (a : 0 < η) (e : η ≤ 1) (v : 0 < ε) (d : 0 < δ)
    (u : n*ε ≤ 2) (c : 0 < x) (t : x ≤ extent k δ) (b : 0 < j)
    (z : η * x^j ≤ p * (L * extent k δ)^j) :
    improvement k η ε x * n * δ ≤ 1 ∧
    (improvement k η ε x * n * δ)^j ≤ L^j * p := by
  have f : 0 < extent k δ := by unfold extent; positivity
  have h : 0 < improvement k η ε x := by unfold improvement; positivity
  have w : improvement k η ε x * n * δ * extent k δ = η*x*(n*ε)/2 := by
    unfold improvement extent
    have := (by positivity : 0 < 2*(k:ℝ)+3)
    field_simp
  have l : improvement k η ε x * n * δ * extent k δ ≤ η*x := by
    rw [w]
    linarith [mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ η*x)]
  refine ⟨le_of_mul_le_mul_right (l.trans ?_) f,?_⟩
  · rw [one_mul]
    exact (mul_le_of_le_one_left c.le e).trans t
  apply le_of_mul_le_mul_right _ (pow_pos f j)
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) l j).trans ?_
  rw [mul_pow]
  rw [mul_pow L] at z
  exact ((mul_le_mul_of_nonneg_right (pow_le_of_le_one a.le e b.ne')
    (pow_nonneg c.le j)).trans z).trans_eq (by ring)

end
end Presentation.Mesh

import Channel.RationalSignal

/-! An exact arithmetic test of the entire nonflat device, including
simultaneous noise endpoints. Here the number of survivors is read
from the packet, and the correctness assertion is uniform over the noise. -/
namespace Channel.Arithmetic
open Presentation.Mesh Finset Evaluation

variable {n B s k m r S : ℕ} {d e : ℚ} {L : ℝ} {x : Fin (k+m) → ℚ}

def UnitPoint (x : Fin r → ℚ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1

def Near (e : ℚ) (x y : Fin r → ℚ) :=
  ∀ i, x i ≤ y i + e ∧ y i ≤ x i + e

lemma unit_over {v : Fin r → ℚ} (u : UnitPoint v) : Cube (over v) := by
  intro i
  simp only [over]
  exact_mod_cast u i

lemma near_over (e : ℚ) (x y : Fin r → ℚ) : Within e (over x) (over y) ↔ Near e x y := by
  simp only [Within,Near,over,← Rat.cast_add,Rat.cast_le]

lemma disturbed {v w : Fin r → ℚ} (a : ∀ i, |w i| ≤ d) :
    Within d (over v) (over (v+w)) := by
  apply (near_over _ _ _).mpr
  intro i
  obtain ⟨l,u⟩ := abs_le.mp (a i)
  rw [Pi.add_apply]
  constructor <;> linarith

theorem roundtrip (b : 0 < B) (t : 0 < n) (f : 0 < d) (a : 1 ≤ n*e)
    (h : Bank S (k+m)) (u : UnitPoint x)
    (g : s ≤ (packet n B s k m h x).1.2.2.2ᶜ.card)
    (w : Fin k → ℚ) (v : ∀ i, |w i| ≤ d) :
    Near e x (out d (packet n B s k m h x) (emit n B s d h x + w)) := by
  apply (near_over _ _ _).mp
  rw [out_over,← packet_over]
  apply decoded s b t (by exact_mod_cast f) (by exact_mod_cast a) h (unit_over u)
  · change s ≤ (actual n k m h (over x)).2.2ᶜ.card
    rw [input_over]
    exact g
  rw [← emit_over]
  exact disturbed v

end Channel.Arithmetic

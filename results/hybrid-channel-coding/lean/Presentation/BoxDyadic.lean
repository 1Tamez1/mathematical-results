import Presentation.BoxVolume
import Mathlib.Data.Real.Archimedean

/-! Monotone, nested choices of the mesh sizes without taking any
fractional power. A larger exponent enforces a smaller mesh. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {w a U p Z : ℝ} {k i j s t l e f : ℕ}

structure Slack (w U a : ℝ) : Prop where
  wp : 0 < w
  small : w ≤ 1
  up : 0 < U
  spare : U < a

def trial (w U : ℝ) (s e : ℕ) := U * (w * 2^e)^s

structure Last (w U a : ℝ) (s e : ℕ) : Prop where
  fits : trial w U s e ≤ a
  fails : a < trial w U s (e+1)

lemma Slack.dyadic (h : Slack w U a) (u : 0 < s) : ∃ e, Last w U a s e := by
  have v := h.wp
  have z := h.up
  obtain ⟨b,t⟩ := exists_nat_gt (a / U / w)
  have f : a < U * (w * 2^b) := by
    have d : (b:ℝ) < 2^b := by exact_mod_cast (Nat.lt_two_pow_self (n:=b))
    rw [mul_comm w,← div_lt_iff₀' z,← div_lt_iff₀ v]
    exact t.trans d
  have j : 1 ≤ w * 2^b := by
    exact le_of_not_gt fun x => (mul_lt_of_lt_one_right z x).not_ge (h.spare.trans f).le
  have q : ∃ l, a < trial w U s l :=
    ⟨b,f.trans_le (mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_right₀ j u) z.le)⟩
  have r : trial w U s 0 ≤ a := by
    rw [trial,pow_zero,mul_one]
    exact (mul_le_of_le_one_right z.le (pow_le_one₀ v.le h.small)).trans h.spare.le
  have y := Nat.find_spec q
  have g : Nat.find q ≠ 0 := fun c => r.not_gt (c ▸ y)
  exact ⟨Nat.find q - 1,le_of_not_gt (Nat.find_min q (by omega)),
    by rw [Nat.sub_add_cancel (by omega)]; exact y⟩

lemma Slack.lower (h : Slack w U a) (v : Last w U a s e) (u : Last w U a t f)
    (c : t ≤ s) : e ≤ f := by
  by_contra! p
  have z := h.up
  have d := h.wp
  have b : 1 ≤ w * 2^(f+1) := by
    by_contra! m
    exact u.fails.not_ge ((mul_le_of_le_one_right z.le
      (pow_le_one₀ (by positivity) m.le)).trans h.spare.le)
  exact u.fails.not_ge ((mul_le_mul_of_nonneg_left
    ((pow_le_pow_right₀ b c).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) p) d.le) s))
    z.le).trans v.fits)

end
end Presentation.Mesh

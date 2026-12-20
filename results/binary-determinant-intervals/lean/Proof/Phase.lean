import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The Fourier factor of one fair bit and its quantitative decay. -/
namespace BD.Fair
open Finset Real
open scoped Classical
noncomputable section

variable {p : ℕ} [NeZero p]

def phase (a : ZMod p) : ℂ := (1 + ZMod.stdAddChar a) / 2
def radius (a : ZMod p) : ℕ := min a.val (-a).val

lemma euler (x : ℝ) :
    (1+Complex.exp (2*(x:ℂ)*Complex.I))/2 =
    (Real.cos x:ℂ)*Complex.exp (x*Complex.I) := by
  rw [Complex.ofReal_cos,Complex.cos,div_mul_eq_mul_div,add_mul,
    ←Complex.exp_add,←Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero]
  rw [show (x:ℂ)*Complex.I + x*Complex.I = 2*x*Complex.I by ring,add_comm]

lemma phase_norm (a : ZMod p) : ‖phase a‖ = |cos (π*a.val/p)| := by
  have t : 2*(π:ℂ)*Complex.I*a.val/p =
      2*((↑(π*a.val/p:ℝ)):ℂ)*Complex.I := by push_cast; ring
  rw [phase,ZMod.stdAddChar_apply,ZMod.toCircle_apply,t,euler,norm_mul,
    Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

@[simp] lemma phase_zero : phase (0 : ZMod p) = 1 := by
  rw [phase,AddChar.map_zero_eq_one]; norm_num

lemma phase_neg (a : ZMod p) : ‖phase (-a)‖ = ‖phase a‖ := by
  by_cases z : a=0
  · simp [z]
  haveI : NeZero a := ⟨z⟩
  have t : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have eq : π*((-a).val:ℝ)/p = π - π*a.val/p := by
    rw [ZMod.val_neg_of_ne_zero,Nat.cast_sub (ZMod.val_lt a).le]
    field_simp
  rw [phase_norm,phase_norm,eq,cos_pi_sub,abs_neg]

lemma phase_short (a : ZMod p) (h : 2*a.val ≤ p) :
    ‖phase a‖ ≤ exp (-2*(a.val/(p:ℝ))^2) := by
  have t : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have r : 2*(a.val:ℝ) ≤ p := by exact_mod_cast h
  have u : π*a.val/(p:ℝ) ≤ π/2 := by
    rw [div_le_div_iff₀ t (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left r pi_pos.le]
  have z : 0 ≤ π*a.val/(p:ℝ) := by positivity
  rw [phase_norm,abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],u⟩)]
  apply (cos_le_one_sub_mul_cos_sq (show |π*a.val/(p:ℝ)| ≤ π by
    rw [abs_of_nonneg z]; linarith [pi_pos])).trans
  apply le_trans _ (add_one_le_exp _)
  have := pi_pos
  exact le_of_eq (by field_simp; ring)

lemma phase_decay (a : ZMod p) : ‖phase a‖ ≤ exp (-2*(radius a/(p:ℝ))^2) := by
  by_cases z : a=0
  · simp [z,radius]
  haveI : NeZero a := ⟨z⟩
  have v := ZMod.val_neg_of_ne_zero a
  have u := ZMod.val_lt a
  rcases le_total a.val (-a).val with h|h
  · rw [radius,min_eq_left h]; exact phase_short a (by omega)
  rw [radius,min_eq_right h,←phase_neg]
  exact phase_short _ (by omega)

lemma phase_le (a : ZMod p) (ne : a ≠ 0) : ‖phase a‖ ≤ exp (-2/(p:ℝ)^2) := by
  have z : 1 ≤ radius a :=
    le_min (Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr ne))
      (Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr (neg_ne_zero.mpr ne)))
  have g : (1:ℝ) ≤ radius a := by exact_mod_cast z
  apply (phase_decay a).trans
  rw [exp_le_exp,div_pow,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)

end
end BD.Fair

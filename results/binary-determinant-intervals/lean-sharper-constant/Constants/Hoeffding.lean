import Constants.Vary
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Sharp bounded-difference exponent for stochastic integer rounding. -/
namespace BD.Optim.Discrepancy
open Real Matrix Module Finset Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false

lemma stationary_lower {f g : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (inc : Monotone g) (zero : g 0 = 0) (t : ℝ) : f 0 ≤ f t := by
  have ct : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  rcases lt_trichotomy t 0 with l|e|r
  · obtain ⟨x,hx,u⟩ := exists_hasDerivAt_eq_slope f g l ct.continuousOn (fun a _ => hd a)
    have a := (inc hx.2.le).trans_eq zero
    rw [u,div_le_iff₀ (sub_pos.mpr l)] at a;linarith
  · rw [e]
  obtain ⟨x,hx,u⟩ := exists_hasDerivAt_eq_slope f g r ct.continuousOn (fun a _ => hd a)
  have a := zero.symm.trans_le (inc hx.1.le)
  rw [u,le_div_iff₀ (sub_pos.mpr r)] at a;linarith

theorem bernoulli {p : ℝ} (a : 0 ≤ p) (b : p ≤ 1) (t : ℝ) :
    (1-p)*exp (-p*t) + p*exp ((1-p)*t) ≤ exp (t^2/8) := by
  let Z (x : ℝ) := 1-p+p*exp x
  have pos (x : ℝ) : 0 < Z x := by
    rcases eq_or_lt_of_le a with e|h
    · simp [Z,←e]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr b) (mul_pos h (exp_pos x))
  have dz (x : ℝ) : HasDerivAt Z (p*exp x) x :=
    ((Real.hasDerivAt_exp x).const_mul p).const_add (1-p)
  let f (x : ℝ) := x^2/8 + p*x - log (Z x)
  let g (x : ℝ) := x/4 + p - p*exp x / Z x
  have df (x : ℝ) : HasDerivAt f (g x) x := by
    convert ((((hasDerivAt_pow 2 x).div_const 8).fun_add
      ((hasDerivAt_id' x).const_mul p)).fun_sub ((dz x).log (pos x).ne')) using 1
    unfold g;norm_num;ring
  have inc : Monotone g := by
    have dg (x : ℝ) : HasDerivAt g
        (1/4 - (p*exp x*Z x-p*exp x*(p*exp x))/Z x^2) x :=
      (((hasDerivAt_id' x).div_const 4).add_const p).fun_sub
        (((Real.hasDerivAt_exp x).const_mul p).div (dz x) (pos x).ne')
    apply monotone_of_hasDerivAt_nonneg dg
    intro x
    change 0 ≤ 1/4 - (p*exp x*Z x-p*exp x*(p*exp x))/Z x^2
    rw [sub_nonneg,div_le_iff₀ (pow_pos (pos x) 2)]
    linarith only [sq_nonneg (Z x-2*(p*exp x))]
  have z : Z 0 = 1 := by simp [Z]
  have low := stationary_lower df inc (by simp [g,z]) t
  simp only [f,z,log_one,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_div,zero_add,sub_zero] at low
  calc
    _ = exp (-p*t)*Z t := by
      rw [show (1-p)*t = -p*t + t by ring,exp_add]
      unfold Z;ring
    _ ≤ _ := by
      rw [←log_le_log_iff (mul_pos (exp_pos _) (pos t)) (exp_pos _),
        log_mul (exp_pos _).ne' (pos _).ne',log_exp,log_exp]
      linarith

def lottery (x : ℝ) : Law Bool where
  mass b := if b then Int.fract x else 1-Int.fract x
  nn b := by
    cases b
    · exact sub_nonneg.mpr (Int.fract_lt_one _).le
    exact Int.fract_nonneg _
  total := by simp

def choose (x : ℝ) (b : Bool) : ℤ := if b then ⌊x⌋+1 else ⌊x⌋
def err (x : ℝ) (b : Bool) := (choose x b:ℝ) - x

theorem integer_mgf (x t : ℝ) :
    (lottery x).E (fun b => exp (err x b*t)) ≤ exp (t^2/8) := by
  have e : err x false = -Int.fract x := by
    simp only [err,choose,Int.fract,Bool.false_eq_true,if_false];ring
  have u : err x true = 1-Int.fract x := by
    simp only [err,choose,Int.fract,Int.cast_add,Int.cast_one,if_true];ring
  simpa only [Law.E,lottery,Fintype.sum_bool,Bool.false_eq_true,if_false,if_true,e,u,add_comm]
    using bernoulli (Int.fract_nonneg x) (Int.fract_lt_one x).le t

end
end BD.Optim.Discrepancy

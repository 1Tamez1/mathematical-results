import Constants.TenCut

/-! Local costs for both the full and prefix support tests. -/
namespace BD.Optim.Ten
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n s v q : ℕ}

lemma short_linear (h : 65536 ≤ n) (vs : v ≤ s) {c : ℝ}
    (hc : 0 ≤ c) {b : ℝ} (hq : b*n ≤ q)
    (pay : 14.5 + 2*(s:ℝ) ≤ 4.975*b*c*s)
    (tail : single (noise h) s ≤ exp (-(c*((noise h).a*s)))) :
    (n.choose s : ℝ)*((n.choose v : ℝ)*(single (noise h) s)^q) ≤ exp (-14.5*log (n:ℝ)) := by
  let r := noise h
  apply le_trans (times_exp (by positivity) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (single_nn _ _) _))
    (choose_raw (by omega : 8192≤n) s) (times_exp (by positivity) (pow_nonneg (single_nn _ _) _) (choose_raw (by omega : 8192≤n) v)
      (pow_to_exp (single_nn _ _) tail _)))
  rw [exp_le_exp]
  have x : 0 ≤ log (n:ℝ) := by linarith [base_log h]
  have v' : (v:ℝ) ≤ s := by exact_mod_cast vs
  have p := mul_le_mul_of_nonneg_right hq
    (mul_nonneg hc (mul_nonneg (noise h).pos (Nat.cast_nonneg (α:=ℝ) s)))
  linarith only [p, mul_le_mul_of_nonneg_right v' x, mul_le_mul_of_nonneg_right pay x,
    congrArg (fun y : ℝ => b*c*s*y) (noise_eq h)]




lemma pass_one_cost (h : 65536 ≤ n) (hs : 6 ≤ s) (sm : s < firstPass n) (vs : v ≤ s)
    (hq : 0.6*(n:ℝ) ≤ q) (hl : s < 16 → 0.96*(n:ℝ) ≤ q) :
    (n.choose s : ℝ)*((n.choose v : ℝ)*(single (noise h) s)^q) ≤ exp (-14.5*log (n:ℝ)) := by
  let r := noise h
  have a : 0 ≤ r.a*s ∧ 1160*(r.a*s) ≤ s :=
    ⟨mul_nonneg r.pos (by positivity),by
      linarith only [mul_le_mul_of_nonneg_right (noise_small h) (Nat.cast_nonneg (α:=ℝ) s)]⟩
  have lo : (6:ℝ) ≤ s := by exact_mod_cast hs
  by_cases small : s < 16
  · have u : (s:ℝ) ≤ 16 := by exact_mod_cast small.le
    exact short_linear h vs (by norm_num : (0:ℝ) ≤ 0.98) (hl small)
      (by linarith) (single_taylor r s (by norm_num) (by linarith) (by nlinarith [a.1,a.2]))
  have l : (16:ℝ) ≤ s := by exact_mod_cast le_of_not_gt small
  rcases le_or_gt (s:ℝ) 22 with u|u
  · exact short_linear h vs (by norm_num : (0:ℝ) ≤ 0.98) hq
      (by linarith) (single_taylor r s (by norm_num) (by linarith) (by nlinarith [a.1,a.2]))
  rcases le_or_gt (s:ℝ) 80 with l|m
  · exact short_linear h vs (by norm_num : (0:ℝ) ≤ 0.91) hq
      (by linarith) (single_taylor r s (by norm_num) (by linarith) (by nlinarith [a.1,a.2]))
  rcases le_or_gt (s:ℝ) 200 with l|m'
  · exact short_linear h vs (by norm_num : (0:ℝ) ≤ 0.8) hq
      (by linarith) (single_taylor r s (by norm_num) (by linarith) (by nlinarith [a.1,a.2]))
  rcases le_total (r.a*s) 0.3 with z|z
  · exact short_linear h vs (by norm_num : (0:ℝ) ≤ 0.7) hq
      (by linarith) (single_taylor r s (by norm_num) (by linarith) (by nlinarith [a.1,a.2]))
  unfold firstPass at sm
  rcases le_total (r.a*s) 1 with g|g
  · exact middle h vs (by omega) hq z g
  exact dense_cut h vs (by omega) hq g

end
end BD.Optim.Ten

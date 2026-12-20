import Constants.TenPass

/-! Conditional union bound at the three support thresholds. -/
namespace BD.Optim.Ten
open Real Matrix Module Finset Submodule Presentation.DetRange Flip Fast
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n s v q : ℕ}
variable {A : Square n} [NeZero n]

lemma first_bad (h : 65536 ≤ n) (b : Binary A) :
    (model (noise h) n).prob (fun w => ¬Regular (draw A w) (Iio (cut h)) (firstPass n) 16)
      ≤ error n := by
  apply le_trans (Law.prob_mono _ (fun _ e => small_witness e))
  apply le_trans _ (union_cost h)
  apply unseen_bound (noise h) b (Iio (cut h)) (by decide) (by unfold firstPass; omega)
    (q:=60*n/100+1) (by rw [Fin.card_Iio]; unfold firstPass; simp only [cut]; omega)
    (exp_pos _).le
  intro s v hs sm vs
  have a : 60*(n:ℝ) ≤ 100*((60*n/100+1:ℕ):ℝ) := by
    exact_mod_cast (show 60*n ≤ 100*(60*n/100+1) by omega)
  exact pass_one_cost h (by omega) sm vs (by linarith) (by intro; omega)

lemma second_bad (h : 65536 ≤ n) (b : Binary A) :
    (model (noise h) n).prob (fun w => Regular (draw A w) (Iio (cut h)) (firstPass n) 16 ∧
        ¬Regular (draw A w) (Iio (cut h)) (secondPass n) 18) ≤ error n := by
  apply (bootstrap (noise h) b _ (L:=16) (l:=3) (by decide) (by decide) (q:=52*n/100)
    (s:=n/8) (m:=firstPass n) (by rw [Fin.card_Iio]; simp only [cut]; omega)).trans
  apply le_trans _ (union_cost h)
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  apply le_trans _ (le_mul_of_one_le_left (by positivity) a)
  apply le_trans _ (le_mul_of_one_le_left (by positivity) a)
  exact mul_le_mul_of_nonneg_left (pass_two_cost h) (by positivity)

lemma third_bad (h : 65536 ≤ n) (b : Binary A) :
    (model (noise h) n).prob (fun w => Regular (draw A w) (Iio (cut h)) (secondPass n) 18 ∧
        ¬Regular (draw A w) (Iio (cut h)) (widePass n) 24) ≤ error n := by
  apply (bootstrap (noise h) b _ (L:=18) (l:=7) (by decide) (by decide) (q:=315*n/1000)
    (s:=n/3) (m:=secondPass n) (by rw [Fin.card_Iio]; simp only [cut]; omega)).trans
  apply le_trans _ (union_cost h)
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  apply le_trans _ (le_mul_of_one_le_left (by positivity) a)
  apply le_trans _ (le_mul_of_one_le_left (by positivity) a)
  exact mul_le_mul_of_nonneg_left (pass_three_cost h) (by positivity)

lemma rank_bad (h : 65536 ≤ n) (b : Binary A) :
    (model (noise h) n).prob (fun w => Regular (draw A w) (Iio (cut h)) (widePass n) 24 ∧
      (draw A w).det ≠ 0 ∧ ¬deficiency (draw A w) (deficit n)) ≤ error n := by
  have le : (1:ℝ) ≤ 2^dial n := one_le_pow₀ (by norm_num)
  apply (adaptive_bound (noise h) b (cut h) (dial_estimates h).2.2.1
    (m:=widePass n) (L:=24) (by simp only [widePass,cut]; omega) le).trans
  apply le_trans _ (union_cost h)
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  apply le_trans _ (le_mul_of_one_le_left (by positivity) a)
  exact mul_le_mul_of_nonneg_left (rank_cost h) (by positivity)

end
end BD.Optim.Ten

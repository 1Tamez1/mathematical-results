import Constants.FastLocal
import Constants.FastWindow

/-! A larger second pass supported by six rather than four pivots. -/
namespace BD.Optim.Fast
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ} [NeZero n] {A : Square n}

lemma pass_two_cost (h : 65536 ≤ n) :
    (n.choose (n/4) : ℝ) * ((n.choose (n/4) : ℝ) *
      (allowance (noise h) 6 (firstPass n))^(44*n/100)) ≤ exp (-22*log (n:ℝ)) := by
  let r := noise h
  have v : (2/7) * log (n:ℝ) ≤ r.a*firstPass n := by
    have wh : (n:ℝ) ≤ 28*firstPass n := by
      exact_mod_cast (show n ≤ 28*firstPass n by unfold firstPass; omega)
    have z : r.a * n = 8 * log (n:ℝ) := noise_eq h
    linarith only [z,mul_le_mul_of_nonneg_left wh r.pos]
  have x := base_log h
  have y : exp (-(r.a*firstPass n)) ≤ 3/64 := by
    rw [←log_le_log_iff (exp_pos _) (by norm_num),log_exp,
      show (3/64:ℝ) = ((4/3)*2^4)⁻¹ by norm_num,log_inv,
      log_mul (by norm_num) (by norm_num),log_pow]
    push_cast
    linarith [log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)]
  have e : allowance r 6 (firstPass n) ≤ exp (-2.77) := by
    have small : (1/16:ℝ) ≤ exp (-2.77) := by
      rw [← log_le_iff_le_exp (by norm_num),show (1/16:ℝ) = (2^4)⁻¹ by norm_num,
        log_inv,log_pow]
      push_cast;linarith [log_two_gt_d9]
    apply le_trans _ small
    unfold allowance
    linarith only [(decay r _).trans y]
  have cb := choose_bar (show n/4 ≤ n by omega) (by norm_num) four
  have nn := pow_nonneg (allowance_nn r 6 (firstPass n)) (44*n/100)
  apply le_trans (times_exp (by positivity) (mul_nonneg (Nat.cast_nonneg _) nn) cb
    (times_exp (by positivity) nn cb (pow_to_exp (allowance_nn _ _ _) e _)))
  rw [exp_le_exp]
  have up : 4*((n/4:ℕ):ℝ) ≤ n := by exact_mod_cast (show 4*(n/4) ≤ n by omega)
  have dn : 439*(n:ℝ) ≤ 1000*((44*n/100:ℕ):ℝ) := by
    exact_mod_cast (show 439*n ≤ 1000*(44*n/100) by omega)
  linarith [x5800 h]
def error (n : ℕ) := 2*exp (-18*log (n:ℝ))

lemma union_cost (h : 65536 ≤ n) :
    (n:ℝ) * (n * ((n*n+1 : ℝ) * exp (-22*log n))) ≤ error n := by
  have hp := npos h
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have e : (n*n+1:ℝ) ≤ 2*(n*n:ℝ) := by nlinarith
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e (exp_pos _).le) hp.le) hp.le)
  unfold error
  rw [show -18*log (n:ℝ) = 4*log n + -22*log n by ring,exp_add,
    show 4*log (n:ℝ) = (4:ℕ)*log (n:ℝ) by norm_num,exp_nat_mul,exp_log hp]
  exact le_of_eq (by ring)


def protectedWidth (n : ℕ) := n/32+1

lemma quick_small (h : 65536 ≤ n) (b : Binary A) :
    (model (noise h) n).prob (fun w => unseen (draw A w) univ (protectedWidth n) 3)
      ≤ 2*error n := by
  let μ := model (noise h) n
  let U := fun w => ∃ S : Finset (Fin n), S.card = 3 ∧
    ∃ q : Place, Hidden (FieldAt q) (draw A w) S univ
  let V := fun w => unseen (draw A w) univ (protectedWidth n) 4
  apply le_trans (b:=μ.prob (fun w => U w ∨ V w))
  · apply μ.prob_mono
    rintro w ⟨S,hs,sz,q⟩
    by_cases sm : S.card=3
    · exact Or.inl ⟨S,sm,q⟩
    exact Or.inr ⟨S,by omega,sz,q⟩
  apply (μ.or_le _ _).trans
  rw [two_mul]
  apply add_le_add
  · apply ((patterns (noise h) b 3).trans (triple_cost h)).trans
    unfold error
    exact (exp_monotone (by linarith [base_log h] : -20*log (n:ℝ) ≤ -18*log n)).trans
      (le_mul_of_one_le_left (exp_pos _).le (by norm_num))
  apply le_trans _ (union_cost h)
  apply unseen_bound (noise h) b univ (by decide) (by unfold protectedWidth; omega)
    (q:=96*n/100+1) (by rw [card_univ,Fintype.card_fin]; unfold protectedWidth; omega)
    (exp_pos _).le
  intro s v hs sm vs
  have qp : 0.96*(n:ℝ) ≤ ((96*n/100+1:ℕ):ℝ) := by
    have a : 96*(n:ℝ) ≤ 100*((96*n/100+1:ℕ):ℝ) := by
      exact_mod_cast (show 96*n ≤ 100*(96*n/100+1) by omega)
    linarith
  exact pass_one_cost h hs (by unfold protectedWidth at sm;unfold firstPass;omega) vs
    (by linarith [npos h]) (fun _ => qp)

lemma first_bad (h : 65536 ≤ n) (b : Binary A) :
    (model (noise h) n).prob (fun w => ¬Regular (draw A w) (Iio (cut h)) (firstPass n) 13)
      ≤ error n := by
  apply le_trans (Law.prob_mono _ (fun _ e => small_witness e))
  apply le_trans _ (union_cost h)
  apply unseen_bound (noise h) b (Iio (cut h)) (by decide) (by unfold firstPass; omega)
    (q:=66*n/100+1) (by rw [Fin.card_Iio]; unfold firstPass; simp only [cut]; omega)
    (exp_pos _).le
  intro s v hs sm vs
  have a : 66*(n:ℝ) ≤ 100*((66*n/100+1:ℕ):ℝ) := by
    exact_mod_cast (show 66*n ≤ 100*(66*n/100+1) by omega)
  exact pass_one_cost h (by omega) sm vs (by linarith) (by intro; omega)

lemma second_bad (h : 65536 ≤ n) (b : Binary A) :
    (model (noise h) n).prob (fun w => Regular (draw A w) (Iio (cut h)) (firstPass n) 13 ∧
        ¬Regular (draw A w) (Iio (cut h)) (secondPass n) 18) ≤ error n := by
  apply (bootstrap (noise h) b _ (L:=13) (l:=6) (by decide) (by decide) (q:=44*n/100)
    (s:=n/4) (m:=firstPass n) (by rw [Fin.card_Iio]; simp only [cut]; omega)).trans
  apply le_trans _ (union_cost h)
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  apply le_trans _ (le_mul_of_one_le_left (by positivity) a)
  apply le_trans _ (le_mul_of_one_le_left (by positivity) a)
  exact mul_le_mul_of_nonneg_left (pass_two_cost h) (by positivity)

lemma rank_bad (h : 65536 ≤ n) (b : Binary A) :
    (model (noise h) n).prob (fun w => Regular (draw A w) (Iio (cut h)) (secondPass n) 18 ∧
      (draw A w).det ≠ 0 ∧ ¬deficiency (draw A w) (deficit n)) ≤ error n := by
  have le : (1:ℝ) ≤ 2^dial n := one_le_pow₀ (by norm_num)
  apply (adaptive_bound (noise h) b (cut h) (dial_estimates h).2.2.1
    (m:=secondPass n) (L:=18) (by simp only [secondPass,cut]; omega) le).trans
  apply le_trans _ (union_cost h)
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  apply le_trans _ (le_mul_of_one_le_left (by positivity) a)
  exact mul_le_mul_of_nonneg_left (rank_cost h) (by positivity)

end
end BD.Optim.Fast

import Constants.SupportCosts
import Constants.Window

/-! All costs are on a single experiment. Transpose invariance is
used for the small-support assertion on the second side. -/
namespace BD.Optim
open Real Matrix Finset Flip Presentation.DetRange
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ} [NeZero n] {A : Square n}

lemma pass_two_cost (h : 8192 ≤ n) :
    (n.choose (n/5) : ℝ) * ((n.choose (n/5) : ℝ) *
      (allowance (noise h) 4 (firstWidth n))^(54*n/100)) ≤ exp (-47*log (n:ℝ)) := by
  let r := noise h
  have v : 5/12 * log (n:ℝ) ≤ r.a*firstWidth n := by
    have wh : (n:ℝ) ≤ 48*firstWidth n := by
      exact_mod_cast (show n ≤ 48*firstWidth n by unfold firstWidth; omega)
    have z : r.a * n = 20 * log (n:ℝ) := noise_eq h
    linarith only [z,mul_le_mul_of_nonneg_left wh r.pos]
  have x := ln9 h
  have y : exp (-(r.a*firstWidth n)) ≤ 1/32 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<32),mul_comm]
    have b : (32:ℝ) ≤ exp (5*log 2) := by
      rw [← log_le_iff_le_exp (by norm_num), show (32:ℝ) = 2^5 by norm_num,log_pow]
      norm_num
    apply (mul_le_mul_of_nonneg_right b (exp_pos _).le).trans
    rw [←exp_add,exp_le_one_iff]
    linarith [log_two_lt_d9]
  have e : allowance r 4 (firstWidth n) ≤ exp (-2.2) := by
    have small : (3/32:ℝ) ≤ exp (-2.2) := by
      rw [← log_le_iff_le_exp (by norm_num),show (3/32:ℝ) = (3/2)/2^4 by norm_num,
        log_div (by norm_num) (by norm_num),log_pow]
      push_cast
      linarith [log_two_gt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)]
    apply le_trans _ small
    unfold allowance
    linarith only [(decay r _).trans y]
  have cb := choose_bar (show n/5 ≤ n by omega) (by norm_num) four
  have nn := pow_nonneg (allowance_nn r 4 (firstWidth n)) (54*n/100)
  apply le_trans (times_exp (by positivity) (mul_nonneg (Nat.cast_nonneg _) nn) cb
    (times_exp (by positivity) nn cb (pow_to_exp (allowance_nn _ _ _) e _)))
  rw [exp_le_exp]
  have up : 5*((n/5:ℕ):ℝ) ≤ n := by exact_mod_cast (show 5*(n/5) ≤ n by omega)
  have dn : 53*(n:ℝ) ≤ 100*((54*n/100:ℕ):ℝ) := by
    exact_mod_cast (show 53*n ≤ 100*(54*n/100) by omega)
  linarith [x900 h]

def error (n : ℕ) := 2*exp (-43*log (n:ℝ))

lemma union_cost (h : 8192 ≤ n) :
    (n:ℝ) * (n * ((n*n+1 : ℝ) * exp (-47*log n))) ≤ error n := by
  have hp := npos h
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have e : (n*n+1:ℝ) ≤ 2*(n*n:ℝ) := by nlinarith
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e (exp_pos _).le) hp.le) hp.le)
  unfold error
  rw [show -43*log (n:ℝ) = 4*log n + -47*log n by ring,exp_add,
    show 4*log (n:ℝ) = (4:ℕ)*log (n:ℝ) by norm_num,exp_nat_mul,exp_log hp]
  exact le_of_eq (by ring)

lemma quick_small (h : 8192 ≤ n) (b : Binary A) :
    (model (noise h) n).prob (fun w => unseen (draw A w) univ (firstWidth n) 3)
      ≤ error n := by
  apply le_trans _ (union_cost h)
  apply unseen_bound (noise h) b univ (by decide) (by unfold firstWidth; omega)
    (q:=97*n/100+1) (by rw [card_univ,Fintype.card_fin]; unfold firstWidth; omega)
    (exp_pos _).le
  intro s v hs sm vs
  have qp : 0.97*(n:ℝ) ≤ ((97*n/100+1:ℕ):ℝ) := by
    have a : 97*(n:ℝ) ≤ 100*((97*n/100+1:ℕ):ℝ) := by
      exact_mod_cast (show 97*n ≤ 100*(97*n/100+1) by omega)
    linarith
  exact pass_one_cost h hs sm vs (by linarith [npos h]) (fun _ => qp)

lemma transpose_prob (r : Rate) (f : Square n → Prop) (A : Square n) :
    (model r n).prob (fun w => f (draw A w)ᵀ) = (model r n).prob (fun w => f (draw Aᵀ w)) := by
  let T (w : Table n) := fun i j => w j i
  have tt : Function.Involutive T := fun _ => rfl
  let e : Table n ≃ Table n := ⟨T,T,tt,tt⟩
  apply Fintype.sum_equiv e
  intro w
  apply congrArg (· * flag (f (draw Aᵀ (e w))))
  change (∏ i, ∏ j, (coin r).mass (w i j)) = ∏ j, ∏ i, (coin r).mass (w i j)
  exact prod_comm

lemma first_bad (h : 8192 ≤ n) (b : Binary A) :
    (model (noise h) n).prob (fun w => ¬Regular (draw A w) (Iio (splitAt h)) (firstWidth n) 13)
      ≤ error n := by
  apply le_trans (Law.prob_mono _ (fun _ e => small_witness e))
  apply le_trans _ (union_cost h)
  apply unseen_bound (noise h) b (Iio (splitAt h)) (by decide) (by unfold firstWidth; omega)
    (q:=72*n/100+1) (by rw [Fin.card_Iio]; unfold firstWidth; simp only [splitAt]; omega)
    (exp_pos _).le
  intro s v hs sm vs
  have a : 72*(n:ℝ) ≤ 100*((72*n/100+1:ℕ):ℝ) := by
    exact_mod_cast (show 72*n ≤ 100*(72*n/100+1) by omega)
  exact pass_one_cost h (by omega) sm vs (by linarith) (by intro; omega)

lemma second_bad (h : 8192 ≤ n) (b : Binary A) :
    (model (noise h) n).prob (fun w => Regular (draw A w) (Iio (splitAt h)) (firstWidth n) 13 ∧
        ¬Regular (draw A w) (Iio (splitAt h)) (secondWidth n) 16) ≤ error n := by
  apply (bootstrap (noise h) b _ (L:=13) (l:=4) (by decide) (by decide) (q:=54*n/100)
    (s:=n/5) (m:=firstWidth n) (by rw [Fin.card_Iio]; simp only [splitAt]; omega)).trans
  apply le_trans _ (union_cost h)
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  apply le_trans _ (le_mul_of_one_le_left (by positivity) a)
  apply le_trans _ (le_mul_of_one_le_left (by positivity) a)
  exact mul_le_mul_of_nonneg_left (pass_two_cost h) (by positivity)

lemma rank_bad (h : 8192 ≤ n) (b : Binary A) :
    (model (noise h) n).prob (fun w => Regular (draw A w) (Iio (splitAt h)) (secondWidth n) 16 ∧
      (draw A w).det ≠ 0 ∧ ¬deficiency (draw A w) (deficit n)) ≤ error n := by
  have le : (1:ℝ) ≤ 2^dial n := one_le_pow₀ (by norm_num)
  apply (adaptive_bound (noise h) b (splitAt h) (dial_estimates h).2.2.1
    (m:=secondWidth n) (L:=16) (by simp only [secondWidth,splitAt]; omega) le).trans
  apply le_trans _ (union_cost h)
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  apply le_trans _ (le_mul_of_one_le_left (by positivity) a)
  exact mul_le_mul_of_nonneg_left (rank_cost h) (by positivity)

end
end BD.Optim

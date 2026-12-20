import Constants.FastScale

/-! Explicit bounds on the sum of the predictable failure probabilities. -/
namespace BD.Optim.Fast
open Real Finset Flip
open scoped Classical
noncomputable section
variable {n t d : ℕ}

lemma allowance_sum (h : 65536 ≤ n) :
    ∑ j : Fin n, 2^(dial n)*allowance (noise h) (depth 18 (dial n) (n/25) j) (secondPass n)
      ≤ (dial n:ℝ) + 22 := by
  let t := dial n
  let c := n/25
  let r := noise h
  let w := secondPass n
  obtain ⟨_,_,tc,gain,_⟩ := dial_estimates h
  have v : 2*log (n:ℝ) ≤ r.a*w := by
    have wh : (n:ℝ) ≤ 4*w := by exact_mod_cast (show n ≤ 4*w by unfold w secondPass; omega)
    have z : r.a * n = 8 * log (n:ℝ) := noise_eq h
    linarith only [z,mul_le_mul_of_nonneg_left wh r.pos]
  have bc : (1/2:ℝ)^c ≤ exp (-2*log (n:ℝ)) := by
    have u : (n:ℝ) ≤ 25*(c:ℝ)+25 := by exact_mod_cast (show n ≤ 25*c+25 by unfold c; omega)
    apply (pow_to_exp (by norm_num : (0:ℝ) ≤ 1/2)
      (by linarith [add_one_le_exp (-(1/2))] : (1/2:ℝ) ≤ exp (-(1/2))) c).trans
    rw [exp_le_exp]
    linarith [base_log h,x5800 h]
  have bw := (decay r w).trans (exp_monotone (neg_le_neg v))
  rw [←neg_mul] at bw
  have top : (2:ℝ)^t ≤ exp (1*log (n:ℝ)) := by
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    exact gain
  have cnt (x : ℝ) (nn : 0 ≤ x) (le : x ≤ exp (-2*log (n:ℝ))) :
      (n:ℝ)*(2^t*x) ≤ 1 := by
    have e : (n:ℝ) ≤ exp (log n) := (exp_log (npos h)).ge
    apply (times_exp (npos h).le (by positivity) e (times_exp (by positivity) nn top le)).trans
    rw [exp_le_one_iff]
    linarith [base_log h]
  let a := (1/2:ℝ)^c
  let b := (1-r.a)^w
  have b0 : 0 ≤ b := pow_nonneg (by linarith [r.half] : 0 ≤ 1-r.a) _
  apply le_trans (b:=∑ j : Fin n, (2^t*a + (1/2:ℝ)^(n-j.val-(t+18)) + 2^t*b))
  · apply sum_le_sum
    intro j _
    unfold allowance
    rw [mul_add]
    refine add_le_add (pow_cut (d:=18) (j:=n-j.val) tc) ?_
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right b0
      (sub_le_self _ (by positivity))) (by positivity)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul]
  have sm := tail_sum n (t+18)
  push_cast at sm
  change _ ≤ (t:ℝ) + 22
  linarith only [sm,cnt a (by unfold a; positivity) bc,cnt b b0 bw]

lemma rank_cost (h : 65536 ≤ n) :
    exp (∑ j : Fin n, 2^(dial n)*allowance (noise h) (depth 18 (dial n) (n/25) j)
        (secondPass n)) / (2^(dial n))^(dial n + 18) ≤ exp (-22*log (n:ℝ)) := by
  rw [div_le_iff₀ (by positivity),← log_le_log_iff (exp_pos _) (by positivity),log_exp,
    log_mul (exp_pos _).ne' (by positivity),log_exp,log_pow,log_pow]
  push_cast
  linarith only [allowance_sum h,(dial_estimates h).2.2.2.2]

end
end BD.Optim.Fast

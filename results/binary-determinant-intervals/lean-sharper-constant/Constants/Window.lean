import Constants.Scale

/-! Explicit bounds on the sum of the predictable failure probabilities. -/
namespace BD.Optim
open Real Finset Flip
open scoped Classical
noncomputable section
variable {n t d : ℕ}

lemma geometric_cut (n d : ℕ) :
    ∑ i ∈ range n, (1/2:ℝ)^(i-d) ≤ d + 2 - 2*(1/2:ℝ)^(n-d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    rcases le_or_gt d n with le|le
    · rw [show n+1-d = n-d+1 by omega, pow_succ]
      linarith
    have e : ∑ i ∈ range n, (1/2:ℝ)^(i-d) ≤ n := by
      simpa using sum_le_card_nsmul (range n) (fun i => (1/2:ℝ)^(i-d)) 1
        (fun i _ => pow_le_one₀ (by norm_num) (by norm_num))
    have v : (n:ℝ)+1 ≤ d := by exact_mod_cast le
    rw [show n+1-d=0 by omega,show n-d=0 by omega,pow_zero]
    linarith

lemma tail_sum (n d : ℕ) :
    ∑ j : Fin n, (1/2:ℝ)^(n-j.val-d) ≤ d+2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (1/2:ℝ)^(n-j-d)),← sum_range_reflect]
  apply le_trans _ ((geometric_cut n d).trans (sub_le_self _ (by positivity)))
  apply sum_le_sum
  intro i hi
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  have := mem_range.mp hi
  omega

lemma pow_cut {t d c j : ℕ} (ht : t ≤ c) :
    2^t * (1/2:ℝ)^max t (min c (j-d)) ≤
      2^t*(1/2:ℝ)^c + (1/2:ℝ)^(j-(t+d)) := by
  rcases le_total c (j-d) with v|v
  · rw [min_eq_left v,max_eq_right ht]
    exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_right v,show max t (j-d) = t + (j-(t+d)) by omega,pow_add,← mul_assoc,←mul_pow]
  norm_num

lemma allowance_sum (h : 8192 ≤ n) :
    ∑ j : Fin n, 2^(dial n)*allowance (noise h) (depth 16 (dial n) (n/25) j) (secondWidth n)
      ≤ (dial n:ℝ) + 20 := by
  let t := dial n
  let c := n/25
  let r := noise h
  let w := secondWidth n
  obtain ⟨_,_,tc,gain,_⟩ := dial_estimates h
  have v : 4*log (n:ℝ) ≤ r.a*w := by
    have wh : (n:ℝ) ≤ 5*w := by exact_mod_cast (show n ≤ 5*w by unfold w secondWidth; omega)
    have z : r.a * n = 20 * log (n:ℝ) := noise_eq h
    linarith only [z,mul_le_mul_of_nonneg_left wh r.pos]
  have bc : (1/2:ℝ)^c ≤ exp (-4*log (n:ℝ)) := by
    have u : (n:ℝ) ≤ 25*(c:ℝ)+25 := by exact_mod_cast (show n ≤ 25*c+25 by unfold c; omega)
    apply (pow_to_exp (by norm_num : (0:ℝ) ≤ 1/2)
      (by linarith [add_one_le_exp (-(1/2))] : (1/2:ℝ) ≤ exp (-(1/2))) c).trans
    rw [exp_le_exp]
    linarith [ln9 h,x900 h]
  have bw := (decay r w).trans (exp_monotone (neg_le_neg v))
  rw [←neg_mul] at bw
  have top : (2:ℝ)^t ≤ exp (2*log (n:ℝ)) := by
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    exact gain
  have cnt (x : ℝ) (nn : 0 ≤ x) (le : x ≤ exp (-4*log (n:ℝ))) :
      (n:ℝ)*(2^t*x) ≤ 1 := by
    have e : (n:ℝ) ≤ exp (log n) := (exp_log (npos h)).ge
    apply (times_exp (npos h).le (by positivity) e (times_exp (by positivity) nn top le)).trans
    rw [exp_le_one_iff]
    linarith [ln9 h]
  let a := (1/2:ℝ)^c
  let b := (1-r.a)^w
  have b0 : 0 ≤ b := pow_nonneg (by linarith [r.half] : 0 ≤ 1-r.a) _
  apply le_trans (b:=∑ j : Fin n, (2^t*a + (1/2:ℝ)^(n-j.val-(t+16)) + 2^t*b))
  · apply sum_le_sum
    intro j _
    unfold allowance
    rw [mul_add]
    refine add_le_add (pow_cut (d:=16) (j:=n-j.val) tc) ?_
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right b0
      (sub_le_self _ (by positivity))) (by positivity)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul]
  have sm := tail_sum n (t+16)
  push_cast at sm
  change _ ≤ (t:ℝ) + 20
  linarith only [sm,cnt a (by unfold a; positivity) bc,cnt b b0 bw]

lemma rank_cost (h : 8192 ≤ n) :
    exp (∑ j : Fin n, 2^(dial n)*allowance (noise h) (depth 16 (dial n) (n/25) j)
        (secondWidth n)) / (2^(dial n))^(dial n + 16) ≤ exp (-47*log (n:ℝ)) := by
  rw [div_le_iff₀ (by positivity),← log_le_log_iff (exp_pos _) (by positivity),log_exp,
    log_mul (exp_pos _).ne' (by positivity),log_exp,log_pow,log_pow]
  push_cast
  linarith only [allowance_sum h,(dial_estimates h).2.2.2.2]

end
end BD.Optim

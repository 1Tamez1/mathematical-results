import Constants.TenExceptions

/-! A two-sided, small-defect perturbation, with a square-root
logarithmic bound and loss at most twice the tenth power of the order. -/
namespace BD.Optim.Ten
open Real Matrix Finset Flip Fast Presentation.DetRange
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ} [NeZero n] {A : Square n}

lemma moment (h : 65536 ≤ n) : exp (-10*log (n:ℝ)) ≤ (1-2*(noise h).a)^n := by
  let a := (noise h).a
  have p : 0 ≤ a := (noise h).pos
  have s : 1160*a ≤ 1 := noise_small h
  have one : exp (-((400/199)*a)) ≤ 1-2*a := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp ((400/199)*a)) (by linarith))
    nlinarith
  have l := pow_le_pow_left₀ (exp_pos _).le one n
  rw [←exp_nat_mul,show n * -((400/199)*a) = -10*log (n:ℝ) by
    unfold a; linarith only [noise_eq h]] at l
  exact l

def damaged (A : Square n) := unseen A univ (protectedWidth n) 3 ∨
    unseen Aᵀ univ (protectedWidth n) 3 ∨ (A.det ≠ 0 ∧ ¬deficiency A (deficit n))

lemma joint_error (h : 65536 ≤ n) (b : Binary A) :
    (model (noise h) n).prob (fun w => damaged (draw A w)) ≤
      exp (-10*log (n:ℝ)) / 4 := by
  let μ := model (noise h) n
  let bad1 (w : Table n) := ¬Regular (draw A w) (Iio (cut h)) (firstPass n) 16
  let bad2 (w : Table n) := ¬Regular (draw A w) (Iio (cut h)) (secondPass n) 18
  let bad3 (w : Table n) := ¬Regular (draw A w) (Iio (cut h)) (widePass n) 24
  let fail (w : Table n) := (draw A w).det ≠ 0 ∧ ¬deficiency (draw A w) (deficit n)
  have f : μ.prob fail ≤ error n + (error n + (error n + error n)) := by
    apply le_trans (b:=μ.prob (fun w => bad1 w ∨ (¬bad1 w ∧ bad2 w) ∨ (¬bad2 w ∧ bad3 w) ∨ (¬bad3 w ∧ fail w)))
    · apply Law.prob_mono
      intro w hw
      tauto
    apply le_trans (μ.or_le _ _)
    apply add_le_add (first_bad h b)
    apply le_trans (μ.or_le _ _)
    refine add_le_add (le_trans ?_ (second_bad h b)) ?_
    · exact μ.prob_mono fun _ hw => ⟨not_not.mp hw.1,hw.2⟩
    apply le_trans (μ.or_le _ _)
    refine add_le_add (le_trans ?_ (third_bad h b)) (le_trans ?_ (rank_bad h b))
    · exact μ.prob_mono fun _ hw => ⟨not_not.mp hw.1,hw.2⟩
    exact μ.prob_mono fun _ hw => ⟨not_not.mp hw.1,hw.2⟩
  have ft : μ.prob (fun w => unseen (draw A w)ᵀ univ (protectedWidth n) 3) ≤ 4*error n := by
    rw [transpose_prob (noise h) (fun C => unseen C univ (protectedWidth n) 3) A]
    exact quick_small h (A:=Aᵀ) (fun i j => b j i)
  apply le_trans (μ.or_le (fun w => unseen (draw A w) univ (protectedWidth n) 3)
    (fun w => unseen (draw A w)ᵀ univ (protectedWidth n) 3 ∨ fail w))
  apply le_trans (add_le_add (quick_small h b) ((μ.or_le _ _).trans (add_le_add ft f)))
  unfold error
  have hn : (96:ℝ) ≤ exp (0.5*log (n:ℝ)) := by
    have e : (96:ℝ) ≤ 2^7 := by norm_num
    apply e.trans
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    push_cast;linarith [log_two_lt_d9,base_log h]
  have e := mul_le_mul_of_nonneg_right hn (exp_pos (-10.5*log (n:ℝ))).le
  rw [←exp_add,show 0.5*log (n:ℝ) + -10.5*log (n:ℝ) = -10*log n by ring] at e
  linarith only [e]

omit [NeZero n] in
theorem joint (h : 65536 ≤ n) :
    ∃ B : Square n, Binary B ∧ B.det ≠ 0 ∧ deficiency B (deficit n) ∧
      (M n:ℤ) ≤ 2*(n:ℤ)^10*|B.det| ∧
      ¬unseen B univ (protectedWidth n) 3 ∧ ¬unseen Bᵀ univ (protectedWidth n) 3 := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨A,b,d⟩ := positive_maximizer n (by omega)
  have mp : (0:ℝ) < M n := M_pos _
  have val : signed A = (M n:ℝ) := by simp [signed,d]
  have maxi (B : Square n) (bb : Binary B) : vol B ≤ signed A := by
    rw [val,vol_cast]; exact_mod_cast le_M bb
  let μ := model (noise h) n
  let P (w : Table n) := damaged (draw A w)
  let c := exp (-10*log (n:ℝ))
  have cp : 0 < c := exp_pos _
  have good : ∃ w, ¬P w ∧ c/2*(M n:ℝ) ≤ signed (draw A w) := by
    by_contra! no
    have pt (w : Table n) : signed (draw A w) ≤
        c/2*(M n:ℝ) + (M n:ℝ) * flag (P w) := by
      by_cases hw : P w
      · rw [flag_of _ hw,mul_one]
        exact ((le_abs_self _).trans ((maxi _ (binary b w)).trans val.le)).trans
          (le_add_of_nonneg_left (by positivity))
      rw [flag_not _ hw,mul_zero,add_zero]
      exact (no w hw).le
    have upper := μ.mono pt
    rw [μ.add,μ.const,μ.factor] at upper
    have lower := signed_moment (noise h) b maxi
    rw [val] at lower
    have both := (mul_le_mul_of_nonneg_right (moment h) mp.le).trans (lower.trans upper)
    have small : μ.prob P ≤ c/4 := joint_error h b
    change c*(M n:ℝ) ≤ c/2*(M n:ℝ)+(M n:ℝ)*μ.prob P at both
    nlinarith only [both, mul_le_mul_of_nonneg_left small mp.le,mul_pos cp mp]
  obtain ⟨w,ok,big⟩ := good
  let B := draw A w
  have pos : 0 < signed B := lt_of_lt_of_le (by positivity) big
  have nz : B.det ≠ 0 := by intro e; rw [signed,e,Int.cast_zero] at pos; exact lt_irrefl _ pos
  change ¬ damaged B at ok
  unfold damaged at ok
  refine ⟨B,binary b w,nz,by by_contra bad; exact ok (.inr (.inr ⟨nz,bad⟩)),?_,
    fun e => ok (.inl e),fun e => ok (.inr (.inl e))⟩
  have v : (M n:ℝ) ≤ 2*(n:ℝ)^10*|(B.det:ℝ)| := by
    have e : c = ((n:ℝ)^10)⁻¹ := by
      unfold c
      rw [neg_mul,exp_neg]
      congr 1
      rw [show (10:ℝ) = ↑(10:ℕ) by norm_num,exp_nat_mul,exp_log (npos h)]
    rw [e,div_mul_eq_mul_div,inv_mul_eq_div] at big
    have hl := npos h
    change _ ≤ (B.det:ℝ) at big
    rw [abs_of_pos (show 0 < (B.det:ℝ) from pos)]
    field_simp at big
    linarith
  exact_mod_cast v

end
end BD.Optim.Ten

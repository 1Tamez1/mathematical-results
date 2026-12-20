import Constants.Taper

/-! A flexible perturbation certificate requiring neither minimum
supports nor a lower cutoff on the order. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {n m t g : ℕ} {a b k c B s : ℝ}

structure Schedule (n t : ℕ) (b k c s B : ℝ) : Prop where
  size : t+1 ≤ n
  drift : RateBudget b k
  scale : 0 ≤ c
  start : c ≤ b*↑(t+1:ℕ)
  tilt : 0 ≤ s
  mean : k*c*(1+log (n:ℝ)-log (↑(t+1:ℕ):ℝ)) ≤ B
  risk : 3*log (n:ℝ)+1.4+n*exp (s-c)+B ≤ s*t

lemma tail_numeric (h : Schedule n t b k c s B) :
    (n:ℝ)*((n*n+1 : ℝ)*(exp (∑ _j : Fin n, exp s*exp (-c)) / (exp s)^t)) ≤
      exp (-B)/2 := by
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,←exp_add,←exp_nat_mul,←exp_sub,
    ← sub_eq_add_neg]
  have np : 1 ≤ (n:ℝ) := by have := h.size;exact_mod_cast (show 1 ≤ n by omega)
  have p : 0 < (n:ℝ) := by linarith
  have two : (n*n+1:ℝ) ≤ 2*(n*n:ℝ) := by nlinarith
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right two
    (exp_pos _).le) p.le).trans
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul p.ne' (by positivity),log_mul (by positivity) (exp_pos _).ne',
    log_mul (by norm_num) (by positivity),log_mul p.ne' p.ne',log_exp,
    log_div (exp_pos _).ne' (by norm_num),log_exp]
  linarith only [h.risk,log_two_lt_d9]

theorem tapered (hn : 2 ≤ n) (h : Schedule n t b k c s B) :
    ∃ A : Square n, Binary A ∧ A.det ≠ 0 ∧ deficiency A t ∧
      exp (-B) / 2 * (M n:ℝ) ≤ |(A.det:ℝ)| := by
  haveI : NeZero n := ⟨by omega⟩
  let r := taper n t h.scale h.start h.drift
  obtain ⟨A,b,d⟩ := positive_maximizer n hn
  let μ := vary r
  let bad (w : Table n) := (draw A w).det ≠ 0 ∧ ¬deficiency (draw A w) t
  have small : μ.prob bad ≤ exp (-B)/2 :=
    (pivot_tail r b (one_le_exp_iff.mpr h.tilt) (fun _ => exp (-c))
      (taper_cost h.scale h.start h.drift)).trans (tail_numeric h)
  have val : signed A = (M n:ℝ) := by simp [signed,d]
  have maxi (C : Square n) (bc : Binary C) : vol C ≤ signed A := by
    rw [val,vol_cast];exact_mod_cast le_M bc
  have mp : (0:ℝ) < M n := M_pos _
  let target := exp (-B)/2*(M n:ℝ)
  have low : target + (M n:ℝ)*μ.prob bad ≤ μ.E (fun w => signed (draw A w)) := by
    have e := variable_moment r b maxi
    rw [val] at e
    apply le_trans _ ((mul_le_mul_of_nonneg_right
      (taper_lower h.scale h.start h.drift h.size h.mean) mp.le).trans e)
    unfold target
    linarith only [mul_le_mul_of_nonneg_left small mp.le]
  let f (w : Table n) := signed (draw A w) - (M n:ℝ)*flag (bad w)
  have gain : target ≤ μ.E f := by
    have eq : μ.E (fun w => signed (draw A w)) = μ.E f + (M n:ℝ)*μ.prob bad := by
      unfold Law.prob
      rw [←Law.factor,←Law.add]
      simp only [f,sub_add_cancel]
    linarith only [low,eq]
  obtain ⟨w,_,best⟩ := exists_max_image univ f univ_nonempty
  have big := gain.trans ((μ.mono (g:=fun _ => f w) (fun w' => best w' (mem_univ _))).trans
    (μ.const _).le)
  have p : 0 < target := by unfold target; positivity
  have ok : ¬bad w := by
    intro bw
    have u := (le_abs_self (signed (draw A w))).trans (maxi _ (binary b w))
    rw [val] at u
    unfold f at big
    rw [flag_of _ bw,mul_one] at big
    linarith
  unfold f at big
  rw [flag_not _ ok,mul_zero,sub_zero] at big
  have nz : (draw A w).det ≠ 0 := by
    intro e;rw [signed,e,Int.cast_zero] at big;exact p.not_ge big
  exact ⟨_,binary b w,nz,by by_contra v;exact ok ⟨nz,v⟩,big.trans (le_abs_self _)⟩

theorem tapered_start (hn : 2 ≤ n) (h : Schedule (n+g) t b k c s B) (pt : 1 ≤ t)
    (pay : B + t*log 2 ≤ g*(log (n+1:ℝ)/2 - 1.28)) :
    ∃ A : Square (n+g), Binary A ∧ A.det ≠ 0 ∧ deficiency A t ∧
      (2:ℤ)^(t-1)*(M n:ℤ) ≤ |A.det| := by
  have up : exp B*(2:ℝ)^t*(M n:ℝ) ≤ M (n+g) := by
    apply growth_budget (by positivity)
    rw [log_mul (by positivity) (by positivity),log_exp,log_pow]; exact pay
  obtain ⟨A,ba,nz,r,large⟩ := tapered (by omega) h
  have gain := (mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ exp (-B)/2)).trans large
  rw [show (2:ℝ)^t = 2^(t-1)*2 by
    conv_lhs => rw [←Nat.sub_add_cancel pt]
    rw [pow_succ],exp_neg] at gain
  have result : (2:ℝ)^(t-1)*(M n:ℝ) ≤ |(A.det:ℝ)| := by
    convert gain using 1
    field_simp
  exact ⟨A,ba,nz,r,by exact_mod_cast result⟩

end
end BD.Optim.Flex

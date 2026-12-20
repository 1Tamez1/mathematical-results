import Proof.Tails

/-! The simultaneous perturbation theorem. All exceptional sets are
events of the same finite independent row experiment. -/
namespace BD
open Real Matrix Module Finset Presentation.DetRange
open scoped Classical BigOperators
set_option linter.unusedSectionVars false
noncomputable section
variable {n t : ℕ}

lemma Scale.prefactor (h : Scale n t) :
    (n:ℝ) * (n * ((n*n+1 : ℝ) * exp (-8*t))) ≤ exp (-4*t) := by
  have hn := h.size
  have tn : (1000000:ℝ) ≤ t := by exact_mod_cast h.tall
  have nn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have ss : (n*n+1:ℝ) ≤ exp (1 + (t/1000000:ℝ) + (t/1000000:ℝ)) := by
    apply le_trans (b:=(2:ℝ)*n*n)
    · nlinarith
    rw [exp_add,exp_add]
    exact mul_le_mul (mul_le_mul two_exp h.grow (by positivity) (exp_pos _).le) h.grow
      (by positivity) (by positivity)
  have p := mul_le_mul_of_nonneg_right ss (exp_pos (-8*t)).le
  rw [← exp_add] at p
  apply le_trans (times_exp (Nat.cast_nonneg _) (by positivity) h.grow
    (times_exp (Nat.cast_nonneg _) (by positivity) h.grow p))
  rw [exp_le_exp]
  linarith

lemma keep_bound (hn : 2 ≤ n) : exp (-2/(n:ℝ)) ≤ keep n := by
  have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  apply le_trans (b:=keep n * (2/n+1))
  · unfold keep; field_simp; nlinarith
  exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (keep_nn (by omega))

lemma keep_full (hn : 2 ≤ n) (t : ℕ) :
    exp (-2*t) ≤ (keep n ^ t)^n := by
  have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have x := pow_le_pow_left₀ (exp_pos _).le (keep_bound hn) t
  have y := pow_le_pow_left₀ (by positivity) x n
  rw [← exp_nat_mul,← exp_nat_mul] at y
  rw [show -2*(t:ℝ) = (n:ℝ)*(t*(-2/(n:ℝ))) by field_simp]
  exact y

lemma Scale.slack (h : Scale n t) :
    exp (-3*t) + 2 * exp (-4*t) < exp (-2*t) := by
  have tn : (1000000:ℝ) ≤ t := by exact_mod_cast h.tall
  have hl : exp (-4*t) ≤ exp (-3*t) := exp_monotone (by linarith)
  have ht : (3:ℝ) < exp t := lt_of_lt_of_le (by linarith) (add_one_le_exp _)
  have e : 3*exp (-3*t) < exp t * exp (-3*t) :=
    mul_lt_mul_of_pos_right ht (exp_pos _)
  rw [← exp_add,show (t:ℝ) + -3*t = -2*t by ring] at e
  linarith

variable [NeZero n] {Ω : Type} [Fintype Ω] [Nonempty Ω]
  {A : Matrix (Fin n) (Fin n) ℤ} {f : Fin n → Ω → Fin n → ℤ}

theorem exceptional (h : Scale n t) (u : Sampler t f A) :
    pr (fun w => (sample f w).det ≠ 0 ∧ ¬deficiency (sample f w) (4*t)) ≤
      2 * exp (-4*t) := by
  let P := Iio (halfway n)
  have pc : P.card = n/2 := Fin.card_Iio _
  have hn := h.size
  have tall := h.tall
  have big := h.large
  have e : pr (fun w => ¬Regular (sample f w) P (n/4096) 1024) ≤ exp (-4*t) := by
    exact (irregular_bound (q:=n/4) u P (by decide) (by omega) (by omega)
      (exp_pos _).le (fun _ _ hs sm rs => h.short_cost hs sm rs (by omega))).trans h.prefactor
  have d : pr (fun w => Regular (sample f w) P (n/4096) 1024 ∧
      (sample f w).det ≠ 0 ∧ ¬deficiency (sample f w) (t+1024+1000000)) ≤ exp (-4*t) := by
    apply le_trans (repeated_bound (l:=t) (m:=n/4096) u (by omega) (by omega) 1024 1000000)
    apply le_trans _ h.prefactor
    have kn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    exact le_trans (mul_le_mul_of_nonneg_left h.long_cost (by positivity))
      (le_mul_of_one_le_left (by positivity) kn)
  rw [two_mul]
  apply le_trans _ (add_le_add e d)
  apply le_trans _ (pr_or _ _)
  apply pr_mono
  intro w bad
  by_cases ok : Regular (sample f w) P (n/4096) 1024
  · exact Or.inr ⟨ok,bad.1,fun v => bad.2 (fun p => (v p).trans (by omega))⟩
  exact Or.inl ok

lemma retain_draw (h : Scale n t) (u : Sampler t f A) (pos : 0 < vol A)
    (maxi : ∀ B : Matrix (Fin n) (Fin n) ℤ, Binary B → vol B ≤ vol A) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, Binary B ∧ B.det ≠ 0 ∧ deficiency B (4*t) ∧
      exp (-3*t) * vol A ≤ vol B := by
  let E (w : Fin n → Ω) := (sample f w).det ≠ 0 ∧ ¬deficiency (sample f w) (4*t)
  by_contra! hbad
  have pt (w : Fin n → Ω) : vol (sample f w) ≤ exp (-3*t) * vol A + flag (E w)*vol A := by
    by_cases hw : E w
    · rw [flag_of _ hw,one_mul]
      exact (maxi _ (u.binary w)).trans (le_add_of_nonneg_left (by positivity))
    rw [flag_not _ hw,zero_mul,add_zero]
    by_cases nz : (sample f w).det = 0
    · rw [vol,nz,Int.cast_zero,abs_zero]; positivity
    exact (hbad _ (u.binary w) nz (by by_contra nd; exact hw ⟨nz,nd⟩)).le
  have upper := expect_le_expect (s:=univ) (fun w _ => pt w)
  rw [expect_add_distrib,Fintype.expect_const,← expect_mul] at upper
  have ur := u.retention
  rw [Fintype.card_fin] at ur
  have low := (mul_le_mul_of_nonneg_right (keep_full (n:=n) (by have := h.size; omega) t)
    pos.le).trans (ur.trans upper)
  rw [← add_mul] at low
  exact h.slack.not_ge ((le_of_mul_le_mul_right low pos).trans
    (add_le_add_left (show pr E ≤ _ from exceptional h u) _))

lemma exp_le_two (z : ℕ) : exp ((z:ℝ)/2) ≤ (2:ℝ)^z := by
  have v : exp (1/2) ≤ 2 := by
    have ne := add_one_le_exp (-(1/2))
    rw [exp_neg] at ne
    have hmul := mul_le_mul_of_nonneg_right ne (exp_pos (1/2)).le
    rw [inv_mul_cancel₀ (exp_pos _).ne'] at hmul
    linarith
  rw [show (z:ℝ)/2 = (z:ℝ)*(1/2) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le v z

/-- A binary maximizer loses at most 6t bits in reaching deficiency 4t
simultaneously in every prime characteristic. -/
theorem perturb (h : Scale n t) (b : Binary A) (pos : 0 < vol A)
    (maxi : ∀ B : Matrix (Fin n) (Fin n) ℤ, Binary B → vol B ≤ vol A) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, Binary B ∧ B.det ≠ 0 ∧ deficiency B (4*t) ∧
      |A.det| ≤ (2:ℤ)^(6*t) * |B.det| := by
  obtain ⟨Ω,_,_,f,u⟩ := sampler_exists A b t
  obtain ⟨B,hb,nz,d,big⟩ := retain_draw h u pos maxi
  refine ⟨B,hb,nz,d,?_⟩
  have div : exp (3*t) ≤ (2:ℝ)^(6*t) := by
    apply le_trans _ (exp_le_two _)
    rw [exp_le_exp]; push_cast; linarith
  rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at big
  have res := big.trans (mul_le_mul_of_nonneg_right div (show 0 ≤ vol B from abs_nonneg _))
  unfold vol at res
  exact_mod_cast res

end
end BD

import Channel.ModGrid

/-! The finite modulus test returns a certified family at the original
accuracy and noise, with the grid selected before the risk. -/
namespace Channel.Modulus
open MeasureTheory
open scoped Classical
noncomputable section

variable {m n M : ℕ} {ω : ℝ → ℝ} {a b ε δ p : ℝ}

lemma at_most_double (s : Shape ω) (u : 0 ≤ a) (v : a ≤ b) (h : b ≤ 1) (t : b ≤ 2*a) :
    ω b ≤ 2*ω a := by
  rcases u.eq_or_lt with q|q
  · have g : b = 0 := by linarith
    simp [g,← q,s.zero]
  have w := (s.pos q (v.trans h)).le
  apply le_of_mul_le_mul_right _ q
  exact (s.chord q.le v h).trans (by linarith [mul_le_mul_of_nonneg_left t w])

lemma stage_change (s : Shape ω) (u : 0 < ε) (d : 0 < δ)
    (q : 0 ≤ p) (e : p ≤ 1) (a₁ : ε ≤ a) (a₂ : a ≤ 2*ε) (a₃ : a ≤ 1) :
    stage ω ε δ p ≤ 4 * stage ω a (δ/2) p := by
  have pa := u.trans_le a₁
  have w : ω (p*a) ≤ 2*ω (p*ε) :=
    at_most_double s (by positivity) (mul_le_mul_of_nonneg_left a₁ q)
      (mul_le_one₀ e pa.le a₃) (by linarith [mul_le_mul_of_nonneg_left a₂ q])
  have b : max (δ/2) (ω (p*a)) ≤ 2 * max δ (ω (p*ε)) := by
    have g := le_max_left δ (ω (p*ε))
    have z := le_max_right δ (ω (p*ε))
    exact max_le (by linarith) (by linarith)
  rw [stage,stage,← mul_div_assoc,div_le_div_iff₀ (lt_max_of_lt_left d)
    (lt_max_of_lt_left (half_pos d))]
  linarith [mul_le_mul_of_nonneg_left b d.le]

lemma rate_change (s : Shape ω) (m : ℕ) (u : 0 < ε) (v : ε ≤ 1)
    (d : 0 < δ) (q : 0 ≤ p) (e : p ≤ 1) :
    rate m ω ε δ p ≤ 2^(m+2) * rate m ω (min 1 (2*ε)) (δ/2) p := by
  let a := min 1 (2*ε)
  have pa : 0 < a := lt_min zero_lt_one (by positivity)
  have z : a ≤ 2*ε := min_le_right _ _
  have g : 1/ε ≤ 2*(1/a) := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ u pa,one_mul]
    exact z
  have t := stage_change s u d q e (a:=a) (le_min v (by linarith)) z (min_le_left _ _)
  have y : 0 ≤ stage ω ε δ p := div_nonneg d.le (d.le.trans (le_max_left _ _))
  unfold rate
  rw [mul_max_of_nonneg _ _ (by positivity),mul_max_of_nonneg _ _ (by positivity)]
  apply max_le_max
  · refine max_le_max (by rw [mul_one]; exact one_le_pow₀ (by norm_num)) ?_
    have h := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : 0 ≤ 1/ε) g (1+m)) d.le
    refine h.trans_eq ?_
    rw [mul_pow,show m+2 = (1+m)+1 by omega,pow_succ]
    unfold a
    ring
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity : 0 ≤ 1/ε) g m) t y
    (by positivity)).trans_eq ?_
  rw [mul_pow,pow_add]
  unfold a
  ring

def testLoss (m : ℕ) := 2^(m+2) * factor m

lemma factor_ge (m : ℕ) : 1 ≤ factor m := (lower_const m).trans (le_max_left _ _)
lemma test_ge (m : ℕ) : factor m ≤ testLoss m :=
  le_mul_of_one_le_left (zero_le_one.trans (factor_ge _)) (one_le_pow₀ (by norm_num))

lemma grid_lower (s : Shape ω) (u : 0 < ε) (v : ε ≤ 1) (d : 0 < δ) (dd : δ ≤ 1)
    (q : 0 ≤ p) (e : p ≤ 1/2) (a : Fine ω ε δ n) (w : Grid (1+m) ω n ε δ p M) :
    rate m ω ε δ p ≤ testLoss m * M := by
  obtain ⟨C,c⟩ := w
  have y := grid_to_uniform s u v d a c
  have b := (short_positive s m (lt_min zero_lt_one (by positivity : 0 < 2*ε))
    (min_le_left _ _) (half_pos d) (by linarith) q e).2.1 M ⟨_,y⟩
  rw [testLoss,mul_assoc]
  exact (rate_change s m u v d q (by linarith)).trans
    (mul_le_mul_of_nonneg_left b (by positivity))

theorem finite_test (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ ω, Shape ω → ∀ ε δ : ℝ, 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
      ∃ n : ℕ, Fine ω ε δ n ∧ ∀ p : ℝ, 0 ≤ p → p ≤ 1/2 →
      Order (Grid (1+m) ω n ε δ p) (rate m ω ε δ p) D ∧
      ∀ M, Grid (1+m) ω n ε δ p M →
        ∃ A P, Family (1+m) ω ε δ p A P ∧ p*P ≤ (m:ℝ)+4 ∧ (A:ℝ) ≤ D^2 * M := by
  have v := (factor_ge m).trans (test_ge m)
  refine ⟨testLoss m,v,?_⟩
  intro ω s ε δ u w d dd
  obtain ⟨n,f⟩ := fine_exists s u d
  refine ⟨n,f,?_⟩
  intro p q e
  have low := fun M (a : Grid (1+m) ω n ε δ p M) => grid_lower s u w d dd q e f a
  obtain ⟨A,t,g⟩ := (short_positive s m u w d dd q e).1.2
  have b := g.trans (mul_le_mul_of_nonneg_right (test_ge m) (zero_le_one.trans (rate_ge _ _ _ _ _)))
  refine ⟨⟨low,A,t.worst _ (grid_prior _ _),b⟩,?_⟩
  intro M a
  obtain ⟨P,t,c⟩ := t
  refine ⟨A,P,t,?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_one] at c
    linarith
  rw [sq,mul_assoc]
  exact b.trans (mul_le_mul_of_nonneg_left (low M a) (zero_le_one.trans v))

end
end Channel.Modulus

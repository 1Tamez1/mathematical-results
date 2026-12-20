import Channel.ModGridOrders

/-! Resolution loss for scalar regular-grid tests. -/
namespace Channel.Modulus.Mesh
open MeasureTheory Regular
noncomputable section

variable {n m M : ℕ} {a ε δ p z : ℝ} {ω : ℝ → ℝ}

theorem formula (n m : ℕ) (ω : ℝ → ℝ) (ε p : ℝ) (d : 0 < δ) :
    fee n m ω ε δ p =
      max (max 1 ((1/tol n ε)^(1+m)*δ))
        ((1/tol n ε)^m * (δ / max (burst n ω δ) (ω (p*tol n ε)))) := by
  let a := burst n ω δ
  have b : δ ≤ a := le_max_left _ _
  have pa := d.trans_le b
  rw [fee,Modulus.rate,stage,max_mul_of_nonneg _ _ (div_nonneg d.le pa.le),
    max_mul_of_nonneg _ _ (div_nonneg d.le pa.le),one_mul,← max_assoc,← max_assoc,
    max_eq_left ((div_le_one pa).mpr b),mul_assoc,mul_div_cancel₀ _ pa.ne',mul_assoc]
  congr 2
  rw [div_mul_div_comm,mul_comm (max _ _),mul_div_mul_left _ _ pa.ne']

theorem small_scale (m : ℕ) (s : Shape ω) (v : 0 < m)
    (h : Admissible 1 ε δ 0) (d : 0 < δ) (e : ε ≤ z)
    (f : δ ≤ z*ε) (w : δ ≤ z*ω (space n)) :
    fee n m ω ε δ 0 ≤ z*(1/ε)^m := by
  let a := burst n ω δ
  let b := 1/tol n ε
  have pe := h.acc
  have pz := pe.trans_le e
  have q := (tol_bounds n h.coarse).1
  have ps : 0 ≤ b := (div_pos zero_lt_one q).le
  have pa : 0 < a := d.trans_le (le_max_left _ _)
  have c : b ≤ 1/ε := one_div_le_one_div_of_le pe (le_max_left _ _)
  have g : δ/a ≤ z := by
    rw [div_le_iff₀ pa]
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) pz.le)
    rw [mul_min_of_nonneg _ _ pz.le,mul_one]
    exact le_min (f.trans (mul_le_of_le_one_right pz.le h.coarse)) w
  have t : 1 ≤ z*(1/ε)^m := by
    have j : 1 ≤ 1/ε := (one_le_div pe).mpr h.coarse
    calc
      _ = ε*(1/ε) := by rw [mul_one_div,div_self pe.ne']
      _ ≤ z*(1/ε)^m := mul_le_mul e (le_self_pow₀ j v.ne') (by positivity) pz.le
  have v₁ : b^m ≤ (1/ε)^m := pow_le_pow_left₀ ps c m
  have v₂ : b*δ ≤ z := (mul_le_mul_of_nonneg_right c d.le).trans (by
    rw [one_div,inv_mul_eq_div,div_le_iff₀ pe]; exact f)
  rw [formula n m ω ε _ d,zero_mul,s.zero,max_eq_left pa.le,pow_add,pow_one,
    mul_comm _ (_^m),mul_assoc]
  exact max_le (max_le t ((mul_le_mul v₁ v₂ (by positivity) (by positivity)).trans_eq
    (mul_comm _ _))) ((mul_le_mul v₁ g (by positivity) (by positivity)).trans_eq (mul_comm _ _))

theorem sparse (s : Shape ω) (v : 0 < m)
    (h : Admissible 1 ε δ 0) (d : 0 < δ) (e : ε ≤ z)
    (f : δ ≤ z*ε) (w : δ ≤ z*ω (space n)) (x : Uniform (1+m) ω ε δ 0 M) :
    ∃ D, Grid (1+m) ω n ε δ 0 D ∧ (D:ℝ) ≤
      (upperCost m * Modulus.factor m) * z * M := by
  obtain ⟨D,g,q⟩ := upper n m s h d
  have b := (short_positive s m h.acc h.coarse d h.bounded h.risk h.half).2.1 M x
  have y : (1/ε)^m ≤ Modulus.factor m * M := by
    refine le_trans ?_ b
    rw [Modulus.rate,stage,zero_mul,s.zero,max_eq_left d.le,div_self d.ne',mul_one]
    exact le_max_right _ _
  have u := zero_le_one.trans (upper_one m)
  have p := h.acc.le.trans e
  refine ⟨D,g,q.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left ((small_scale _ s v h d e f w).trans
    (mul_le_mul_of_nonneg_left y p)) u).trans_eq ?_
  ring

end
end Channel.Modulus.Mesh

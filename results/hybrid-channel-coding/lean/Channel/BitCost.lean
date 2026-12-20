import Channel.BitBudget

/-! Rounding the formulas to exact bit budgets. The loss is at most
the ceiling of the base-two logarithm of the comparison factor. -/
namespace Channel.Domain
noncomputable section

def ceilLog (x : ℝ) := Nat.clog 2 ⌈x⌉₊

variable {b M : ℕ} {x y T D L ε δ p : ℝ}

lemma ceilLog_le : ceilLog x ≤ b ↔ x ≤ (2:ℝ)^b := by
  rw [ceilLog,Nat.clog_le_iff_le_pow (by decide : 1 < 2),Nat.ceil_le,Nat.cast_pow,
    Nat.cast_ofNat]

lemma real_log (v : 0 < x) : ceilLog x = ⌈Real.log x / Real.log 2⌉₊ := by
  have t (b : ℕ) : ⌈Real.log x / Real.log 2⌉₊ ≤ b ↔ ceilLog x ≤ b := by
    rw [Nat.ceil_le,div_le_iff₀ (Real.log_pos (by norm_num)),ceilLog_le,
      ← Real.log_pow,Real.log_le_log_iff v (by positivity)]
  exact le_antisymm ((t _).mp le_rfl) ((t _).mpr le_rfl)

lemma log_add (v : 0 ≤ D) (u : x ≤ D*y) : ceilLog x ≤ ceilLog D + ceilLog y := by
  rw [ceilLog_le,pow_add]
  exact u.trans ((mul_le_mul_of_nonneg_left (show y ≤ (2:ℝ)^ceilLog y from ceilLog_le.mp le_rfl) v).trans
    (mul_le_mul_of_nonneg_right (ceilLog_le.mp le_rfl) (by positivity)))

def gap (a b : ℕ) := a-b+(b-a)

lemma bit_loss (v : 1 ≤ D) (a : T ≤ D*M) (e : M ≤ D*T) :
    gap (Nat.clog 2 M) (ceilLog T) ≤ ceilLog D := by
  have l := log_add (zero_le_one.trans v) a
  have q := log_add (zero_le_one.trans v) e
  have g : ceilLog M = Nat.clog 2 M := by rw [ceilLog,Nat.ceil_natCast]
  rw [g] at l q
  rw [gap]
  omega

theorem bit_cost (r k : ℕ) (h : Admissible L ε δ p) :
    let A := allPrice r k (1/ε) L δ
    let B := riskPrice r k (1/ε) L δ p
    let d := ceilLog (factor r k)
    gap (Nat.clog 2 (Mall r k L ε δ)) (ceilLog A) ≤ d ∧
    gap (Nat.clog 2 (Mp r k L ε δ p)) (ceilLog B) ≤ d ∧
    gap (Nat.clog 2 (Mvol r k L ε δ p)) (ceilLog B) ≤ d := by
  obtain ⟨⟨_,f,g⟩,⟨_,a,b⟩,c⟩ := least_sizes r k h
  obtain ⟨_,_,v,_,u,_⟩ := sizes r k h
  obtain ⟨F,z⟩ := (volume_iff h).mp v.1
  have t := factor_one r k
  exact ⟨bit_loss t a b,bit_loss t f g,bit_loss t (c _ F z) ((Nat.cast_le.mpr u).trans g)⟩

end
end Channel.Domain

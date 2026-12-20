import Channel.VolumePacking
import Channel.TurnBudget

/-! Scale of the largest noise permitting a single digital symbol.
For expansion the necessary constants here are dimension independent.
The sufficient constant is fixed by the number of input and output axes. -/
namespace Channel.Roll
open Presentation.Mesh MeasureTheory
noncomputable section

variable {r k M : ℕ} {ε L δ p : ℝ} {C : RealCode r k M L}

lemma volume_bounds (j : 0 < r) (kp : 0 < k) (l : 1 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ) (b : δ ≤ 1) (e : p ≤ 1/2)
    (h : Pass C (uniform r) ε δ p) :
    δ^k ≤ 2*M*(2*ε)^r ∧ (δ/L)^r ≤ 2*M*(2*ε)^r := by
  have t := zero_lt_one.trans_le l
  have simple {a : ℝ} {m : ℕ} (a₀ : 0 < a) (a₁ : a ≤ 1)
      (w : 1-p ≤ M*(Packing.perAxis a:ℝ)^m*(2*ε)^r) :
      a^m ≤ 2*M*(2*ε)^r := by
    have q := Packing.axis a₀ a₁
    calc
      _ ≤ 2*(1-p)*a^m := le_mul_of_one_le_left (by positivity) (by linarith)
      _ ≤ 2*(M*(Packing.perAxis a:ℝ)^m*(2*ε)^r)*a^m :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2*M*(2*ε)^r*((Packing.perAxis a:ℝ)*a)^m := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) q)
  rcases d.eq_or_lt with z|z
  · subst δ
    rw [zero_pow kp.ne',zero_div,zero_pow j.ne']
    constructor <;> positivity
  obtain ⟨v,w⟩ := Packing.volume t u z h
  exact ⟨simple z b v,simple (by positivity) ((div_le_one t).mpr (b.trans l)) w⟩

lemma root (kpos : 0 < k) (t : 0 ≤ ε) (r : ℕ) : (ε^((r:ℝ)/k))^k = ε^r := by
  rw [div_eq_mul_inv, Real.rpow_natCast_mul t,Real.rpow_inv_natCast_pow (by positivity) kpos.ne']

theorem necessary {C : RealCode r k 1 L} (v : 0 < r) (s : r < k)
    (l : 1 ≤ L) (u : 0 ≤ ε) (d : 0 ≤ δ) (b : δ ≤ 1) (e : p ≤ 1/2)
    (h : Pass C (uniform r) ε δ p) :
    δ ≤ 4*(L*ε) ∧ δ ≤ 2*ε^((r:ℝ)/k) := by
  have t := zero_lt_one.trans_le l
  have kp := v.trans s
  obtain ⟨a,g⟩ := volume_bounds v kp l u d b e h
  rw [Nat.cast_one,mul_one] at a g
  constructor
  · have z : δ/L ≤ 2*(2*ε) := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) v.ne').mp
      rw [mul_pow]
      exact g.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) v.ne') (by positivity))
    linarith [(div_le_iff₀ t).mp z]
  apply (pow_le_pow_iff_left₀ d (by positivity) kp.ne').mp
  rw [mul_pow,root kp u]
  rw [mul_pow,← mul_assoc,← pow_succ'] at a
  exact a.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) s) (by positivity))

theorem plateau (v : 0 < r) (s : r < k) (h : Admissible L ε δ p) :
    let T := min (L*ε) (ε^((r:ℝ)/k))
    (loss r k*δ ≤ T → Mall r k L ε δ = 1 ∧ Mp r k L ε δ p = 1) ∧
    (Mp r k L ε δ p = 1 → δ ≤ 4*T) ∧
    (UniformBudget r k L ε δ p 1 → δ ≤ min (4*(L*ε)) (2*ε^((r:ℝ)/k))) := by
  have g : UniformBudget r k L ε δ p 1 → δ ≤ min (4*(L*ε)) (2*ε^((r:ℝ)/k)) := by
    rintro ⟨C,c⟩
    exact le_min_iff.mpr (necessary v s h.slope h.acc.le h.noise h.bounded h.half c)
  dsimp only
  refine ⟨fun f => ?_,fun b => ?_,g⟩
  · have a := mul_nonneg (zero_le_one.trans (loss_one r k)) h.noise
    have q := pow_le_pow_left₀ a (f.trans (min_le_right _ _)) k
    rw [root (v.trans s) h.acc.le] at q
    exact one_all_and_worst
      (one_symbol s h.slope h.acc h.coarse (f.trans (min_le_left _ _)) q) h.risk
  have c := Mp_attained r k δ h.slope h.acc h.coarse h.risk
  rw [b] at c
  obtain ⟨d,a⟩ := le_min_iff.mp (g (c _ (uniform_prior r)))
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  exact le_min d (a.trans (mul_le_mul_of_nonneg_right (by norm_num)
    (Real.rpow_nonneg h.acc.le _)))

end
end Channel.Roll

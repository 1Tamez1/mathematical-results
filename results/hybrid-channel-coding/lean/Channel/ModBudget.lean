import Channel.ModSignals

/-! Simultaneous integer, speed, amplitude, range and erasure constraints
for the one-output modulus code. -/
namespace Channel.Modulus
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {m n B M : ℕ} {ω : ℝ → ℝ} {a L t ε δ p σ R K : ℝ}

def reserve (m : ℕ) := (m:ℝ)+3
def cost (m : ℕ) := rounding 1 (reserve m)

lemma reserve_three (m : ℕ) : 3 ≤ reserve m := le_add_of_nonneg_left (Nat.cast_nonneg _)
lemma reserve_one (m : ℕ) : 1 ≤ reserve m := by linarith [reserve_three m]
lemma cost_one (m : ℕ) : 1 ≤ cost m := rounding_one (by decide) (reserve_one m)

lemma narrow (pB : 0 < B) (d : 0 < δ) (pay : cost m * B ≤ R) :
    24 * amplitude 1 B (4*δ) ≤ R*δ := by
  have v : (stride 1 B:ℝ) ≤ expense 1 * B := by unfold expense; exact_mod_cast stride_bound 1 pB
  have c : 96 * expense 1 ≤ cost m := by
    rw [cost,rounding,Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_left (reserve_three m) (zero_le_one.trans (expense_one 1))]
  have e := (mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) B)).trans pay
  have j : 96 * (stride 1 B:ℝ) ≤ R := by linarith
  rw [amplitude]
  linarith [mul_le_mul_of_nonneg_right j d.le]

lemma obtainable (s : Shape ω) (u : 0 < ε) (v : ε ≤ 1) (d : 0 < δ)
    (b : 0 < p) (e : p ≤ 1) (z : 0 < n) (y : 1 ≤ n*ε) (q : n*ε ≤ 2)
    (m : ℕ) (g : 1 ≤ R) (high : 2*R*δ ≤ ε) (low : 2*R*δ ≤ ω (p*ε)) :
    ∃ M, Short (1+m) ω ε δ p M ∧ (M:ℝ)*R ≤
      overhead 1 m 1 (cost m) * (((n:ℝ)+1)^m + R) := by
  have t := mul_pos b u
  have va := mul_le_one₀ e u.le v
  have l : 1 ≤ ω (p*ε)/(p*ε) := (one_le_div t).mpr (s.lower _ ⟨t.le,va⟩)
  have pr := zero_lt_one.trans_le g
  have full : R*n*δ ≤ 1 := by linarith [mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α:=ℝ) n)]
  have fit : (R*n*δ)^1 ≤ (ω (p*ε)/(p*ε))^1*p := by
    rw [pow_one,pow_one,div_mul_eq_mul_div,le_div_iff₀ t]
    have w := mul_le_mul_of_nonneg_left q (show 0 ≤ R*δ by positivity)
    linarith [mul_le_mul_of_nonneg_right (show R*n*δ*ε ≤ ω (p*ε) by linarith) b.le]
  rcases le_total R (cost m) with a|a
  · have j := flat_bound m 1 1 d g full a
    rw [pow_one] at j
    exact ⟨_,flat_short s (show AllPoints (1+m) 1 1 ε δ _ from
      ⟨_,legal_flat n 1 m δ le_rfl,flat_success 1 m d y z le_rfl⟩) b.le e,j⟩
  obtain ⟨B,pB,pay,base⟩ := floor_base (zero_lt_one.trans_le (cost_one m)) a
  obtain ⟨S,ps,seed,speed,total⟩ := diagonal_spacing (reserve_one m) b e (by positivity) fit
  have bud := valid_base (by decide : 0 < 1) (reserve_one m) z ps pB d pay full speed
  have amp := narrow pB d pay
  have vin := amplitude_pos 1 B (by positivity : 0 < 4*δ)
  have len : 2 * amplitude 1 B (4*δ)*n ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right amp (Nat.cast_nonneg (α:=ℝ) n),
      mul_nonneg vin.le (Nat.cast_nonneg (α:=ℝ) n)]
  have wide : 18 * amplitude 1 B (4*δ) ≤ ω (p*ε) := by linarith
  have smax : (↑(1+m:ℕ) : ℝ) ≤ p*S := by
    simp only [reserve] at seed
    rw [Nat.cast_add,Nat.cast_one]
    linarith
  have bound := alphabet_bound n 1 1 m (cost_one m) pr base
  rw [pow_one] at bound
  refine ⟨_,⟨S,signal_codes s bud t va d y len wide smax,?_⟩,bound⟩
  rw [Nat.cast_add,Nat.cast_one]
  unfold reserve at total
  linarith

end
end Channel.Modulus


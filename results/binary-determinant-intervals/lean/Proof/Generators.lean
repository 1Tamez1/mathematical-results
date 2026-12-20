import Proof.HadamardOrder
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A finite pigeonhole argument for close pairs of products of 2 and a second integer.
It avoids any appeal to distribution theorems for irrational rotations. -/
namespace BD
open Real
noncomputable section

/-- A multiplicative family containing two and a positive integer with
an odd prime divisor. -/
structure BasisPowers (P : ℕ → Prop) (g p : ℕ) : Prop where
  positive : ∀ {a}, P a → 0 < a
  mul : ∀ {a b}, P a → P b → P (a*b)
  pow : ∀ {a}, P a → ∀ i : ℕ, P (a^i)
  dyad : ∀ i : ℕ, P (2^i)
  other : P g
  prime : p.Prime
  odd : ¬ p ∣ 2
  divides : p ∣ g

def exponent (g j : ℕ) := Nat.log 2 (g^j)
def mantissa (g j : ℕ) : ℝ := (g:ℝ)^j / 2^exponent g j

variable {P : ℕ → Prop} {g p : ℕ} (B : BasisPowers P g p)
include B

lemma mantissa_mem (j : ℕ) : 1 ≤ mantissa g j ∧ mantissa g j < 2 := by
  have pg := B.positive B.other
  unfold mantissa
  rw [le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity),one_mul,mul_comm 2,←pow_succ]
  constructor
  · exact_mod_cast Nat.pow_log_le_self 2 (by positivity : g^j ≠ 0)
  exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (g^j)

lemma different_powers {i j : ℕ} (h : i < j) : mantissa g i ≠ mantissa g j := by
  intro e
  have pg := B.positive B.other
  have t : (g:ℝ)^i * 2^exponent g j = (g:ℝ)^j * 2^exponent g i := (div_eq_div_iff (by positivity : (2:ℝ)^exponent g i ≠ 0)
    (by positivity : (2:ℝ)^exponent g j ≠ 0)).mp e
  have u : g^i * 2^exponent g j = g^j * 2^exponent g i := by exact_mod_cast t
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  rw [pow_add g, pow_succ g,mul_assoc,mul_assoc] at u
  have v := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < g^i) u
  have dv : p ∣ 2^exponent g (i+1+k) := by
    rw [v]
    exact dvd_mul_of_dvd_left B.divides _
  exact B.odd (B.prime.dvd_of_dvd_pow dv)

theorem mantissa_injective : Function.Injective (mantissa g) := by
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact (different_powers B h e).elim
  · exact h
  exact (different_powers B h e.symm).elim

lemma near_mantissas {ε : ℝ} (hε : 0 < ε) :
    ∃ i j : ℕ, mantissa g i < mantissa g j ∧ mantissa g j ≤ (1+ε)*mantissa g i := by
  let f (i : ℕ) : Fin ⌈2/ε⌉₊ := ⟨⌊mantissa g i / ε⌋₊, by
    have m := mantissa_mem B i
    exact (Nat.floor_lt (div_nonneg (by linarith : 0 ≤ mantissa g i) hε.le)).mpr
      ((div_lt_div_of_pos_right m.2 hε).trans_le (Nat.le_ceil _))⟩
  obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  have close (a b : ℕ) (u : f a = f b) : mantissa g b ≤ (1+ε)*mantissa g a := by
    have ev : ⌊mantissa g a / ε⌋₊ = ⌊mantissa g b / ε⌋₊ := congrArg Fin.val u
    have ha := (mantissa_mem B a).1
    have l := Nat.floor_le (div_nonneg (by linarith : 0 ≤ mantissa g a) hε.le)
    have r := Nat.lt_succ_floor (mantissa g b / ε)
    rw [← ev,Nat.cast_succ] at r
    have x : mantissa g b / ε < mantissa g a / ε + 1 := by linarith
    have y := (div_lt_iff₀ hε).mp x
    rw [add_mul,div_mul_cancel₀ _ hε.ne',one_mul] at y
    nlinarith
  rcases lt_or_gt_of_ne ((mantissa_injective B).ne h) with l|l
  · exact ⟨i,j,l,close i j e⟩
  exact ⟨j,i,l,close j i e.symm⟩

theorem close_generators {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℕ, P a ∧ P b ∧ a < b ∧ (b:ℝ) ≤ (1+ε)*a := by
  obtain ⟨i,j,l,r⟩ := near_mantissas B hε
  refine ⟨g^i * 2^exponent g j,g^j * 2^exponent g i,B.mul (B.pow B.other _) (B.dyad _),
    B.mul (B.pow B.other _) (B.dyad _),?_,?_⟩
  · unfold mantissa at l
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at l
    exact_mod_cast l
  unfold mantissa at r
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc] at r
  push_cast
  exact r

end
end BD

import Proof.FiniteTransfer
import Proof.Endpoints
import Proof.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The maximum-to-interval comparison, including the small orders. -/
namespace BD
open Real Matrix Presentation.DetRange
open scoped Classical
noncomputable section

def clockBits (n : ℕ) := 1000000 + ⌈1000000 * log (n:ℝ)⌉₊
def transferConstant : ℝ := 4000000000000000
def added (c : ℝ) (n : ℕ) := ⌈c * log (n:ℝ)⌉₊

variable {n m d : ℕ}

variable {A : Square n}

lemma vol_cast (A : Square n) : vol A = (A.det.natAbs : ℝ) := by
  rw [vol,Int.cast_natAbs,Int.cast_abs]

lemma maxi_vol (e : A.det.natAbs = M n) :
    0 < vol A ∧ ∀ B : Square n, Binary B → vol B ≤ vol A := by
  rw [vol_cast,e]
  constructor
  · exact_mod_cast one_le_M n
  intro B h
  rw [vol_cast]; exact_mod_cast le_M h

lemma clock_upper (h : 2 ≤ n) : (clockBits n : ℝ) ≤ 4000000 * log n := by
  have lo := log_lower h
  have u := Nat.ceil_lt_add_one (show 0 ≤ 1000000*log (n:ℝ) by linarith)
  unfold clockBits
  push_cast
  linarith

theorem scale_at (h : cutoff ≤ n) : Scale n (clockBits n) := by
  have hn : 2 ≤ n := (show 2 ≤ cutoff by norm_num [cutoff]).trans h
  constructor
  · exact Nat.le_add_right _ _
  · have c := clock_upper hn
    rw [← Nat.cast_le (α:=ℝ)]
    push_cast
    linarith [log_at_scale h]
  rw [← log_le_iff_le_exp (by exact_mod_cast (show 0 < n by omega))]
  unfold clockBits
  push_cast
  linarith [Nat.le_ceil (1000000 * log (n:ℝ))]

theorem scaled_targets (h : Scale n m) (hd : d ≤ M n) : Realized (n+10000*m) d := by
  haveI : NeZero n := ⟨by have := h.size; omega⟩
  obtain ⟨A,b,e⟩ := maximizer n
  exact finite_transfer h b (maxi_vol e).1 (maxi_vol e).2 (hd.trans e.ge)

/-- The sharper constant for n past the cutoff. -/
theorem interval_large (h : cutoff ≤ n) (hd : d ≤ M n) :
    Realized (n+added 40000000000 n) d := by
  apply (scaled_targets (scale_at h) hd).pad
  apply Nat.add_le_add_left
  rw [← Nat.cast_le (α:=ℝ),added]
  push_cast
  apply le_trans _ (Nat.le_ceil _)
  have hn := (show 2 ≤ cutoff by norm_num [cutoff]).trans h
  linarith [clock_upper hn]

lemma transfer_pos : 0 < transferConstant := by norm_num [transferConstant]

theorem all_orders (h : 2 ≤ n) (hd : d ≤ M n) :
    Realized (n + added transferConstant n) d := by
  rcases le_total cutoff n with hlarge|hsmall
  · apply (interval_large hlarge hd).pad
    apply Nat.add_le_add_left
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_right
      (by norm_num [transferConstant]) (by linarith [log_lower h]))
  have q := scale_at (n:=cutoff) le_rfl
  have base := scaled_targets q (hd.trans (M_mono hsmall))
  have floor : 2*cutoff ≤ added transferConstant n := by
    rw [← Nat.cast_le (α:=ℝ),added]
    apply le_trans _ (Nat.le_ceil _)
    norm_num [cutoff,transferConstant]
    linarith [log_lower h]
  apply base.pad
  have := q.large
  omega

theorem interval_endpoint (h : 2 ≤ n) : M n ≤ bStar (n+added transferConstant n) :=
  lower_bStar (fun _ hd => all_orders h hd)

theorem interval_integer (h : 2 ≤ n) {D : ℤ} (lo : 0 ≤ D) (hi : D ≤ (M n:ℤ)) :
    Entry (n + added transferConstant n) D := by
  have he : (D.toNat:ℤ) = D := Int.toNat_of_nonneg lo
  have hd : D.toNat ≤ M n := by omega
  exact he ▸ realized_iff.mp (all_orders h hd)

/-- Theorem A. One c works for all orders and integer targets. -/
theorem interval_theorem :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ D : ℤ, 0 ≤ D → D ≤ (M n:ℤ) →
      ∃ (U : Square (n+⌈c * log (n:ℝ)⌉₊)) (s j : Fin (n+⌈c * log (n:ℝ)⌉₊)),
        Binary U ∧ U.det = 1 ∧ U⁻¹ j s = D ∧ Binary (U.updateRow s (pick j)) ∧
        (U.updateRow s (pick j)).det = D :=
  ⟨transferConstant,transfer_pos,fun _ hn _ lo hi => interval_integer hn lo hi⟩

end
end BD

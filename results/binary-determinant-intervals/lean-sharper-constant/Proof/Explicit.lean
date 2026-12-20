import Proof.MixedRadix
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exact real-to-integer conversion for the floor bound in Theorem B. -/
namespace BD
open Real Presentation.DetRange
noncomputable section

def explicitSize (n : ℕ) : ℝ := (n:ℝ)^((n:ℝ)/2) * (2:ℝ)^(-(4*(n:ℝ)))

lemma explicit_nonneg (n : ℕ) : 0 ≤ explicitSize n := by
  unfold explicitSize
  positivity

lemma explicit_sq (n : ℕ) : explicitSize n ^ 2 * 2^(8*n) = (n:ℝ)^n := by
  rw [explicitSize,mul_pow,← rpow_mul_natCast (Nat.cast_nonneg n),
    ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_assoc,← rpow_natCast 2 (8*n),
    ← rpow_add (by norm_num : (0:ℝ) < 2)]
  push_cast
  ring_nf
  simp

lemma explicit_iff {n d : ℕ} : d ≤ ⌊explicitSize n⌋₊ ↔ d^2 * 2^(8*n) ≤ n^n := by
  have p := explicit_nonneg n
  rw [Nat.le_floor_iff p,← Nat.cast_le (α:=ℝ) (m:=d^2 * 2^(8*n)) (n:=n^n)]
  push_cast
  rw [← explicit_sq, mul_le_mul_iff_left₀ (by positivity : 0 < (2:ℝ)^(8*n))]
  exact (sq_le_sq₀ (Nat.cast_nonneg d) p).symm

theorem explicit_entry {n d : ℕ} (hn : 1024 ≤ n) (hd : d ≤ ⌊explicitSize n⌋₊) :
    Entry n d := realized_iff.mp (full_range hn (explicit_iff.mp hd))

theorem explicit_endpoint {n : ℕ} (hn : 1024 ≤ n) :
    ⌊(n:ℝ)^((n:ℝ)/2) * (2:ℝ)^(-(4*(n:ℝ)))⌋₊ ≤ bStar n :=
  lower_bStar fun _ hd => full_range hn (explicit_iff.mp hd)

end
end BD

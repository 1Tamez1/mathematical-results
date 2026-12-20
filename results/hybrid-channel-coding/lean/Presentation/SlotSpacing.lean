import Presentation.SlotUniform

/-! Pick the coarsest timing grid whose finite seed family meets
the target failure tolerance. No real-root rounding assumptions. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}
variable {p K W D R Y : ℝ}

lemma spacing (a : 1 ≤ K) (v : 0 < p) (e : 0 < j) (c : 1 ≤ L)
    (b : 0 ≤ Y) (u : Y ≤ 1) (t : Y^j ≤ L^j*p) :
    ∃ S : ℕ, 0 < S ∧ K ≤ p*S^j ∧ S*Y ≤ 2*K*L := by
  have z : 0 < L := zero_lt_one.trans_le c
  have y : 0 < K := zero_lt_one.trans_le a
  obtain ⟨B,h⟩ := exists_nat_gt (K/p)
  have f : (1:ℝ) ≤ B := by
    have r : 0 < B := by exact_mod_cast (div_pos y v).trans h
    exact_mod_cast r
  have q : ∃ S : ℕ, K ≤ p*S^j :=
    ⟨B,(div_le_iff₀' v).mp (h.le.trans (by simpa using pow_le_pow_right₀ f e))⟩
  let S := Nat.find q
  have g : K ≤ p*S^j := Nat.find_spec q
  have m : 0 < S := by
    by_contra! h
    rw [show S = 0 by omega,Nat.cast_zero,zero_pow e.ne',mul_zero] at g
    exact y.not_ge g
  refine ⟨S,m,g,?_⟩
  by_cases h : S = 1
  · rw [h,Nat.cast_one,one_mul]
    exact u.trans (one_le_mul_of_one_le_of_one_le (by linarith) c)
  have i : p * ((S-1:ℕ):ℝ)^j < K :=
    lt_of_not_ge (Nat.find_min q (show S-1 < S by omega))
  have g' : ((S-1:ℕ):ℝ)*Y ≤ K * L := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) e.ne').mp
    rw [mul_pow,mul_pow]
    calc
      _ ≤ ((S-1:ℕ):ℝ)^j * (L^j*p) := mul_le_mul_of_nonneg_left t (by positivity)
      _ = p * ((S-1:ℕ):ℝ)^j * L^j := by ring
      _ ≤ K^j * L^j := mul_le_mul_of_nonneg_right
        (i.le.trans (by simpa using pow_le_pow_right₀ a e)) (by positivity)
  have p' : (S:ℝ) ≤ 2 * ((S-1:ℕ):ℝ) := by exact_mod_cast (show S ≤ 2*(S-1) by omega)
  linarith [mul_le_mul_of_nonneg_right p' b]

end
end Presentation.Mesh

import Presentation.SlotSpacing

/-! Convert an achievable real improvement R to a valid integer
base, including the dimensional loss in the parameters. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}
variable {p K W D R Y : ℝ}

def hurdle (r j : ℕ) := 2 * (r.choose j:ℝ)^2
def expense (k : ℕ) := ((1+(1+k)*Nat.factorial k:ℕ):ℝ)
def rounding (k : ℕ) (K : ℝ) := 32*k*expense k*K

lemma hurdle_one (u : j ≤ r) : 1 ≤ hurdle r j := by
  have t : (1:ℝ) ≤ r.choose j := by exact_mod_cast Nat.choose_pos u
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ t)

lemma expense_one (k : ℕ) : 1 ≤ expense k := by
  unfold expense
  exact_mod_cast (show 1 ≤ 1+(1+k)*Nat.factorial k by omega)

lemma rounding_one (t : 0 < k) (v : 1 ≤ K) : 1 ≤ rounding k K :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast t)) (expense_one k)) v

lemma floor_base (u : 0 < D) (v : D ≤ R) :
    ∃ B : ℕ, 0 < B ∧ D*B ≤ R ∧ R ≤ 2*D*B := by
  let B := ⌊R/D⌋₊
  have z : (1:ℝ) ≤ R/D := (one_le_div u).mpr v
  have b : 0 < B := Nat.le_floor (by simpa using z)
  have f : (B:ℝ) ≤ R/D := Nat.floor_le (zero_le_one.trans z)
  have t : R/D ≤ 2*B := by
    have := Nat.lt_floor_add_one (R/D)
    have g : (1:ℝ) ≤ B := by exact_mod_cast b
    change R/D < (B:ℝ) + 1 at this
    linarith
  exact ⟨B,b,(le_div_iff₀' u).mp f,by linarith [(div_le_iff₀ u).mp t]⟩

lemma valid_base (g : 0 < k) (u : 1 ≤ K) (z : 0 < n)
    (e : 0 < S) (v : 0 < B) (d : 0 < δ)
    (y : rounding k K * B ≤ R) (q : R * n * δ ≤ 1)
    (t : S * (R*n*δ) ≤ 2*K*L) :
    Budget n k B S (4*δ) L := by
  have i : (1:ℝ) ≤ k := by exact_mod_cast g
  have l : (1:ℝ) ≤ n := by exact_mod_cast z
  have w := expense_one k
  have f : (stride k B:ℝ) ≤ expense k * B := by unfold expense; exact_mod_cast stride_bound k v
  have h := mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 4*δ)
  have b : 12 * expense k ≤ rounding k K := by
    rw [rounding]
    have := one_le_mul_of_one_le_of_one_le i u
    linarith [le_mul_of_one_le_right (zero_le_one.trans w) this]
  refine ⟨z,v,e,g,by positivity,?_,?_⟩
  · have c := mul_le_mul h (show (n:ℝ)+2 ≤ 3*n by linarith) (by positivity) (by positivity)
    have a := (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) B)).trans y
    unfold amplitude
    linarith [mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (n:ℝ)*δ)]
  unfold amplitude
  rw [Nat.cast_mul]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 2*K)
  unfold rounding at y
  have a := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2*K*4*n*k*S)
  have c := mul_le_mul_of_nonneg_right y (by positivity : 0 ≤ (n:ℝ)*δ*S)
  linarith

end
end Presentation.Mesh

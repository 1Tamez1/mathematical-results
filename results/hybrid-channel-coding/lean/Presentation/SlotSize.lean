import Presentation.SlotBase

/-! Explicit alphabet size after conversion to integer bins. All
slack factors depend only on dimensions, not on precision or error. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}
variable {p K W D R Y : ℝ}

def extras (k m : ℕ) := ((9^k * ((2^(k+m))^k * 2^k):ℕ):ℝ)
def overhead (k m s : ℕ) (D : ℝ) := (2*D)^s * extras k m

lemma extras_low (k m : ℕ) : (9:ℝ)^k ≤ extras k m := by
  unfold extras
  exact_mod_cast Nat.le_mul_of_pos_right (9^k) (by positivity : 0 < (2^(k+m))^k*2^k)

lemma alphabet_bound (n s k m : ℕ) (u : 1 ≤ D) (v : 0 < R) (y : R ≤ 2*D*B) :
    (alphabet n B s k m:ℝ) * R^s ≤ overhead k m s D * ((n+1:ℝ)^m + R^s) := by
  have p := extras_low k m
  have t : 0 < D := zero_lt_one.trans_le u
  let c := (n+1)^m / B^s
  have e : (c:ℝ) * B^s ≤ (n+1:ℝ)^m :=
    by exact_mod_cast Nat.div_mul_le_self ((n+1)^m) (B^s)
  have f : (c:ℝ) * R^s ≤ (2*D)^s * (n+1:ℝ)^m := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.le y s)
      (Nat.cast_nonneg (α:=ℝ) c)) ?_
    rw [mul_pow]
    linarith [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (2*D)^s)]
  have g : (c+1:ℝ) * R^s ≤ (2*D)^s * ((n+1:ℝ)^m + R^s) := by
    have d := one_le_pow₀ (n:=s) (show (1:ℝ) ≤ 2*D by linarith)
    linarith [le_mul_of_one_le_left (pow_nonneg v.le s) d]
  have z : (alphabet n B s k m:ℝ) = (c+1:ℝ)*extras k m := by
    rw [alphabet,highCount,Nat.cast_mul,Nat.cast_succ]; rfl
  rw [z,overhead]
  linarith [mul_le_mul_of_nonneg_right g ((by positivity : (0:ℝ) ≤ 9^k).trans p)]

lemma flat_bound (m s k : ℕ) (d : 0 < δ) (e : 1 ≤ R)
    (q : R * n * δ ≤ 1) (u : R ≤ D) :
    (flatCount n k m δ:ℝ) * R^s ≤ overhead k m s D * ((n+1:ℝ)^m + R^s) := by
  have t : (period n δ:ℝ) ≤ 9 := by
    have b := le_mul_of_one_le_left (by positivity : 0 ≤ (n:ℝ)*δ) e
    linarith [period_upper n d.le]
  have a := (pow_le_pow_left₀ (by positivity) t k).trans (extras_low k m)
  have f := pow_le_pow_left₀ (zero_le_one.trans e) (show R ≤ 2*D by linarith) s
  rw [flatCount,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_succ,overhead]
  have g := mul_le_mul f a (by positivity) (pow_nonneg (by linarith) _)
  have b := mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ (n+1:ℝ)^m)
  have j := zero_le_one.trans e
  have i := mul_nonneg (le_trans (by positivity) g) (pow_nonneg j s)
  linarith

end
end Presentation.Mesh

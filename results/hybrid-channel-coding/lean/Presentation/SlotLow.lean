import Presentation.SlotConstants

/-! At noise below the approximation tolerance, the integer budget
bound controls a feasible public code with the same error allowance. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}
variable {p K W D R Y : ℝ}
variable {M : ℕ} {x η : ℝ}

lemma Fixed.buy (b : Fixed k m D) (v : j ≤ k) (t : 0 < M) (a : 1 ≤ R)
    (q : (n+1:ℝ)^m ≤ credit k m * M * R^(k-j+1))
    (h : (P:ℝ)*R^(k-j+1) ≤ slackFactor k m j * ((n+1:ℝ)^m + R^(k-j+1))) :
    (P:ℝ) ≤ D*M := by
  let s := k-j+1
  have g : (1:ℝ) ≤ M := by exact_mod_cast t
  have f := pow_pos (zero_lt_one.trans_le a) s
  have l := le_mul_of_one_le_left f.le g
  have e : (n+1:ℝ)^m + R^s ≤ (credit k m + 1) * M * R^s := by
    change _ ≤ _ * R^s at q
    linarith
  apply le_of_mul_le_mul_right _ f
  refine (h.trans (mul_le_mul_of_nonneg_left e (slack_nonneg k m j))).trans ?_
  have z := mul_le_mul_of_nonneg_right (b.stagger j v)
    (by positivity : 0 ≤ (M:ℝ)*R^s)
  linarith

lemma Fixed.low (b : Fixed k m D) (h : RangeOK L ε δ) (a : 0 ≤ p) (e : p ≤ 1)
    (z : 0 < n) (y : 1 ≤ n*ε) (q : n*ε ≤ 2) (u : δ ≤ ε) (t : 0 < M)
    (g : Funded n k m M L δ p) : Transfer k m M L ε δ p D := by
  rcases g with r|⟨j,R,i,v,f,w,l,d,s⟩
  · apply b.projected z y h.positive h.slope a e
    have j : (period n δ:ℝ) ≤ 10 := by
      linarith [period_upper n h.positive.le,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) n)]
    rw [flatCount,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_succ]
    have z' := mul_le_mul (pow_le_pow_left₀ (by positivity) j k) r (by positivity) (by positivity)
    rw [← mul_assoc] at z'
    exact z'.trans (mul_le_mul_of_nonneg_right b.flat (by positivity))
  obtain ⟨P,F,c,H⟩ := achievable m i v z y h.positive h.slope w e f l d
  have J := v.trans (Nat.le_add_right k m)
  exact ⟨P,seedCount (k+m) j p,F,seed_positive w J,
    by rw [mul_comm]; exact (seed_upper w e J).trans (b.seeds j v),b.buy v t f s H,c⟩

end
end Presentation.Mesh

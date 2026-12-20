import Presentation.SlotGain

/-! The number of possible tail bins is controlled by the original
message budget times a power of an admissible gain. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}
variable {p K W D R Y : ℝ}
variable {M : ℕ} {x η : ℝ}

def credit (k m : ℕ) :=
  15^m * (conversion k (quota (k+m) k))^k / quota (k+m) k

lemma credit_pos (k m : ℕ) : 0 < credit k m := by
  have := quota_pos (k+m) k
  unfold credit conversion
  positivity

lemma from_credit (v : 0 < ε) (f : ε ≤ 1) (u : n*ε ≤ 2) (z : s ≤ k)
    (b : 0 < R) (t : quota (k+m) k ≤ (M:ℝ) * (5*ε)^m *
      (conversion k (quota (k+m) k) * R)^s) :
    (n+1:ℝ)^m ≤ credit k m * M * R^s := by
  let η := quota (k+m) k
  let A := conversion k η
  have a : 0 < η := quota_pos _ _
  have g : 1 ≤ A := conversion_low k a (by unfold η; linarith [quota_small (k+m) k])
  have p := zero_lt_one.trans_le g
  have e := pow_le_pow_left₀ (by positivity : 0 ≤ (n+1:ℝ)*(5*ε)) (by linarith : (n+1:ℝ)*(5*ε) ≤ 15) m
  have l := mul_le_mul e (pow_le_pow_right₀ g z) (by positivity) (by positivity)
  have w := mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (n+1:ℝ)^m)
  change η * _ ≤ (M:ℝ)*(5*ε)^m*(A*R)^s * _ at w
  rw [mul_pow A] at w
  rw [mul_pow] at l
  change _ ≤ (15^m * A^k / η) * M * R^s
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ a]
  linarith [mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ (M:ℝ)*R^s)]

def Funded (n k m M : ℕ) (L δ p : ℝ) :=
  (n+1:ℝ)^m ≤ credit k m * M ∨
    ∃ (j : ℕ) (R : ℝ), 0 < j ∧ j ≤ k ∧ 1 ≤ R ∧ 0 < p ∧
      R*n*δ ≤ 1 ∧ (R*n*δ)^j ≤ L^j*p ∧ (n+1:ℝ)^m ≤ credit k m * M * R^(k-j+1)

lemma Opportunity.fund (h : Opportunity k m M L ε δ p)
    (v : 0 < ε) (f : ε ≤ 1) (u : n*ε ≤ 2) (d : 0 < δ) (lp : 0 < L) :
    Funded n k m M L δ p := by
  have a := quota_pos (k+m) k
  rcases h with t|⟨j,w,y,x,c,l,t,z⟩
  · have g := from_credit (k:=k) (m:=m) (M:=M) v f u (Nat.zero_le k) zero_lt_one
      (by simpa using t)
    exact Or.inl (by simpa using g)
  let R := improvement k (quota (k+m) k) ε x
  have b : 0 < R := by unfold R improvement; positivity
  rw [converted k a] at t
  have e := from_credit v f u (show k-j+1 ≤ k by omega) b t
  rcases le_total R 1 with q|q
  · have := credit_pos k m
    exact Or.inl (e.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ b.le q)))
  have g := from_window a (by linarith [quota_small (k+m) k]) v d u c l w z
  have i : 0 < p := pos_of_mul_pos_left ((mul_pos a (pow_pos c _)).trans_le z)
    (by unfold extent; positivity)
  exact Or.inr ⟨j,R,w,y,q,i,g.1,g.2,e⟩

end
end Presentation.Mesh

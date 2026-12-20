import Presentation.SlotSize

/-! The positive-noise achievability theorem for every intermediate
regime. The real improvement R can be chosen freely up to the two stated
constraints. No mesh, extension or decoding assumptions remain. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {n r k j s B S P T i m : ℕ} {l u : Fin k}
variable {ε δ σ L a t : ℝ}
variable {p K W D R Y : ℝ}

def slackFactor (k m j : ℕ) :=
  overhead k m (k-j+1) (rounding k (hurdle (k+m) j))

theorem achievable (m : ℕ) (u : 0 < j) (v : j ≤ k) (z : 0 < n)
    (a : 1 ≤ n*ε) (d : 0 < δ) (c : 1 ≤ L) (y : 0 < p) (e : p ≤ 1)
    (w : 1 ≤ R) (q : R*n*δ ≤ 1) (t : (R*n*δ)^j ≤ L^j*p) :
    ∃ (M : ℕ) (F : Fin (seedCount (k+m) j p) → RealCode (k+m) k M L),
      Public ε δ p F ∧ (M:ℝ)*R^(k-j+1) ≤
        slackFactor k m j * ((n+1:ℝ)^m + R^(k-j+1)) := by
  let K := hurdle (k+m) j
  let D := rounding k K
  have g : 0 < k := u.trans_le v
  have r : 1 ≤ K := hurdle_one (v.trans (Nat.le_add_right k m))
  have b : 1 ≤ D := rounding_one g r
  have l := zero_lt_one.trans_le w
  rcases le_total R D with h|h
  · exact ⟨_,_,(flat_success k m d a z c).shared y.le _,flat_bound _ _ _ d w q h⟩
  obtain ⟨S,hS,A,T⟩ := spacing r y u c (by positivity) q t
  obtain ⟨B,hB,f,b'⟩ := floor_base (zero_lt_one.trans_le b) h
  have budget := valid_base g r z hS hB d f q T
  obtain ⟨F,V⟩ := budget.seeded m v d (by linarith) a y e A
  exact ⟨_,F,V,alphabet_bound _ _ _ _ b l b'⟩

theorem finite_law [Fintype X] (m : ℕ) (u : 0 < j) (v : j ≤ k) (z : 0 < n)
    (a : 1 ≤ n*ε) (d : 0 < δ) (c : 1 ≤ L) (y : 0 < p) (e : p ≤ 1)
    (w : 1 ≤ R) (q : R*n*δ ≤ 1) (t : (R*n*δ)^j ≤ L^j*p)
    (x : X → Vector (k+m)) (f : ∀ i, Cube (x i)) (μ : X → ℝ)
    (g : ∀ i, 0 ≤ μ i) (b : ∑ i, μ i = 1) :
    ∃ (M : ℕ) (C : RealCode (k+m) k M L),
      ∑ i ∈ univ.filter (fun i => ¬C.Good ε δ (x i)), μ i ≤ p ∧ (M:ℝ)*R^(k-j+1) ≤
        slackFactor k m j * ((n+1:ℝ)^m + R^(k-j+1)) := by
  obtain ⟨M,F,P,l⟩ := achievable m u v z a d c y e w q t
  obtain ⟨i,o⟩ := P.select (seed_positive y (v.trans (Nat.le_add_right k m))) x f μ g
  rw [b,mul_one] at o
  exact ⟨M,F i,o,l⟩

end
end Presentation.Mesh

import Channel.BlindRays
import Channel.ReaderPrice

/-! Both types of hidden seed in the singular regime. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh
open scoped Classical
noncomputable section

variable {r k m P M : ℕ} {L ε δ p : ℝ}

open Ray

lemma private_finite_one (r : ℕ) (b : 1 ≤ k) (h : Admissible L ε 0 p) (e : 0 < p) :
    ∃ P, 0 < P ∧ PrivateWith (coins P) r k L ε 0 p 1 ∧ p*P ≤ (r:ℝ)+1 := by
  have l := zero_le_one.trans h.slope
  have v := h.half.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  rcases Nat.eq_zero_or_pos r with z|z
  · subst r
    have a := (everywhere_iff l h.acc.le h.noise).mpr (no_input k ε 0 h.slope)
    exact ⟨1,Nat.one_pos,a.privateWith l h.risk _,by simpa using v⟩
  haveI : Nonempty (Fin r) := ⟨⟨0,z⟩⟩
  let P := ⌈(r:ℝ)/p⌉₊
  have t : 0 < P := Nat.ceil_pos.mpr (by positivity)
  have low : (r:ℝ) ≤ p*P := (div_le_iff₀' e).mp (Nat.le_ceil _)
  have high : p*P ≤ (r:ℝ)+1 := by
    have f : (P:ℝ) < (r:ℝ)/p+1 := Nat.ceil_lt_add_one (by positivity)
    have g := mul_lt_mul_of_pos_left f e
    rw [mul_add,mul_div_cancel₀ _ e.ne'] at g
    linarith
  obtain ⟨n,y,_⟩ := levels_bounds h.acc h.coarse
  haveI := coins_prob t
  refine ⟨P,t,?_,high⟩
  simpa only [Nat.add_sub_of_le b] using
    (blind_finite n h.slope y h.acc.le t low).pad (k-1) l h.acc.le h.noise

theorem private_diffuse_one (r : ℕ) (b : 2 ≤ k) (h : Admissible L ε 0 p) :
    PrivateWith shiftLaw r k L ε 0 p 1 := by
  have l := zero_le_one.trans h.slope
  rcases Nat.eq_zero_or_pos r with z|z
  · subst r
    have a := (everywhere_iff l h.acc.le h.noise).mpr (no_input k ε 0 h.slope)
    exact a.privateWith l h.risk _
  haveI : Nonempty (Fin r) := ⟨⟨0,z⟩⟩
  haveI := shift_prob
  obtain ⟨n,y,_⟩ := levels_bounds h.acc h.coarse
  simpa only [Nat.add_sub_of_le b] using
    (blind_diffuse (r:=r) n h.slope y h.acc.le h.risk).pad (k-2) l h.acc.le h.noise

end
end Channel.Domain

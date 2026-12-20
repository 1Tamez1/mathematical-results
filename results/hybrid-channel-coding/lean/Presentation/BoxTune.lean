import Presentation.BoxDyadic

/-! Choose the different scales simultaneously. Divisibility allows
one common distribution on offsets in all dimensions. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}
variable {w a U p Z : ℝ} {k i j s t l e f : ℕ}

structure Tuned (k : ℕ) (w U a : ℝ) (R : ℕ → ℕ) : Prop where
  caps : ∀ i, i ≤ k → U * (w * R (i+1))^(k-i) ≤ a
  reverse : ∀ j, 0 < j → j ≤ k → a < U * (2 * w * R j)^(k-j+1)

lemma Slack.tune (h : Slack w U a) (k : ℕ) :
    ∃ R : ℕ → ℕ, Scales R (R (k+1)) ∧ Tuned k w U a R := by
  choose b H using fun i : ℕ => h.dyadic (Nat.succ_pos i)
  let v : ℕ → ℕ := fun i => if i = 0 then 0 else b (k-i)
  have t : Monotone v := by
    intro i j p
    by_cases c : i = 0
    · simp [v,c]
    simp only [v,if_neg c,if_neg (show j ≠ 0 by omega)]
    exact h.lower (H _) (H _) (by omega)
  let R (i : ℕ) : ℕ := 2 ^ v i
  have q : ∀ i, R i ∣ R (k+1) := by
    intro i
    rcases le_total i (k+1) with u|u
    · exact pow_dvd_pow _ (t u)
    simp [R,v,show i ≠ 0 by omega,show k-i = 0 by omega]
  have e (i : ℕ) (p : 0 < i) : (R i:ℝ) = 2^b (k-i) := by
    simp [R,v,p.ne']
  refine ⟨R,⟨by simp [R,v],fun _ => by unfold R; positivity,
    fun _ _ z => Nat.pow_le_pow_right (by decide : 0 < 2) (t z),
    fun _ => pow_dvd_pow _ (t (Nat.le_succ _)),q⟩,?_,?_⟩
  · intro i u
    rcases u.eq_or_lt with z|z
    · subst i
      simpa using h.spare.le
    rw [e _ (by omega),show k-i = k-(i+1)+1 by omega]
    exact (H (k-(i+1))).fits
  intro j u _
  rw [e _ u,show 2*w*2^b (k-j) = w * 2^(b (k-j)+1) by ring]
  exact (H (k-j)).fails

end
end Presentation.Mesh

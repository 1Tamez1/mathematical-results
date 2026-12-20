import Channel.ScalarLayer
import Channel.UniformGap
import Channel.Literal

/-! The exact coarse rounding law for every scalar dimension.
All-points lower bounds use only continuity and apply at every noise
level. Full-volume zero-risk codes inherit them at positive noise. -/
namespace Channel.Harper
open Finset
open scoped Classical
noncomputable section

variable {n M : ℕ} {L ε δ : ℝ}

open Presentation.Mesh MeasureTheory

theorem uniform_lower (p : 0 < n) (l : 1 ≤ L) (u : 0 ≤ ε) (e : ε < 1/2)
    (d : 0 < δ) (c : UniformBudget n 1 L ε δ 0 M) : center n ≤ M := by
  obtain ⟨_,w⟩ := c
  obtain ⟨C,j,_,_,f⟩ := w.extend_zero l u
  exact all_lower p (zero_le_one.trans l) le_rfl e ⟨C,j,f _ le_rfl d⟩

theorem positive (p : 0 < n) (l : 1 ≤ L) (u : 0 < ε) (e : ε < 1/2)
    (d : 0 < δ) (a : δ ≤ 1) :
    n.choose (n/2) ≤ Domain.Mvol n 1 L ε δ 0 ∧
    n.choose (n/2) ≤ Mp n 1 L ε δ 0 ∧
    n.choose (n/2) ≤ Mlot n 1 L ε δ 0 := by
  have h : Admissible L ε δ 0 := ⟨l,u,by linarith,d.le,a,le_rfl,by norm_num⟩
  have g := Domain.sizes n 1 h
  have v := uniform_lower p l u.le e d ((Domain.volume_iff h).mp g.2.2.1.1)
  have f := v.trans g.2.2.2.2.1
  exact ⟨v,f,f.trans (min_le_code ((public_orders n 1 h).minimum_bounds.1.worst u.le d.le))⟩

theorem exact (p : 0 < n) (l : 1 ≤ L) (u : 0 < ε) (e : ε < 1/2)
    (b : (n:ℝ) ≤ (n+1:ℝ)*(2*ε)) :
    Mall n 1 L ε 0 = n.choose (n/2) ∧ Mpub n 1 L ε 0 0 = n.choose (n/2) ∧
    IsLeast {M | Domain.Everywhere n 1 L ε 0 M} (n.choose (n/2)) := by
  have a := upper p l u b
  have c := zero_le_one.trans l
  have f := all_lower p c le_rfl e (Mall_attained n 1 0 l u (by linarith))
  have g : Mall n 1 L ε 0 = center n := le_antisymm (min_le_code a) f
  rw [finite_size_zero]
  exact ⟨g,g,(Domain.everywhere_iff c u.le le_rfl).mpr a,
    fun _ h => all_lower p c le_rfl e ((Domain.everywhere_iff c u.le le_rfl).mp h)⟩

theorem three (l : 1 ≤ L) (u : 3/8 ≤ ε) (e : ε < 1/2) : Mall 3 1 L ε 0 = 3 := by
  have h := (exact (n:=3) (by decide) l (by linarith) e (by norm_num; linarith)).1
  exact h

end
end Channel.Harper

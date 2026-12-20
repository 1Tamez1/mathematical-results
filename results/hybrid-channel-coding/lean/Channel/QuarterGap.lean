import Channel.QuarterCode

/-! Exact values of all five operational minima at the quarter threshold
and across the open two-cell range at zero noise. -/
namespace Channel.Quarter
open MeasureTheory Presentation.Mesh Finset Channel.ScalarPlan
open scoped Classical
noncomputable section

variable {L ε δ : ℝ}

lemma weak_min (l : 1 ≤ L) (u : 0 < ε) (v : ε < 1/2)
    (a : Lottery 3 1 L ε 0 0 3) :
    Domain.Mvol 3 1 L ε 0 0 = 3 ∧ Mp 3 1 L ε 0 0 = 3 ∧ Mlot 3 1 L ε 0 0 = 3 := by
  have h : Admissible L ε 0 0 := ⟨l,u,by linarith,le_rfl,zero_le_one,le_rfl,by norm_num⟩
  have c := min_spec (Q:=Lottery 3 1 L ε 0 0) ⟨_,a⟩
  have d := c.worst u.le le_rfl
  have w := min_spec (Q:=Worst 3 1 L ε 0 0) ⟨_,d⟩
  have b := (Domain.volume_iff h).mpr (w _ (uniform_prior 3))
  have g : Domain.Budget (Domain.volumeLaw 3) 1 L ε 0 0 (Domain.Mvol 3 1 L ε 0 0) :=
    min_spec ⟨_,b⟩
  have s := volume_lower l u.le v ((Domain.volume_iff h).mp g)
  have f : Domain.Mvol 3 1 L ε 0 0 ≤ Mp 3 1 L ε 0 0 := min_le_code b
  have j : Mp 3 1 L ε 0 0 ≤ Mlot 3 1 L ε 0 0 := min_le_code d
  have k : Mlot 3 1 L ε 0 0 ≤ 3 := min_le_code a
  exact ⟨by omega,by omega,by omega⟩

theorem exact (l : 1 ≤ L) (d : 0 ≤ δ) (a : δ ≤ 1/4) :
    let V := if δ = 0 then 3 else 4
    Mall 3 1 L (1/4) δ = 4 ∧ Mpub 3 1 L (1/4) δ 0 = 4 ∧
    Domain.Mvol 3 1 L (1/4) δ 0 = V ∧ Mp 3 1 L (1/4) δ 0 = V ∧
    Mlot 3 1 L (1/4) δ 0 = V := by
  obtain ⟨x,y,z⟩ := Harper.at_quarter l d a
  refine ⟨x,y,?_⟩
  rcases d.eq_or_lt with rfl|u
  · simpa only [if_pos (rfl : (0:ℝ) = 0)] using weak_min l (by norm_num) (by norm_num) (lottery l)
  simpa only [if_neg u.ne'] using z u

theorem open_range (l : 1 ≤ L) (u : 1/4 < ε) (v : ε < 1/2) :
    Mall 3 1 L ε 0 = 3 ∧ Mpub 3 1 L ε 0 0 = 3 ∧
    Domain.Mvol 3 1 L ε 0 0 = 3 ∧ Mp 3 1 L ε 0 0 = 3 ∧ Mlot 3 1 L ε 0 0 = 3 := by
  obtain ⟨a,b,c⟩ := binary (r:=3) (by decide) l u v
  have g : 0 < ε := by linarith
  have w := zero_le_one.trans l
  have z : AllPoints 3 1 L ε 0 3 := (Domain.everywhere_iff w g.le le_rfl).mp c.1
  exact ⟨a,b,weak_min l g v (z.lottery w le_rfl)⟩

end
end Channel.Quarter

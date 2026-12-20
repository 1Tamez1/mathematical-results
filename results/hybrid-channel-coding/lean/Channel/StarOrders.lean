import Channel.StarNoise

/-! Exact positive-noise rates in the two-bin regime. Even arbitrarily
small positive noise forces an extra tag above the quarter threshold. -/
namespace Channel.GuardCut
open Finset Presentation.Mesh MeasureTheory Channel.Harper
open scoped Classical
noncomputable section

variable {ε δ L : ℝ}

lemma projection (l : 1 ≤ L) (u : 1/4 ≤ ε) (e : ε < 1/2) (d : δ ≤ ε) :
    AllPoints 3 1 L ε δ 4 := by
  have t := Crossing.projection 1 2 l (show 0 < ε by linarith) d
  have g : ⌈1/(2*ε)⌉₊ = 2 := by
    rw [Nat.ceil_eq_iff (by decide)]
    have q : 0 < 2*ε := by linarith
    rw [lt_div_iff₀ q,div_le_iff₀ q]
    push_cast
    constructor <;> linarith
  simpa only [Digital.count,g] using t

theorem reach (l : 1 ≤ L) (b : 0 < ε) (e : ε < 1/2) (d : 0 < δ)
    (a : AllPoints 3 1 L ε δ 4) :
    Mall 3 1 L ε δ = 4 ∧ Mpub 3 1 L ε δ 0 = 4 ∧
    Domain.Mvol 3 1 L ε δ 0 = 4 ∧ Mp 3 1 L ε δ 0 = 4 ∧ Mlot 3 1 L ε δ 0 = 4 := by
  have c := zero_le_one.trans l
  have z : Mall 3 1 L ε δ = 4 :=
    le_antisymm (min_le_code a) (all_lower c e d (min_spec ⟨_,a⟩))
  have g := a.lottery c le_rfl
  have r : Mlot 3 1 L ε δ 0 ≤ 4 := min_le_code g
  have j := min_spec (Q:=Lottery 3 1 L ε δ 0) ⟨_,g⟩
  have w := j.worst b.le d.le
  have x : Mp 3 1 L ε δ 0 ≤ Mlot 3 1 L ε δ 0 := min_le_code w
  have y := min_spec (Q:=Worst 3 1 L ε δ 0) ⟨_,w⟩
  have t := (Domain.every_law_iff c b.le d.le).mpr y (Domain.volumeLaw 3) (by infer_instance)
  have f : Domain.Mvol 3 1 L ε δ 0 ≤ Mp 3 1 L ε δ 0 := min_le_code t
  have m := min_spec (Q:=Domain.Budget (Domain.volumeLaw 3) 1 L ε δ 0) ⟨_,t⟩
  have u := (Domain.budget_iff (by infer_instance) c b.le d.le).mp m
  rw [Domain.volumeLaw,Domain.val_project (uniform_prior 3)] at u
  have p : 4 ≤ Domain.Mvol 3 1 L ε δ 0 := volume l b.le e d u
  rw [finite_size_zero]
  exact ⟨z,z,by omega,by omega,by omega⟩

theorem positive (l : 1 ≤ L) (u : 1/4 ≤ ε) (e : ε < 1/2) (d : 0 < δ) (a : δ ≤ ε) :
    Mall 3 1 L ε δ = 4 ∧ Mpub 3 1 L ε δ 0 = 4 ∧
    Domain.Mvol 3 1 L ε δ 0 = 4 ∧ Mp 3 1 L ε δ 0 = 4 ∧ Mlot 3 1 L ε δ 0 = 4 :=
  reach l (by linarith) e d (projection l u e a)

theorem jump (l : 1 ≤ L) (u : 1/4 < ε) (e : ε < 1/2) (d : 0 ≤ δ) (a : δ ≤ ε) :
    let V := if δ = 0 then 3 else 4
    Mall 3 1 L ε δ = V ∧ Mpub 3 1 L ε δ 0 = V ∧
    Domain.Mvol 3 1 L ε δ 0 = V ∧ Mp 3 1 L ε δ 0 = V ∧ Mlot 3 1 L ε δ 0 = V := by
  rcases d.eq_or_lt with g|g
  · subst δ
    simpa only [if_pos (rfl : (0:ℝ) = 0)] using Quarter.open_range l u e
  simpa only [if_neg g.ne'] using positive l u.le e g a

end
end Channel.GuardCut

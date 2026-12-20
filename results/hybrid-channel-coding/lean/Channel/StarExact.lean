import Channel.StarLower
import Channel.OneLess
import Channel.FourGap

/-! The upper endpoint of the three-symbol obstruction has a genuine
jump in the noiseless all-points criterion. The four-symbol equality
persists at positive noise up through the quarter-radius endpoint. -/
namespace Channel.Harper
open Finset
open scoped Classical
noncomputable section

variable {L δ : ℝ}

open MeasureTheory

lemma quarter_send (l : 1 ≤ L) (a : δ ≤ 1/4) : AllPoints 3 1 L (1/4) δ 4 := by
  have t := Crossing.projection 1 2 l (by norm_num : (0:ℝ) < 1/4) a
  norm_num [Digital.count] at t
  exact t

theorem at_quarter (l : 1 ≤ L) (d : 0 ≤ δ) (a : δ ≤ 1/4) :
    Mall 3 1 L (1/4) δ = 4 ∧ Mpub 3 1 L (1/4) δ 0 = 4 ∧
    (0 < δ → Domain.Mvol 3 1 L (1/4) δ 0 = 4 ∧
      Mp 3 1 L (1/4) δ 0 = 4 ∧ Mlot 3 1 L (1/4) δ 0 = 4) := by
  have c := zero_le_one.trans l
  have z := quarter_send l a
  have b : Mall 3 1 L (1/4) δ = 4 :=
    le_antisymm (min_le_code z) (quarter_lower c d le_rfl (min_spec ⟨_,z⟩))
  rw [finite_size_zero]
  refine ⟨b,b,fun t => ?_⟩
  have h : Admissible L (1/4) δ 0 := ⟨l,by norm_num,by norm_num,d,by linarith,le_rfl,by norm_num⟩
  have y := Domain.sizes 3 1 h
  obtain ⟨C,p⟩ := (Domain.volume_iff h).mp y.2.2.1.1
  obtain ⟨B,j,_,_,f⟩ := p.extend_zero l (by norm_num)
  have v := quarter_lower c le_rfl le_rfl ⟨B,j,f _ le_rfl t⟩
  have W := y.2.2.2.2.1
  have R := (public_orders 3 1 h).minimum_bounds.1
  have x : Mp 3 1 L (1/4) δ 0 ≤ Mlot 3 1 L (1/4) δ 0 :=
    min_le_code (R.worst h.acc.le h.noise)
  have S : Mlot 3 1 L (1/4) δ 0 ≤ 4 := min_le_code (z.lottery c le_rfl)
  exact ⟨le_antisymm (W.trans (x.trans S)) v,le_antisymm (x.trans S) (v.trans W),
    le_antisymm S (v.trans (W.trans x))⟩

theorem jump_three (l : 1 ≤ L) :
    Mall 3 1 L (1/4) 0 = 4 ∧ ∀ ε : ℝ, 1/4 < ε → ε < 1/2 → Mall 3 1 L ε 0 = 3 :=
  ⟨(at_quarter l le_rfl (by norm_num)).1,fun _ u v =>
    (ScalarPlan.binary (r:=3) (by decide) l u v).1⟩

end
end Channel.Harper

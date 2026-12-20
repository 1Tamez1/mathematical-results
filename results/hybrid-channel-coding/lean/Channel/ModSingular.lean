import Channel.StairLabels
import Channel.NullShift

/-! A noiseless scalar with a prescribed infinite-slope modulus.
The decoder is an inverse table on a countable union of positive levels. -/
namespace Channel.Modulus
open MeasureTheory Presentation.Mesh Ray
open scoped Classical
noncomputable section

variable {ω : ℝ → ℝ} {a ε p : ℝ} {n r : ℕ}

namespace Lengths

variable (A : Lengths ω) (b : Divider) [Nonempty (Fin r)] {x y : Vec r}

def report (n : ℕ) (a : ℝ) (x : Vec r) :=
  b.size (label n a x) * A.stairs (height n a x)

lemma report_range (n : ℕ) (a : ℝ) (x : Vec r) :
    0 ≤ A.report b n a x ∧ A.report b n a x ≤ 1 := by
  exact ⟨mul_nonneg (b.size_pos _).le (A.nonneg _),
    (mul_le_of_le_one_right (b.size_pos _).le (A.unit _)).trans
      ((b.size_le _).trans (by norm_num))⟩

lemma report_side (s : Shape ω) (u : 0 < n) (a : ℝ)
    {t : ℝ} (q : 0 ≤ t) (v : t ≤ 1) (g : Within t x y) :
    A.report b n a x ≤ A.report b n a y + ω t := by
  have nn := q.trans (s.lower _ ⟨q,v⟩)
  have pay : b.size (label n a x) * (4*ω t) ≤ ω t := by
    refine (mul_le_mul_of_nonneg_right (b.size_le _) (by positivity : 0 ≤ 4*ω t)).trans_eq ?_
    ring
  by_cases e : label n a x = label n a y
  · have f := A.modulus s q v (height_move u a g)
    have h := mul_le_mul_of_nonneg_left f (b.size_pos (label n a x)).le
    rw [mul_add] at h
    rw [report,report,← e]
    exact h.trans (add_le_add le_rfl pay)
  have f := A.modulus s (x:=0) (y:=height n a x) q v (by
    rw [zero_add]; exact height_across u g e)
  rw [A.zero s,zero_add] at f
  exact (mul_le_mul_of_nonneg_left f (b.size_pos (label n a x)).le).trans
    (pay.trans (le_add_of_nonneg_left (A.report_range b n a y).1))

def singular (r : ℕ) [Nonempty (Fin r)] (s : Shape ω) (u : 0 < n) (a : ℝ) : Code r 1 ω where
  analog x _ := A.report b n a x
  digital _ := 0
  decode _ z := inverseTable b.stamp (fun p : Label r × ↥palette => corner n a p.1) (z 0)
  bounded := fun x _ _ => A.report_range b n a x
  control := by
    intro x y vx vy _
    have c := cube_dist vx vy
    have d := (within_dist dist_nonneg).mpr (le_refl (dist x y))
    exact ⟨A.report_side b s u a dist_nonneg c d,A.report_side b s u a dist_nonneg c d.flip⟩
  tag := measurable_const
  table := (inverseTable_borel b.stamp (fun p : Label r × ↥palette => corner n a p.1)).comp
    ((show Measurable (fun x : Vec 1 => x 0) from measurable_pi_apply _).comp measurable_snd)

lemma signal_good (s : Shape ω) (u : 0 < n) (t : 1 ≤ n*ε)
    (v : height n a x ∉ A.dust) : (A.singular b r s u a).Good ε 0 x := by
  intro z hz
  rw [← within_zero hz]
  let w : ↥palette := ⟨A.stairs (height n a x),A.level_on_gap s (height_box u a x).1 v⟩
  change Within ε x (inverseTable b.stamp (fun p : Label r × ↥palette => corner n a p.1)
    (b.stamp (label n a x,w)))
  rw [inverseTable_hit _ b.stamp_injective]
  exact corner_close a x u t

end Lengths

theorem infinite_zero (s : Shape ω) (v : Steep ω) (r : ℕ)
    (u : 0 < ε) (e : ε ≤ 1) (hp : 0 ≤ p) :
    Worst r ω ε 0 p 1 ∧ size r ω ε 0 p = 1 := by
  suffices w : Worst r ω ε 0 p 1 from ⟨w,single_message w (fun _ c => c.one)⟩
  rcases Nat.eq_zero_or_pos r with z|z
  · subst r
    exact flat s ((no_input 1 _ _ le_rfl).worst hp)
  haveI : Nonempty (Fin r) := ⟨⟨0,z⟩⟩
  obtain ⟨A⟩ := lengths_exist s
  obtain ⟨b⟩ := divider_exists
  obtain ⟨q,w,_⟩ := levels_bounds u e
  intro μ prior
  haveI := prior.1
  obtain ⟨a,h⟩ := shift_null q A.dust_borel (A.dust_null s v) μ
  exact ⟨A.singular b r s q a,{x | height (levels ε) a x ∈ A.dust},
    (height_continuous q a).measurable A.dust_borel,
    by rw [Measure.real,h,ENNReal.toReal_zero]; exact hp,
    fun _ _ g => A.signal_good b s q w g⟩

end
end Channel.Modulus


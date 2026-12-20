import Channel.Tents

/-! Exact one-message results at zero noise. The exceptional set need
not be small for every law at once. The shift is chosen after the law. -/
namespace Channel
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {r n k : ℕ} {a L ε p : ℝ}

namespace Ray

def pair (r : ℕ) [Nonempty (Fin r)] (a : ℝ) (u : 0 < n) (l : 1 ≤ L) :
    RealCode r 2 1 L where
  analog x i := if i = 0 then height n a x else tent n a 1 x
  digital _ := 0
  decode _ y := inverseTable mark (corner n a) (y 1 / y 0)
  bounded := by
    intro x _ i
    dsimp only
    split
    · exact height_box u a x
    exact ⟨(tent_bounds u zero_le_one a x).1,
      (tent_bounds u zero_le_one a x).2.trans (height_box u a x).2⟩
  lip := by
    intro x y t _ _ h g i
    have w : Within t y x := fun i => (g i).symm
    have q := le_mul_of_one_le_left h l
    dsimp only
    split
    · exact ⟨(height_move u a g).trans (add_le_add le_rfl q),
        (height_move u a w).trans (add_le_add le_rfl q)⟩
    exact ⟨(tent_move u zero_le_one a h g).trans (add_le_add le_rfl q),
      (tent_move u zero_le_one a h w).trans (add_le_add le_rfl q)⟩

lemma pair_legal [Nonempty (Fin r)] (a : ℝ) (u : 0 < n) (l : 1 ≤ L) :
    Legal (pair r a u l) := by
  have m (i : Fin 2) : Measurable (fun z : Fin 1 × Vec 2 => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact ⟨measurable_const,(inverseTable_borel mark (corner n a)).comp ((m 1).div (m 0))⟩

lemma pair_good [Nonempty (Fin r)] {x : Vec r} (u : 0 < n) (l : 1 ≤ L)
    (y : 1 ≤ n*ε) (w : 0 < height n a x) : (pair r a u l).Good ε 0 x := by
  intro z hz
  rw [← within_zero hz]
  simp only [pair,one_ne_zero,if_false,if_true,tent,min_eq_right (height_box u a x).2,
    mul_div_cancel_left₀ _ w.ne', inverseTable_hit _ mark_inj]
  exact corner_close _ _ u y

lemma pair_worst (r : ℕ) (u : 0 < ε) (v : ε ≤ 1) (l : 1 ≤ L) (q : 0 ≤ p) :
    Worst r 2 L ε 0 p 1 := by
  rcases Nat.eq_zero_or_pos r with z|z
  · subst r
    exact (no_input 2 _ _ l).worst q
  haveI : Nonempty (Fin r) := ⟨⟨0,z⟩⟩
  obtain ⟨n,y,_⟩ := levels_bounds u v
  intro μ prior
  haveI := prior.1
  obtain ⟨a,b⟩ := shift μ (levels ε)
  refine ⟨pair r a n l,pair_legal _ _ _,{x | height (levels ε) a x ≤ 0},
    measurableSet_le (height_continuous n a).measurable measurable_const,?_,
    fun _ _ g => pair_good n l y (lt_of_not_ge g)⟩
  rw [Measure.real,no_walls n b,ENNReal.toReal_zero]
  exact q

lemma scalar_worst (r : ℕ) (u : 0 < ε) (v : ε ≤ 1) (l : 1 ≤ L) (q : 0 < p) :
    Worst r 1 L ε 0 p 1 := by
  rcases Nat.eq_zero_or_pos r with z|z
  · subst r
    exact (no_input 1 _ _ l).worst q.le
  haveI : Nonempty (Fin r) := ⟨⟨0,z⟩⟩
  obtain ⟨n,y,_⟩ := levels_bounds u v
  intro μ prior
  haveI := prior.1
  obtain ⟨a,b⟩ := shift μ (levels ε)
  obtain ⟨c,w,f⟩ := thin n b q
  exact ⟨scalar r a n w l,scalar_legal _ _ _ _,{x | height (levels ε) a x ≤ c},
    measurableSet_le (height_continuous n a).measurable measurable_const,f,
    fun _ _ g => scalar_good n w l y (lt_of_not_ge g).le⟩

end Ray

theorem noiseless_one (r : ℕ) (u : 0 < ε) (v : ε ≤ 1) (l : 1 ≤ L) (q : 0 ≤ p)
    (b : r ≤ k ∨ 2 ≤ k ∨ 1 ≤ k ∧ 0 < p) :
    Worst r k L ε 0 p 1 ∧ Mp r k L ε 0 p = 1 := by
  suffices g : Worst r k L ε 0 p 1 from ⟨g,single_message g (fun _ c => c.one)⟩
  rcases b with b|b|⟨b,t⟩
  · exact (identity_noiseless b l u.le).worst q
  · simpa only [Nat.add_sub_of_le b] using
      (Ray.pair_worst r u v l q).pad (k-2) (zero_le_one.trans l)
  simpa only [Nat.add_sub_of_le b] using
    (Ray.scalar_worst r u v l t).pad (k-1) (zero_le_one.trans l)

end
end Channel

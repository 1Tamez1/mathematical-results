import Channel.Cells
import Channel.Countable

/-! Noiseless encoders with a common shifted grid. The second coordinate
of a ray and the scalar code use the same truncated distance profile. -/
namespace Channel.Ray
open Presentation.Mesh MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section

variable {r n : ℕ} [Nonempty (Fin r)] {a t c L ε p : ℝ} {μ : Measure (Vec r)} {x y : Vec r}

def tent (n : ℕ) (a c : ℝ) (x : Vec r) :=
  min c (height n a x) * mark (label n a x)

lemma tent_bounds (u : 0 < n) (v : 0 ≤ c) (a : ℝ) (x : Vec r) :
    0 ≤ tent n a c x ∧ tent n a c x ≤ height n a x := by
  have b := height_box u a x
  have f := le_min v b.1
  exact ⟨mul_nonneg f (mark_pos _).le,
    (mul_le_of_le_one_right f (mark_le _)).trans (min_le_right _ _)⟩

lemma tent_move (u : 0 < n) (v : 0 ≤ c) (a : ℝ) (z : 0 ≤ t) (w : Within t x y) :
    tent n a c x ≤ tent n a c y + t := by
  by_cases e : label n a x = label n a y
  · have f : min c (height n a x) ≤ min c (height n a y) + t := by
      rw [← min_add_add_right]
      exact min_le_min (le_add_of_nonneg_right z) (height_move u a w)
    have g := mul_le_mul_of_nonneg_right f (mark_pos (label n a y)).le
    rw [tent,tent,e]
    linarith [mul_le_of_le_one_right z (mark_le (label n a y))]
  exact ((tent_bounds u v a x).2.trans (height_across u w e)).trans
    (le_add_of_nonneg_left (tent_bounds u v a y).1)

lemma thin (u : 0 < n) (b : avoids μ n a) [IsFiniteMeasure μ] (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ μ.real {x | height n a x ≤ c} ≤ p := by
  let S (i : ℕ) := {x : Vec r | height n a x ≤ 1 / ((i:ℝ)+1)}
  have ms (i : ℕ) : MeasurableSet (S i) :=
    measurableSet_le (height_continuous u a).measurable measurable_const
  have mono : Antitone S := by
    intro i j e x hx
    exact le_trans hx (one_div_le_one_div_of_le (by positivity)
      (add_le_add (by exact_mod_cast e : (i:ℝ) ≤ j) le_rfl))
  have z : μ (⋂ i, S i) = 0 := by
    refine measure_mono_null ?_ (no_walls u b)
    intro x h
    exact ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall (fun i => Set.mem_iInter.mp h i))
  have t := tendsto_measure_iInter_atTop
    (μ:=μ) (fun i => (ms i).nullMeasurableSet) mono ⟨0,measure_ne_top μ _⟩
  rw [z] at t
  obtain ⟨i,w⟩ := (t.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hp))).exists
  refine ⟨1/((i:ℝ)+1),by positivity,?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top w.le).trans_eq (ENNReal.toReal_ofReal hp.le)

omit [Nonempty (Fin r)] in
lemma within_zero {x y : Vec r} (h : Within 0 x y) : x = y :=
  dist_le_zero.mp ((within_dist le_rfl).mp h)

def scalar (r : ℕ) [Nonempty (Fin r)] (a : ℝ) (u : 0 < n) (v : 0 < c) (l : 1 ≤ L) :
    RealCode r 1 1 L where
  analog x _ := tent n a c x
  digital _ := 0
  decode _ y := inverseTable mark (corner n a) (y 0 / c)
  bounded := fun {x} _ _ => ⟨(tent_bounds u v.le a x).1,
    (tent_bounds u v.le a x).2.trans (height_box u a x).2⟩
  lip := by
    intro x y t _ _ h g _
    have w : Within t y x := fun i => (g i).symm
    have q := le_mul_of_one_le_left h l
    exact ⟨(tent_move u v.le a h g).trans (add_le_add le_rfl q),
      (tent_move u v.le a h w).trans (add_le_add le_rfl q)⟩

lemma scalar_legal (a : ℝ) (u : 0 < n) (v : 0 < c) (l : 1 ≤ L) :
    Legal (scalar r a u v l) := by
  have m : Measurable (fun z : Fin 1 × Vec 1 => z.2 0) :=
    (measurable_pi_apply 0).comp measurable_snd
  exact ⟨measurable_const,(inverseTable_borel mark (corner n a)).comp (m.div_const c)⟩

lemma scalar_good (u : 0 < n) (v : 0 < c) (l : 1 ≤ L) (y : 1 ≤ n*ε)
    (w : c ≤ height n a x) : (scalar r a u v l).Good ε 0 x := by
  intro z hz
  rw [← within_zero hz]
  simp only [scalar,tent,min_eq_left w,mul_div_cancel_left₀ _ v.ne',
    inverseTable_hit _ mark_inj]
  exact corner_close _ _ u y

end
end Channel.Ray

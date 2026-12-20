import Channel.Domain
import Channel.PairTest

/-! Measurable reconstruction from coincident observations on a
standard Borel domain, with no compactness or slack assumptions. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh
open scoped Classical
noncomputable section

variable {A Z : Type} [MeasurableSpace A] [MeasurableSpace Z]
    [StandardBorelSpace A] [StandardBorelSpace Z] {V : Set A} {obs : A → Z}
    {r k M : ℕ} {u : A → X r} {ε δ L : ℝ}

open Set

lemma threshold {v : A → ℝ} (a : MeasurableSet V) (m : Measurable obs) (b : Measurable v)
    (d : ∀ x ∈ V, ∀ y ∈ V, obs x = obs y → v x ≤ v y + 2*ε) (q : ℝ) :
    ∃ B : Set Z, MeasurableSet B ∧
      (∀ x ∈ V, q < v x - ε → obs x ∈ B) ∧ (∀ x ∈ V, obs x ∈ B → q ≤ v x + ε) := by
  letI := upgradeStandardBorel Z
  let S := V ∩ {x | q < v x - ε}
  let T := V ∩ {x | v x + ε < q}
  have s : MeasurableSet S := a.inter (measurableSet_lt measurable_const (b.sub_const _))
  have t : MeasurableSet T := a.inter (measurableSet_lt (b.add_const _) measurable_const)
  have e : Disjoint (obs '' S) (obs '' T) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,⟨hx,c⟩,rfl⟩ ⟨y,⟨hy,f⟩,h⟩
    change q < v x - ε at c
    change v y + ε < q at f
    linarith [d x hx y hy h.symm]
  obtain ⟨B,h,g,f⟩ := (s.analyticSet_image m).measurablySeparable (t.analyticSet_image m) e
  exact ⟨B,f,fun x hx c => h ⟨x,⟨hx,c⟩,rfl⟩,fun x hx c => le_of_not_gt fun w =>
    Set.disjoint_left.mp g ⟨x,⟨hx,w⟩,rfl⟩ c⟩

lemma scalar_center {v : A → ℝ} (a : MeasurableSet V) (m : Measurable obs) (b : Measurable v)
    (e : 0 ≤ ε) (w : ∀ x ∈ V, 0 ≤ v x ∧ v x ≤ 1)
    (d : ∀ x ∈ V, ∀ y ∈ V, obs x = obs y → v x ≤ v y + 2*ε) :
    ∃ g : Z → ℝ, Measurable g ∧ (∀ z, 0 ≤ g z ∧ g z ≤ 1) ∧
      ∀ x ∈ V, v x ≤ g (obs x) + ε ∧ g (obs x) ≤ v x + ε := by
  choose B c h f using fun t : ℚ => threshold a m b d (t:ℝ)
  let cutValue (t : ℚ) (z : Z) := if z ∈ B t then min 1 (max 0 (t:ℝ)) else 0
  have j (t : ℚ) : Measurable (cutValue t) := measurable_const.ite (c t) measurable_const
  have b1 (z t) : cutValue t z ≤ 1 := by unfold cutValue; split <;> simp
  have b0 (z t) : 0 ≤ cutValue t z := by unfold cutValue; split <;> simp
  let g (z : Z) := ⨆ t, cutValue t z
  have r (z t) : cutValue t z ≤ g z :=
    le_ciSup (f:=fun i => cutValue i z) ⟨1,by rintro _ ⟨i,rfl⟩; exact b1 z i⟩ t
  have s (z) : 0 ≤ g z ∧ g z ≤ 1 := ⟨(b0 z 0).trans (r z 0),ciSup_le (b1 z)⟩
  refine ⟨g,Measurable.iSup j,s,fun x hx => ⟨?_,?_⟩⟩
  · rw [← sub_le_iff_le_add]
    by_contra! p
    obtain ⟨t,u,y⟩ := exists_rat_btwn p
    have q := r (obs x) t
    have t0 := (s (obs x)).1.trans u.le
    have t1 : (t:ℝ) ≤ 1 := by linarith [(w x hx).2]
    unfold cutValue at q
    rw [if_pos (h t _ hx y),max_eq_right t0,min_eq_right t1] at q
    exact u.not_ge q
  apply ciSup_le
  intro t
  have n := add_nonneg (w x hx).1 e
  unfold cutValue
  split
  next v => exact (min_le_right _ _).trans (max_le n (f t _ hx v))
  exact n

theorem center (a : MeasurableSet V) (m : Measurable obs) (b : Measurable u)
    (e : 0 ≤ ε) (d : ∀ x ∈ V, ∀ y ∈ V, obs x = obs y → dist (u x) (u y) ≤ 2*ε) :
    ∃ g : Z → X r, Measurable g ∧ ∀ x ∈ V, dist (u x) (g (obs x)) ≤ ε := by
  have v (i : Fin r) : Measurable (fun x => (u x).val i) :=
    (measurable_pi_apply i).comp (measurable_subtype_coe.comp b)
  have h (i : Fin r) (x) (hx : x ∈ V) (y) (hy : y ∈ V) (c : obs x = obs y) :
      (u x).val i ≤ (u y).val i + 2*ε :=
    (((within_dist (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) e)).mpr
      (show dist (u x).val (u y).val ≤ 2*ε from d x hx y hy c)) i).1
  choose g j w q using fun i => scalar_center a m (v i) e
    (fun x _ => (u x).property i) (h i)
  have f : Measurable (fun z i => g i z) := measurable_pi_lambda _ j
  refine ⟨fun z => ⟨fun i => g i z,fun i => w i z⟩,f.subtype_mk,fun x hx => ?_⟩
  exact (within_dist e).mp (show Within ε (u x).val (fun i => g i (obs x)) from
    fun i => q i x hx)

end
end Channel.Domain

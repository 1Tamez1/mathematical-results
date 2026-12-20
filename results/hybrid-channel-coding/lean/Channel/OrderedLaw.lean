import Channel.Ordered
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The law of order statistics on the whole unit cube. Coordinate
ties lie in proper linear subspaces. No exceptional set is used to
establish the coding implications. -/
namespace Channel.Simplex
open Presentation.Mesh MeasureTheory Query
open scoped Classical ENNReal
noncomputable section

variable {r : ℕ}

def chamber (r : ℕ) := {x : Vec r | Cube x ∧ Monotone x}

lemma chamber_meas (r : ℕ) : MeasurableSet (chamber r) := by
  have e : chamber r = unitBox r ∩ ⋂ i : Fin r, ⋂ j : Fin r, ⋂ _ : i ≤ j,
      {x : Vec r | x i ≤ x j} := by
    ext x
    simp only [chamber,unitBox,Set.mem_inter_iff,Set.mem_setOf,Set.mem_iInter,Monotone]
  rw [e]
  exact (box_measurable r).inter (MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))

lemma uniform_closed (r : ℕ) : uniform r = volume.restrict (unitBox r) := by
  have v : volume (unitBox r) = 1 := by
    have e : unitBox r = Set.Icc (0:Vec r) 1 := by
      ext x
      exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,
        fun h i => ⟨h.1 i,h.2 i⟩⟩
    simp [e,Real.volume_Icc_pi]
  apply Measure.restrict_congr_set
  have sub : little 0 r ⊆ unitBox r := fun x hx i =>
    ⟨(little_mem.mp hx i).1,by simpa using (little_mem.mp hx i).2.le⟩
  exact ae_eq_of_subset_of_measure_ge sub (by simp [v,little_volume])
    (little_borel 0 r).nullMeasurableSet (by simp [v])

lemma equal_null {i j : Fin r} (h : i ≠ j) : volume {x : Vec r | x i = x j} = 0 := by
  let f : Vec r →ₗ[ℝ] ℝ := (LinearMap.proj i : Vec r →ₗ[ℝ] ℝ) - (LinearMap.proj j : Vec r →ₗ[ℝ] ℝ)
  have e : {x : Vec r | x i = x j} = (LinearMap.ker f : Set (Vec r)) := by
    ext x
    change x i = x j ↔ x i - x j = 0
    exact sub_eq_zero.symm
  rw [e]
  apply volume.addHaar_submodule
  intro u
  let x : Vec r := fun l => if l = i then 1 else 0
  have g : x ∈ LinearMap.ker f := u.symm ▸ Submodule.mem_top
  change x i - x j = 0 at g
  simp [x,h.symm] at g

def arrange (σ : Perm r) (x : Vec r) := x ∘ σ

lemma preserved (σ : Perm r) : MeasurePreserving (arrange σ) volume volume :=
  volume_preserving_arrowCongr' σ.symm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)

lemma perms_disjoint (S : Set (Vec r)) :
    Pairwise (fun σ τ : Perm r => AEDisjoint volume
      (arrange σ ⁻¹' (S ∩ chamber r)) (arrange τ ⁻¹' (S ∩ chamber r))) := by
  intro σ τ h
  obtain ⟨i,u⟩ := Function.ne_iff.mp (show (σ : Fin r → Fin r) ≠ τ from
    fun e => h (Equiv.ext (congrFun e)))
  apply measure_mono_null _ (equal_null u)
  rintro x ⟨a,b⟩
  exact congrFun (Tuple.unique_monotone (f:=x) (σ:=σ) (τ:=τ) a.2.2 b.2.2) i

lemma perms_cover (S : Set (Vec r)) :
    ord ⁻¹' S ∩ unitBox r = ⋃ σ : Perm r, arrange σ ⁻¹' (S ∩ chamber r) := by
  ext x
  constructor
  · rintro ⟨u,v⟩
    exact Set.mem_iUnion.mpr ⟨Tuple.sort x,u,ord_in v,ord_mono _⟩
  intro h
  obtain ⟨σ,u,v,g⟩ := Set.mem_iUnion.mp h
  have e : arrange σ x = ord x := Tuple.comp_sort_eq_comp_iff_monotone.mpr g
  refine ⟨show ord x ∈ S from e ▸ u,fun i => ?_⟩
  simpa only [arrange,Function.comp_apply,Equiv.apply_symm_apply] using v (σ.symm i)

lemma count_eq (r : ℕ) : count r = r.factorial := by simp [count,Perm,Fintype.card_perm]

theorem ord_law (r : ℕ) :
    (uniform r).map ord = (r.factorial : ℝ≥0∞) • volume.restrict (chamber r) := by
  ext S h
  have g := h.inter (chamber_meas r)
  rw [uniform_closed,Measure.map_apply (ord_cont _).measurable h,
      Measure.restrict_apply ((ord_cont _).measurable h),perms_cover,
      measure_iUnion₀ (perms_disjoint S) (fun σ =>
        ((preserved σ).measurable g).nullMeasurableSet),tsum_fintype]
  have e (σ : Perm r) : volume (arrange σ ⁻¹' (S ∩ chamber r)) = volume (S ∩ chamber r) :=
    (preserved σ).measure_preimage g.nullMeasurableSet
  simp only [e,Finset.sum_const,Finset.card_univ,show Fintype.card (Perm r) = _ from count_eq r,
    nsmul_eq_mul,Measure.smul_apply,Measure.restrict_apply h,smul_eq_mul]

end
end Channel.Simplex

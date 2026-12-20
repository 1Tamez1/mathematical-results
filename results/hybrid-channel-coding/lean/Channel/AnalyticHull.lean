import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-! Universal measurability for analytic sets under finite measures.
For each finite prefix take a Borel envelope of its image. Away from
countably many null sets each occupied envelope has a child, and lies in
the closure of its actual image. Following children gives a witness. -/
namespace Channel.Hull
open MeasureTheory PiNat Filter Set
open scoped Classical
noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

lemma minimal {s t : Set α} (e : s ⊆ t) (h : MeasurableSet t) :
    ∀ᵐ x ∂μ, x ∈ toMeasurable μ s → x ∈ t := by
  let v := toMeasurable μ s
  have b : μ v ≤ μ (v ∩ t) :=
    (measure_toMeasurable s).le.trans (measure_mono (subset_inter (subset_toMeasurable μ s) e))
  have g : (v ∩ t : Set α) =ᵐ[μ] v := ae_eq_of_subset_of_measure_ge inter_subset_left b
    ((measurableSet_toMeasurable _ _).inter h).nullMeasurableSet (measure_ne_top _ _)
  exact g.mem_iff.mono fun _ u hx => (u.mpr hx).2

abbrev Seq := ℕ → ℕ
def branch (a : List ℕ) := {w : Seq | res w a.length = a}

lemma branches (a : List ℕ) : branch a = ⋃ i, branch (i :: a) := by
  ext w
  simp [branch]

lemma all_prefix {P : List ℕ → Prop} (start : P []) (next : ∀ a, P a → ∃ i, P (i::a)) :
    ∃ w : Seq, ∀ n, P (res w n) := by
  let pick (a : List ℕ) := if h : P a then (next a h).choose else 0
  let path : ℕ → List ℕ := Nat.rec [] (fun _ a => pick a :: a)
  let w (n : ℕ) := pick (path n)
  have e (n : ℕ) : res w n = path n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [res_succ,ih]
  refine ⟨w,fun n => ?_⟩
  rw [e]
  induction n with
  | zero => exact start
  | succ n ih =>
    change P (pick (path n) :: path n)
    unfold pick
    rw [dif_pos ih]
    exact (next _ ih).choose_spec

variable [TopologicalSpace α] [OpensMeasurableSpace α] [T2Space α]

omit [MeasurableSpace α] [OpensMeasurableSpace α] in
lemma long_prefix {f : Seq → α} (hf : Continuous f) {x : α} {w : Seq}
    (h : ∀ n, x ∈ closure (f '' branch (res w n))) : f w = x := by
  by_contra v
  obtain ⟨U,V,u,t,z,g,d⟩ := t2_separation v
  obtain ⟨_,⟨a,n,rfl⟩,s,b⟩ :=
    (isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open
      (show w ∈ f ⁻¹' U from z) (u.preimage hf)
  rw [← mem_cylinder_iff_eq.mp s,cylinder_eq_res] at b
  obtain ⟨_,hv,y,q,rfl⟩ := mem_closure_iff.mp (h n) V t g
  simp only [branch,res_length,mem_setOf] at q
  exact Set.disjoint_left.mp d (b q) hv

lemma range_null_measurable {f : Seq → α} (hf : Continuous f) :
    NullMeasurableSet (range f) μ := by
  let S (a : List ℕ) := f '' branch a
  let H (a : List ℕ) := toMeasurable μ (S a)
  have sub (a : List ℕ) : S a ⊆ ⋃ i, H (i::a) := by
    unfold S
    rw [branches,image_iUnion]
    exact iUnion_mono fun i => subset_toMeasurable _ _
  have g : ∀ᵐ x ∂μ, ∀ a, x ∈ H a → x ∈ closure (S a) ∧ ∃ i, x ∈ H (i::a) := by
    refine ae_all_iff.mpr fun a => ?_
    have v := minimal (μ:=μ) (s:=S a) subset_closure isClosed_closure.measurableSet
    have w := minimal (μ:=μ) (sub a) (MeasurableSet.iUnion fun _ => measurableSet_toMeasurable _ _)
    filter_upwards [v,w] with x u t hx
    exact ⟨u hx,mem_iUnion.mp (t hx)⟩
  have zero : S [] = range f := by simp [S,branch]
  rw [← zero]
  have e : H [] =ᵐ[μ] S [] := by
    filter_upwards [g] with x u
    apply propext
    refine ⟨fun h => ?_,fun q => subset_toMeasurable μ (S []) q⟩
    obtain ⟨w,v⟩ := all_prefix (P:=fun a => x ∈ H a) h (fun a z => (u a z).2)
    rw [zero]
    exact ⟨w,long_prefix hf fun n => (u _ (v n)).1⟩
  exact (measurableSet_toMeasurable μ (S [])).nullMeasurableSet.congr e

theorem analytic_measurable {s : Set α} (h : AnalyticSet s) : NullMeasurableSet s μ := by
  rw [AnalyticSet] at h
  rcases h with rfl|⟨f,c,rfl⟩
  · exact MeasurableSet.empty.nullMeasurableSet
  exact range_null_measurable c

end
end Channel.Hull

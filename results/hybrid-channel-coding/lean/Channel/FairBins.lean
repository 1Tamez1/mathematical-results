import Channel.SeedPartition

/-! Recoding any sufficiently spread standard Borel law into a prescribed
finite alphabet, with simultaneous upper bounds on all events. -/
namespace Channel.Seed
open MeasureTheory Finset
open scoped Classical
noncomputable section

variable {Y : Type} [MeasurableSpace Y] {ρ : Measure Y} [IsProbabilityMeasure ρ]
    {P Q : ℕ} {a : ℝ}

lemma partition_sum (ρ : Measure Y) [IsProbabilityMeasure ρ] {g : Y → Fin P}
    (m : Measurable g) (s : Set (Fin P)) :
    ρ.real (g ⁻¹' s) = ∑ i ∈ univ.filter (fun i => i ∈ s), ρ.real (g ⁻¹' {i}) := by
  let T := univ.filter (fun i => i ∈ s)
  have e : g ⁻¹' s = ⋃ i ∈ T, g ⁻¹' {i} := by
    ext x
    simp [T]
  rw [e,measureReal_biUnion_finset (fun _ _ _ _ t =>
    Disjoint.preimage g (Set.disjoint_singleton.mpr t)) (fun _ _ => m (measurableSet_singleton _))]

lemma light_bin (ρ : Measure Y) [IsProbabilityMeasure ρ] (v : 0 < P) {g : Y → Fin P}
    (m : Measurable g) : ∃ i, ρ.real (g ⁻¹' {i}) ≤ 1/(P:ℝ) := by
  have t := partition_sum ρ m Set.univ
  simp only [Set.mem_univ,filter_true,Set.preimage_univ,measureReal_univ_eq_one] at t
  by_contra! h
  have q := Finset.sum_lt_sum_of_nonempty
    (show (univ : Finset (Fin P)).Nonempty from ⟨⟨0,v⟩,mem_univ _⟩)
    (fun i _ => h i)
  rw [← t,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one_div,div_self (by positivity)] at q
  exact lt_irrefl _ q

lemma top_up (v : 0 < P) (u : 1/(P:ℝ) ≤ a/2) {f : Y → Fin Q} (m : Measurable f)
    (T : Finset (Fin Q)) (init : ∃ g : Y → Fin P, Measurable g ∧
      ∀ j, ρ.real {x | f x ∈ T ∧ g x = j} ≤ a)
    (S : Finset (Fin Q)) (b : ∀ i ∈ S, ρ.real (f ⁻¹' {i}) ≤ a/2) :
    ∃ g : Y → Fin P, Measurable g ∧
      ∀ j, ρ.real {x | f x ∈ S ∪ T ∧ g x = j} ≤ a := by
  induction S using Finset.induction_on with
  | empty => simpa only [empty_union] using init
  | @insert i S _ ih =>
    obtain ⟨g,t,w⟩ := ih (fun l y => b l (mem_insert_of_mem y))
    obtain ⟨j,h⟩ := light_bin ρ v t
    let A := f ⁻¹' ({i} : Set (Fin Q))
    rw [insert_union]
    refine ⟨A.piecewise (fun _ => j) g,
      Measurable.piecewise (m (measurableSet_singleton i)) measurable_const t,fun l => ?_⟩
    by_cases e : j = l
    · subst l
      refine (measureReal_mono ?_).trans
        ((measureReal_union_le (g ⁻¹' {j}) A).trans
          ((add_le_add (h.trans u) (b i (mem_insert_self _ _))).trans_eq (add_halves a)))
      rintro x ⟨_,q⟩
      by_cases d : x ∈ A
      · exact Or.inr d
      rw [Set.piecewise_eq_of_notMem _ _ _ d] at q
      exact Or.inl q
    refine (measureReal_mono ?_).trans (w l)
    rintro x ⟨c,q⟩
    by_cases d : x ∈ A
    · rw [Set.piecewise_eq_of_mem _ _ _ d] at q
      exact (e q).elim
    rw [Set.piecewise_eq_of_notMem _ _ _ d] at q
    exact ⟨(mem_insert.mp c).resolve_left d,q⟩

lemma start_bins (v : 0 < P) (t : 0 < a) (u : 1/(P:ℝ) ≤ a/2)
    {f : Y → Fin Q} (m : Measurable f) (b : ∀ i, ρ.real (f ⁻¹' {i}) ≤ a)
    (T : Finset (Fin Q)) (y : ∀ i ∈ T, a/2 ≤ ρ.real (f ⁻¹' {i})) :
    ∃ g : Y → Fin P, Measurable g ∧
      ∀ j, ρ.real {x | f x ∈ T ∧ g x = j} ≤ a := by
  have z : T.card ≤ P := by
    have d := partition_sum ρ m (T : Set (Fin Q))
    simp only [mem_coe,filter_mem_eq_inter,univ_inter] at d
    have e := (sum_le_sum y).trans (d.ge.trans measureReal_le_one)
    rw [sum_const,nsmul_eq_mul] at e
    have w := (div_le_iff₀' (by positivity : (0:ℝ) < P)).mp u
    exact_mod_cast (le_of_mul_le_mul_right (e.trans w) (by positivity : 0 < a/2))
  let C : T → Fin P := Fin.castLE (by simpa only [Fintype.card_coe] using z) ∘ Fintype.equivFin _
  have j : Function.Injective C := (Fin.castLE_injective _).comp (Fintype.equivFin _).injective
  let G (i : Fin Q) := if x : i ∈ T then C ⟨i,x⟩ else ⟨0,v⟩
  have h : Measurable G := Measurable.of_discrete
  refine ⟨G ∘ f,h.comp m,fun l => ?_⟩
  by_cases e : ∃ i : T, C i = l
  · obtain ⟨i,rfl⟩ := e
    refine (measureReal_mono ?_).trans (b i)
    rintro x ⟨q,w⟩
    simp only [Function.comp_apply,G,dif_pos q] at w
    exact congrArg Subtype.val (j w)
  have w : {x | f x ∈ T ∧ (G ∘ f) x = l} = ∅ := by
    refine Set.eq_empty_of_forall_notMem (fun x z => e ⟨⟨f x,z.1⟩,?_⟩)
    simpa only [Function.comp_apply,G,dif_pos z.1] using z.2
  rw [w,measureReal_empty]
  exact t.le

theorem balance [StandardBorelSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (v : 0 < P) (u : 1/(P:ℝ) ≤ a/2) (h : ∀ x, ρ.real {x} ≤ a) :
    ∃ g : Y → Fin P, Measurable g ∧
      ∀ s : Set (Fin P), ρ.real (g ⁻¹' s) ≤ (univ.filter (fun i => i ∈ s)).card * a := by
  have t : 0 < a := by
    have : 0 < 1 / (P:ℝ) := by positivity
    linarith
  obtain ⟨Q,_,f,m,y⟩ := finite_partition ρ t
  have e (i) : ρ.real (f ⁻¹' {i}) ≤ a := by
    rcases y i with d|⟨x,l⟩
    · exact d
    exact (measureReal_mono l).trans (h x)
  let T := univ.filter (fun i => a/2 < ρ.real (f ⁻¹' {i}))
  have init := start_bins v t u m e T (fun i b => (inFilter b).le)
  obtain ⟨g,b,c⟩ := top_up v u m T init (univ \ T) (fun i z =>
    le_of_not_gt fun q => (mem_sdiff.mp z).2 (mem_filter.mpr ⟨mem_univ _,q⟩))
  have w : univ \ T ∪ T = univ := sdiff_union_of_subset (subset_univ T)
  rw [w] at c
  refine ⟨g,b,fun s => ?_⟩
  rw [partition_sum ρ b]
  refine (sum_le_sum (fun i _ =>
    (show ρ.real (g ⁻¹' {i}) ≤ a by simpa only [mem_univ,true_and] using c i))).trans ?_
  rw [sum_const,nsmul_eq_mul]

end
end Channel.Seed

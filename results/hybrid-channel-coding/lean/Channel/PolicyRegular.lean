import Channel.PolicyPanels

/-! Regularity with a measurable parameter. The approximation
has one residual measure bound for all vertical sections. -/
namespace Channel.Selection
open MeasureTheory MeasurableSpace Set Filter Topology Hull
open scoped ENNReal Classical
noncomputable section

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MetricSpace Y] [BorelSpace Y] {ρ : Measure Y} [IsFiniteMeasure ρ]
    {S T : Set (X × Y)}

omit [BorelSpace Y] [IsFiniteMeasure ρ] in
lemma Inner.choose_all {S : ℕ → Set (X × Y)} (h : ∀ i, Inner ρ (S i))
    {ε : ℝ≥0∞} (e : 0 < ε) :
    ∃ F : ℕ → Set (X × Y), (∀ i, F i ⊆ S i) ∧ (∀ i, Panel (F i)) ∧
      ∀ x, ρ (⋃ i, fiber (S i \ F i) x) ≤ ε := by
  obtain ⟨δ,d,b⟩ := ENNReal.exists_pos_sum_of_countable' e.ne' ℕ
  choose F c a u using fun i => h i _ (d i)
  exact ⟨F,c,a,fun x => (measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum (fun i => u i x)).trans b.le)⟩

omit [BorelSpace Y] [IsFiniteMeasure ρ] in
lemma Inner.inter {S : ℕ → Set (X × Y)} (h : ∀ i, Inner ρ (S i)) :
    Inner ρ (⋂ i,S i) := by
  intro ε e
  obtain ⟨F,c,a,t⟩ := Inner.choose_all h e
  refine ⟨_,iInter_mono c,Panel.iInter a,fun x => le_trans (measure_mono ?_) (t x)⟩
  intro y u
  by_contra v
  apply u.2
  exact mem_iInter.mpr fun i => by_contra fun w =>
    v (mem_iUnion.mpr ⟨i,mem_iInter.mp u.1 i,w⟩)

omit [BorelSpace Y] in
lemma Inner.union {S : ℕ → Set (X × Y)} (h : ∀ i, Inner ρ (S i)) :
    Inner ρ (⋃ i,S i) := by
  intro ε e
  have b := ENNReal.half_pos e.ne'
  obtain ⟨F,c,a,t⟩ := Inner.choose_all h b
  obtain ⟨K,u,v,w⟩ := Panel.union (ρ:=ρ) a _ b
  refine ⟨K,u.trans (iUnion_mono c),v,fun x => ?_⟩
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add (t x) (w x)).trans_eq (ENNReal.add_halves ε)))
  intro y hy
  obtain ⟨i,r⟩ := mem_iUnion.mp hy.1
  by_cases z : (x,y) ∈ F i
  · exact Or.inr ⟨mem_iUnion.mpr ⟨i,z⟩,hy.2⟩
  exact Or.inl (mem_iUnion.mpr ⟨i,r,z⟩)

lemma Inner.rectangle {A : Set X} {B : Set Y} (h : MeasurableSet A) (b : MeasurableSet B) :
    Inner ρ (A ×ˢ B) := by
  intro ε e
  obtain ⟨K,c,t,s⟩ := b.exists_isClosed_diff_lt (measure_ne_top ρ _) e.ne'
  refine ⟨A ×ˢ K,fun z p => ⟨p.1,c p.2⟩,⟨h.prod t.measurableSet,fun x => ?_⟩,fun x => ?_⟩
  · by_cases g : x ∈ A
    · simpa [fiber,g] using t
    simp [fiber,g]
  apply le_trans (measure_mono ?_) s.le
  exact fun _ u => ⟨u.1.2,fun w => u.2 ⟨u.1.1,w⟩⟩

theorem inner (ρ : Measure Y) [IsFiniteMeasure ρ] (h : MeasurableSet S) : Inner ρ S := by
  suffices Inner ρ S ∧ Inner ρ Sᶜ from this.1
  induction S,h using induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty =>
    exact ⟨Panel.inner ⟨MeasurableSet.empty,by simp [fiber]⟩,
      Panel.inner ⟨MeasurableSet.empty.compl,by simp [fiber]⟩⟩
  | basic R v =>
    obtain ⟨A,a,B,b,rfl⟩ := v
    refine ⟨Inner.rectangle a b,?_⟩
    let T (i : ℕ) := if i=0 then (Aᶜ ×ˢ (univ : Set Y)) else ((univ : Set X) ×ˢ Bᶜ)
    have t : ∀ i, Inner ρ (T i) := by
      intro i
      unfold T
      split
      · exact Inner.rectangle a.compl MeasurableSet.univ
      exact Inner.rectangle MeasurableSet.univ b.compl
    have r : (A ×ˢ B)ᶜ = ⋃ i, T i := by
      ext z
      constructor
      · intro w
        by_cases f : z.1 ∈ A
        · exact mem_iUnion.mpr ⟨1,by simpa [T] using show z.2 ∉ B from fun g => w ⟨f,g⟩⟩
        exact mem_iUnion.mpr ⟨0,by simp [T,f]⟩
      intro w q
      obtain ⟨i,b⟩ := mem_iUnion.mp w
      unfold T at b
      split at b
      · exact b.1 q.1
      exact b.2 q.2
    exact r.symm ▸ Inner.union t
  | compl R _ ih => exact ⟨ih.2,by simpa using ih.1⟩
  | iUnion f _ _ ih =>
    rw [compl_iUnion]
    exact ⟨Inner.union (fun i => (ih i).1),Inner.inter (fun i => (ih i).2)⟩

end
end Channel.Selection

import Channel.CloseChoice

/-! For each possible reading, consider simultaneous centers of all
inputs consistent with it. Testing for centers within a closed ball of
tables is a countable intersection of open tests. -/
namespace Channel.Fixed
open MeasureTheory Presentation.Mesh Domain Topology Filter TopologicalSpace
open scoped Classical
noncomputable section

variable {r k M N J : ℕ} {L ε δ p : ℝ} {f : X r → X k} {y : Vec k}

open Set

abbrev Table (r M : ℕ) := Fin M → X r

def room (f : X r → X k) (δ : ℝ) (y : Vec k) :=
  {x | dist (f x).val y ≤ δ}

def tables (M : ℕ) (S : Set (X r)) (ε : ℝ) :=
  {g : Table r M | ∀ x ∈ S, ∃ i, dist x (g i) ≤ ε}

def soft (f : X r → X k) (δ ε : ℝ) (g : Table r M) :=
  {y | ∀ x ∈ room f δ y, ∃ i, dist x (g i) < ε}

lemma covers_closed (x : X r) (M : ℕ) :
    IsClosed {q : Table r M × ℝ | ∃ i, dist x (q.1 i) ≤ q.2} := by
  rw [Set.setOf_exists]
  exact isClosed_iUnion_of_finite fun i => isClosed_le
    (continuous_const.dist ((continuous_apply i).comp continuous_fst)) continuous_snd

lemma tables_closed (M : ℕ) (S : Set (X r)) (ε : ℝ) : IsClosed (tables M S ε) := by
  have t : tables M S ε = ⋂ x ∈ S, {g : Table r M | ∃ i, dist x (g i) ≤ ε} := by
    ext g
    simp [tables]
  rw [t]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    (covers_closed x M).preimage (continuous_id.prodMk continuous_const)

lemma soft_open (h : Continuous f) (δ ε : ℝ) (g : Table r M) :
    IsOpen (soft f δ ε g) := by
  haveI : CompactSpace (X r) := isCompact_iff_compactSpace.mp (box_compact r)
  let W := {z : Vec k × X r | dist (f z.2).val z.1 ≤ δ ∧ ∀ i, ε ≤ dist z.2 (g i)}
  have w : IsClosed W := by
    have q : IsClosed {z : Vec k × X r | ∀ i, ε ≤ dist z.2 (g i)} := by
      rw [Set.setOf_forall]
      exact isClosed_iInter fun _ => isClosed_le continuous_const
        (continuous_snd.dist continuous_const)
    exact (isClosed_le ((continuous_subtype_val.comp (h.comp continuous_snd)).dist
      continuous_fst) continuous_const).inter q
  have e : (soft f δ ε g)ᶜ = Prod.fst '' W := by
    ext y
    simp only [soft,mem_compl_iff,mem_setOf_eq,mem_image,Prod.exists,W]
    simp [room]
  rw [← isClosed_compl_iff,e]
  exact isClosedMap_fst_of_compactSpace _ w

lemma meets_iff (c : Table r M) (t : ℝ) :
    y ∈ Meets (fun y => tables M (room f δ y) ε) c t ↔
      ∀ n, ∃ g : Table r M, dist c g ≤ t ∧ y ∈ soft f δ (ε+scale n) g := by
  constructor
  · rintro ⟨g,b,z⟩ n
    refine ⟨g,z,fun x hx => ?_⟩
    obtain ⟨i,u⟩ := b x hx
    exact ⟨i,u.trans_lt (lt_add_of_pos_right _ (scale_pos _))⟩
  intro b
  choose g e w using b
  haveI : CompactSpace (X r) := isCompact_iff_compactSpace.mp (box_compact r)
  obtain ⟨v,φ,m,h⟩ := CompactSpace.tendsto_subseq g
  refine ⟨v,fun x hx => ?_,le_of_tendsto (tendsto_const_nhds.dist h)
    (Eventually.of_forall fun i => e (φ i))⟩
  have p : Tendsto (fun n => ε+scale (φ n)) atTop (𝓝 ε) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=ε)).add (scale_limit.comp m.tendsto_atTop)
  refine (covers_closed x M).mem_of_tendsto (h.prodMk_nhds p) (Eventually.of_forall ?_)
  intro n
  obtain ⟨i,u⟩ := w (φ n) x hx
  exact ⟨i,u.le⟩

theorem tables_borel (h : Continuous f) (δ ε : ℝ) (c : Table r M) (t : ℝ) :
    MeasurableSet (Meets (fun y => tables M (room f δ y) ε) c t) := by
  have w : Meets (fun y => tables M (room f δ y) ε) c t =
      ⋂ n, ⋃ g : Table r M, ⋃ (_ : dist c g ≤ t), soft f δ (ε+scale n) g := by
    ext y
    simp only [meets_iff,mem_iInter,mem_iUnion,exists_prop]
  rw [w]
  exact MeasurableSet.iInter fun _ =>
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => soft_open h _ _ _).measurableSet

theorem choose_table (h : Continuous f)
    (u : ∀ y, (tables M (room f δ y) ε).Nonempty) :
    ∃ G : Vec k → Table r M, Measurable G ∧ ∀ y, G y ∈ tables M (room f δ y) ε := by
  haveI : CompactSpace (X r) := isCompact_iff_compactSpace.mp (box_compact r)
  haveI : Nonempty (Table r M) := ⟨fun _ => project 0⟩
  exact closed_choice (fun _ => tables_closed _ _ _) (tables_borel h δ ε) u

end
end Channel.Fixed

import Channel.Positive

/-! Compactness recovers the zero-noise all-points obstruction from
the finite positive-noise converse. A label may be completely discontinuous.
We thicken the cover of each whole fibre, never an individual tag preimage. -/
namespace Channel
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {r k m M : ℕ} {L ε δ : ℝ}

lemma box_compact (r : ℕ) : IsCompact (unitBox r) := by
  have e : unitBox r = Set.Icc (0 : Vec r) 1 := by
    ext x
    exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,
      fun h i => ⟨h.1 i,h.2 i⟩⟩
  rw [e]
  exact isCompact_Icc

def uncovered (C : RealCode r k M L) (ε : ℝ) (z : Vec k) : Set (Vec r) :=
  unitBox r ∩ ⋂ i : Fin M, {x | 2*ε ≤ dist x (C.decode i z)}

lemma uncovered_compact (C : RealCode r k M L) (ε : ℝ) (z : Vec k) :
    IsCompact (uncovered C ε z) :=
  (box_compact r).inter_right (isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_id.dist continuous_const))

theorem thick_fibers (C : RealCode r k M L) (v : Entire C ε 0) (e : 0 < ε)
    (l : 0 ≤ L) :
    ∃ η > 0, ∃ A : Vec k → Fin M → Vec r, ∀ z, Cube z → ∀ x, Cube x →
      dist (C.analog x) z < η → ∃ i, Within (2*ε) x (A z i) := by
  let U (y : Vec k) := (C.analog '' uncovered C ε y)ᶜ
  have op (y : Vec k) : IsOpen (U y) := by
    have hc := (analog_lipschitz C l).continuousOn.mono
      (show uncovered C ε y ⊆ unitBox r from Set.inter_subset_left)
    exact ((uncovered_compact C ε y).image_of_continuousOn hc).isClosed.isOpen_compl
  have cov : unitBox k ⊆ ⋃ y, U y := by
    intro y _
    apply Set.mem_iUnion.mpr
    refine ⟨y,?_⟩
    rintro ⟨x,⟨hx,h⟩,rfl⟩
    have a := (within_dist e.le).mp (v x hx _ (Within.self _ le_rfl))
    have b : 2*ε ≤ dist x (C.decode (C.digital x) (C.analog x)) :=
      Set.mem_iInter.mp h (C.digital x)
    linarith
  obtain ⟨η,d,t⟩ := lebesgue_number_lemma_of_metric (box_compact k) op cov
  have allz : ∀ z : Vec k, ∃ y, Cube z → Metric.ball z η ⊆ U y := by
    intro z
    by_cases h : Cube z
    · obtain ⟨y,a⟩ := t z h
      exact ⟨y,fun _ => a⟩
    exact ⟨0,fun c => (h c).elim⟩
  let y (z) := Classical.choose (allz z)
  refine ⟨η,d,fun z i => C.decode i (y z),fun z hz x hx f => ?_⟩
  have a : C.analog x ∈ U (y z) :=
    Classical.choose_spec (allz z) hz (Metric.mem_ball.mpr f)
  by_contra! h
  apply a
  refine ⟨x,⟨hx,Set.mem_iInter.mpr fun i => ?_⟩,rfl⟩
  exact le_of_not_ge (fun w => h i ((within_dist (by positivity : 0 ≤ 2*ε)).mpr w))

def node (δ : ℝ) (q : Fin k → ℤ) : Vec k := fun i => (q i:ℝ)*δ

lemma node_spec (h : 0 < δ) {z : Vec k} (v : Cube z) :
    Cube (node δ (reading δ z)) ∧ dist z (node δ (reading δ z)) ≤ δ := by
  constructor
  · intro i
    have a : 0 ≤ reading δ z i := Int.floor_nonneg.mpr (div_nonneg (v i).1 h.le)
    exact ⟨mul_nonneg (Int.cast_nonneg.mpr a) h.le, (reading_range h z i).1.trans (v i).2⟩
  apply (within_dist h.le).mp
  intro i
  have t := reading_range h z i
  exact ⟨t.2.le,t.1.trans (le_add_of_nonneg_right h.le)⟩

def shade (q : Fin k → ℤ) : Fin k → Fin 3 :=
  fun i => ⟨(q i % 3).toNat,by omega⟩

def nearby (q q' : Fin k → ℤ) := ∀ i, q i ≤ q' i + 1 ∧ q' i ≤ q i + 1

lemma reading_near (h : 0 < δ) {y z : Vec k} (d : Within δ y z) :
    nearby (reading δ y) (reading δ z) := by
  intro i
  have t := reading_range h y i
  have w := reading_range h z i
  have e := d i
  constructor
  · suffices reading δ y i < reading δ z i + 2 by omega
    apply (Int.cast_lt (R:=ℝ)).mp
    push_cast
    apply lt_of_mul_lt_mul_right _ h.le
    linarith
  suffices reading δ z i < reading δ y i + 2 by omega
  apply (Int.cast_lt (R:=ℝ)).mp
  push_cast
  apply lt_of_mul_lt_mul_right _ h.le
  linarith

def restore (a : Fin k → Fin 3) (s : Fin k → ℤ) : Fin k → ℤ :=
  if t : ∃ q, shade q = a ∧ nearby q s then Classical.choose t else 0

lemma restore_correct {q s : Fin k → ℤ} (h : nearby q s) : restore (shade q) s = q := by
  have t : ∃ z, shade z = shade q ∧ nearby z s := ⟨q,rfl,h⟩
  rw [restore,dif_pos t]
  obtain ⟨e,b⟩ := Classical.choose_spec t
  funext i
  have a := congrArg (fun c => (c i).val) e
  change (Classical.choose t i % 3).toNat = (q i % 3).toNat at a
  have u := h i
  have w := b i
  omega

end
end Channel

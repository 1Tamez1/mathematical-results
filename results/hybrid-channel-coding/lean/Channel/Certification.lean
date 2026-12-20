import Channel.ActiveRank

/-! Conservative threshold decisions and the bill of the cheapest
certified action. One vector estimate works at all requested thresholds. -/
namespace Channel.Query
open Presentation.Mesh MeasureTheory Set
open scoped Classical
noncomputable section

variable {d s m k M : ℕ} {a t c ε δ L : ℝ} {x : Vec d} {y : Vec m}

def allowed (c t ε : ℝ) (y : Vec m) :=
  Finset.univ.filter (fun i => t-c+ε ≤ y i)

def cheapest (b : Fin m → ℝ) (S : Finset (Fin m)) : Option (Fin m) :=
  if h : S.Nonempty then some (S.exists_min_image b h).choose else none

lemma cheapest_spec (b : Fin m → ℝ) {S : Finset (Fin m)} (h : S.Nonempty) :
    ∃ i, cheapest b S = some i ∧ i ∈ S ∧ ∀ j ∈ S, b i ≤ b j :=
  ⟨_,by rw [cheapest,dif_pos h],(S.exists_min_image b h).choose_spec⟩

lemma allowed_cell (c t ε : ℝ) (S : Finset (Fin m)) :
    MeasurableSet {y : Vec m | allowed c t ε y = S} := by
  have e : {y : Vec m | allowed c t ε y = S} =
      ⋂ i, {y : Vec m | t-c+ε ≤ y i ↔ i ∈ S} := by
    ext y
    simp [Finset.ext_iff,allowed]
  rw [e]
  apply MeasurableSet.iInter
  intro i
  have g : MeasurableSet {y : Vec m | t-c+ε ≤ y i} :=
    measurableSet_le measurable_const (measurable_pi_apply i)
  by_cases u : i ∈ S
  · simpa only [u,iff_true] using g
  simp only [u,iff_false]
  exact g.compl

lemma decision_borel (b : Fin m → ℝ) (c t ε : ℝ) (U : Set (Option (Fin m))) :
    MeasurableSet {y : Vec m | cheapest b (allowed c t ε y) ∈ U} := by
  let V := {S : Finset (Fin m) // cheapest b S ∈ U}
  have e : {y : Vec m | cheapest b (allowed c t ε y) ∈ U} =
      ⋃ i : V, {y : Vec m | allowed c t ε y = i.val} := by
    ext y
    constructor
    · exact fun h => mem_iUnion.mpr ⟨⟨_,h⟩,rfl⟩
    intro g
    obtain ⟨i,h⟩ := mem_iUnion.mp g
    rw [mem_setOf_eq,show allowed c t ε y = i.val from h]
    exact i.property
  rw [e]
  exact MeasurableSet.iUnion fun _ => allowed_cell _ _ _ _

lemma certify {q : ℝ} (u : c < t) (h : |a - max 0 (q-c)| ≤ ε) :
    (t-c+ε ≤ a → t ≤ q) ∧ (t+2*ε ≤ q → t-c+ε ≤ a) := by
  constructor
  · intro r
    have z := (abs_le.mp h).2
    rcases le_total 0 (q-c) with w|w
    · rw [max_eq_right w] at z
      linarith
    rw [max_eq_left w] at z
    linarith
  intro g
  linarith [(abs_le.mp h).1,le_max_right 0 (q-c)]

variable (T : Table d s m)

lemma Table.certified (v : dist (T.task.value x) y ≤ ε) (u : T.floor < t) (i : Fin m) :
    (i ∈ allowed T.floor t ε y → t ≤ T.prob x i) ∧
    (t+2*ε ≤ T.prob x i → i ∈ allowed T.floor t ε y) := by
  have h := (dist_le_pi_dist y (T.task.value x) i).trans ((dist_comm _ _).trans_le v)
  rw [Real.dist_eq] at h
  simp only [allowed,Finset.mem_filter,Finset.mem_univ,true_and]
  exact certify u h

theorem Table.cheapest_bound (b : Fin m → ℝ) (v : dist (T.task.value x) y ≤ ε)
    (u : T.floor < t) (w : ∃ i, t+2*ε ≤ T.prob x i) :
    ∃ i, cheapest b (allowed T.floor t ε y) = some i ∧ t ≤ T.prob x i ∧
      ∀ j, t+2*ε ≤ T.prob x j → b i ≤ b j := by
  obtain ⟨j,h⟩ := w
  obtain ⟨i,e,p,a⟩ := cheapest_spec b ⟨j,(T.certified v u j).2 h⟩
  exact ⟨i,e,(T.certified v u i).1 p,fun k q => a k ((T.certified v u k).2 q)⟩

theorem Table.all_readings {F : Code T.task k M L} (v : F.Good ε δ x)
    (b : Fin m → ℝ) (z : Vec k) (w : Within δ (F.analog x) z)
    (u : T.floor < t) (g : ∃ i, t+2*ε ≤ T.prob x i) :
    ∃ i, cheapest b (allowed T.floor t ε (F.decode (F.digital x) (T.side x) z)) = some i ∧
      t ≤ T.prob x i ∧ ∀ j, t+2*ε ≤ T.prob x j → b i ≤ b j :=
  T.cheapest_bound b (v z w) u g

/-- An estimate at the threshold is compatible with truths on both sides. -/
theorem ambiguity (h : 0 < ε) (a : 0 ≤ c) (u : c < t) (v : t ≤ 1) :
    ∃ q ∈ Icc (0:ℝ) 1, q < t ∧ |(t-c) - max 0 (q-c)| ≤ ε ∧
      |(t-c) - max 0 (t-c)| ≤ ε := by
  let q := max c (t-ε)
  have w : q < t := max_lt u (by linarith)
  have g : c ≤ q := le_max_left _ _
  refine ⟨q,⟨a.trans g,w.le.trans v⟩,w,?_,?_⟩
  · rw [max_eq_right (sub_nonneg.mpr g),abs_le]
    constructor <;> linarith [show t-ε ≤ q from le_max_right _ _]
  rw [max_eq_right (sub_nonneg.mpr u.le),sub_self,abs_zero]
  exact h.le

end
end Channel.Query

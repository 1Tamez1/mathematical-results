import Channel.Spacings

/-! The canonical uniform law on r+1 probabilities is r! times volume
in the last r coordinates. It is the pushforward of cube volume by
sorting and taking all spacings. -/
namespace Channel.Simplex
open Presentation.Mesh MeasureTheory Query Finset
open scoped Classical ENNReal
noncomputable section

variable {r : ℕ}

def base (r : ℕ) : Set (Vec r) := {z | Cube z ∧ total z ≤ 1}

def law (r : ℕ) : Measure (Vec (r+1)) :=
  ((r.factorial : ℝ≥0∞) • volume.restrict (base r)).map complete

lemma last_sum (z : Vec (r+1)) : running z (Fin.last r) = total z := by
  have e : Iic (Fin.last r) = univ := by ext; simp [Fin.le_last]
  rw [run_sum,e,total]

lemma gaps_in {x : Vec r} (u : x ∈ chamber r) : gaps x ∈ base r := by
  constructor
  · intro j
    rw [gaps,before]
    split
    · simpa using u.1 j
    next h =>
      have g : (⟨j.val-1,by omega⟩ : Fin r) ≤ j := Nat.sub_le _ _
      exact ⟨sub_nonneg.mpr (u.2 g),sub_le_self _ (u.1 _).1 |>.trans (u.1 _).2⟩
  cases r with
  | zero => simp [total]
  | succ r =>
    rw [← last_sum,run_gaps]
    exact (u.1 _).2

lemma run_preimage (r : ℕ) : running ⁻¹' (chamber r) = base r := by
  ext x
  constructor
  · intro h
    simpa only [gaps_run] using (gaps_in (x:=running x) h)
  rintro ⟨v,q⟩
  constructor
  · intro j
    rw [run_sum]
    exact ⟨sum_nonneg fun i _ => (v i).1,
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (v i).1).trans q⟩
  intro i j e
  rw [run_sum,run_sum]
  exact sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.mpr e) fun a _ _ => (v a).1

lemma gaps_map (r : ℕ) :
    (volume.restrict (chamber r)).map gaps = volume.restrict (base r) := by
  have v := run_preserves r
  have e : volume.restrict (chamber r) = (volume.restrict (base r)).map running := by
    conv_lhs => lhs; rw [← v.map_eq]
    rw [Measure.restrict_map v.measurable (chamber_meas _),run_preimage]
  rw [e,Measure.map_map (gaps_cont _).measurable v.measurable,
    show gaps ∘ running (r:=r) = id from funext gaps_run,Measure.map_id]

def spacings (x : Vec r) := complete (gaps (ord x))

lemma spacings_cont (r : ℕ) : Continuous (spacings (r:=r)) :=
  (complete_cont _).comp ((gaps_cont _).comp (ord_cont _))

lemma spacings_in {x : Vec r} (v : Cube x) : spacings x ∈ probabilities r :=
  let g := gaps_in (x:=ord x) ⟨ord_in v,ord_mono _⟩
  complete_in g.1 g.2

lemma spacings_dist (x y : Vec r) :
    dist (spacings x) (spacings y) ≤ (r+1:ℝ) * (2 * dist x y) :=
  (complete_le _ _).trans (mul_le_mul_of_nonneg_left
    ((gaps_dist _ _).trans (mul_le_mul_of_nonneg_left (ord_dist x y) (by norm_num)))
      (by positivity))

theorem spacings_law (r : ℕ) : (uniform r).map spacings = law r := by
  change (uniform r).map (complete ∘ gaps ∘ ord) = _
  rw [← Measure.map_map (complete_cont _).measurable
      ((gaps_cont _).comp (ord_cont _)).measurable,
    ← Measure.map_map (gaps_cont _).measurable (ord_cont _).measurable,ord_law,
    Measure.map_smul,gaps_map]
  rfl

theorem law_prior (r : ℕ) : Query.Prior (task r) (law r) := by
  rw [← spacings_law]
  refine ⟨prob_map (uniform_prior r).1 (spacings_cont r).measurable,?_⟩
  rw [ae_iff]
  change (uniform r).map spacings (probabilities r)ᶜ = 0
  rw [Measure.map_apply (spacings_cont r).measurable
    (probabilities_compact r).isClosed.measurableSet.compl]
  exact ae_iff.mp ((uniform_prior r).2.mono fun _ hx => spacings_in hx)

end
end Channel.Simplex

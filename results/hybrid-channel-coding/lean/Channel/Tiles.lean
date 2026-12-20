import Channel.Grid
import Channel.Average

/-! Half-open translates of the test grid fundamental box. The law below
is ordinary Lebesgue measure on the unit cube in every dimension, including
the empty product. Grid boundaries cost nothing in the averaging identity. -/
namespace Channel
open MeasureTheory Presentation.Mesh Finset
open scoped Classical ENNReal
noncomputable section

variable {n r : ℕ}

def little (n r : ℕ) : Set (Vec r) :=
  Set.univ.pi (fun _ => Set.Ico (0:ℝ) (1/(n+1:ℕ)))

lemma little_mem {x : Vec r} :
    x ∈ little n r ↔ ∀ i, 0 ≤ x i ∧ x i < 1 / (n+1:ℕ) := by
  simp [little,Set.mem_pi]

lemma little_borel (n r : ℕ) : MeasurableSet (little n r) :=
  (measurableSet_pi (Set.countable_univ (α:=Fin r))).mpr
    (Or.inl (fun _ _ => measurableSet_Ico))

lemma little_volume (n r : ℕ) :
    volume (little n r) = ENNReal.ofReal ((1 / (n+1:ℕ) : ℝ)^r) := by
  unfold little
  rw [Real.volume_pi_Ico (a:=fun _ => 0) (b:=fun _ => 1 / (n+1:ℕ))]
  rw [ENNReal.ofReal_pow (by positivity : 0 ≤ (1 / (n+1:ℕ) : ℝ))]
  simp

def uniform (r : ℕ) : Measure (Vec r) := volume.restrict (little 0 r)

lemma uniform_prior (r : ℕ) : Prior (uniform r) := by
  constructor
  · constructor
    simp [uniform,little_volume]
  exact (ae_restrict_mem (little_borel 0 r)).mono fun x hx i =>
    ⟨(little_mem.mp hx i).1,by simpa using (little_mem.mp hx i).2.le⟩

lemma coord_inj : Function.Injective (coord (n:=n) (r:=r)) := by
  apply ((Fintype.bijective_iff_surjective_and_card _).mpr ?_).1
  exact ⟨fun y => ⟨pack y,funext (coord_pack y)⟩,by simp [point_count]⟩

lemma sample_inj : Function.Injective (sample (n:=n) (r:=r)) := by
  intro x y he
  apply coord_inj
  funext i
  apply Fin.ext
  exact_mod_cast (div_left_inj' (by positivity : ((n+1:ℕ):ℝ) ≠ 0)).mp (congrFun he i)

lemma little_plus {u : Vec r} (hu : u ∈ little n r) (x : Point n r) :
    u + sample x ∈ little 0 r := by
  apply little_mem.mpr
  intro i
  obtain ⟨v,w⟩ := little_mem.mp hu i
  have a : ((coord x i).val:ℝ) + 1 ≤ (n+1:ℕ) := by exact_mod_cast (coord x i).isLt
  have b : 1/(n+1:ℕ) + sample x i ≤ 1 := by
    rw [sample,← add_div,div_le_iff₀ (by positivity)]
    linarith
  simp only [Pi.add_apply, zero_add, Nat.cast_one, div_one]
  exact ⟨add_nonneg v (sample_cube x i).1,by linarith⟩

def tile (x : Point n r) : Set (Vec r) := (fun z => z - sample x) ⁻¹' little n r

lemma tile_borel (x : Point n r) : MeasurableSet (tile x) :=
  (measurable_id.sub_const _) (little_borel _ _)

lemma tile_inside (x : Point n r) : tile x ⊆ little 0 r := by
  intro z hz
  simpa using little_plus (show z - sample x ∈ little n r from hz) x

lemma tile_unique {x y : Point n r} {z : Vec r} (hx : z ∈ tile x) (hy : z ∈ tile y) :
    x = y := by
  have aux {a b : Point n r} (ha : z ∈ tile a) (hb : z ∈ tile b) (i : Fin r) :
      (coord a i).val ≤ (coord b i).val := by
    have u := (little_mem.mp (show z - sample a ∈ little n r from ha) i).1
    have v := (little_mem.mp (show z - sample b ∈ little n r from hb) i).2
    have t : sample a i < sample b i + 1 / (n+1:ℕ) := by
      simp only [Pi.sub_apply] at u v
      linarith
    simp only [sample,← add_div,div_lt_div_iff_of_pos_right (by positivity :
      (0:ℝ) < (n+1:ℕ))] at t
    exact Nat.le_of_lt_succ (by exact_mod_cast t)
  exact coord_inj (funext fun i => Fin.ext (le_antisymm (aux hx hy i) (aux hy hx i)))

def pulls (E : Set (Vec r)) (x : Point n r) : Set (Vec r) :=
  (fun u => u + sample x) ⁻¹' E

lemma pulls_borel {E : Set (Vec r)} (h : MeasurableSet E) (x : Point n r) :
    MeasurableSet (pulls E x) := (measurable_id.add_const _) h

lemma pulls_measure {E : Set (Vec r)} (h : MeasurableSet E) (x : Point n r) :
    (volume.restrict (little n r)).real (pulls E x) =
    (uniform r).real (E ∩ tile x) := by
  rw [uniform,measureReal_restrict_apply (pulls_borel h x),
    measureReal_restrict_apply (h.inter (tile_borel x)),
    Set.inter_eq_self_of_subset_left (Set.inter_subset_right.trans (tile_inside x))]
  have e : pulls E x ∩ little n r =
      (fun z => z + sample x) ⁻¹' (E ∩ tile x) := by
    ext z
    simp [pulls,tile]
  rw [e,Measure.real,measure_preimage_add_right]
  rfl

lemma sum_pulls (n : ℕ) {E : Set (Vec r)} (h : MeasurableSet E) :
    ∑ i : Point n r, (volume.restrict (little n r)).real (pulls E i) ≤
      (uniform r).real E := by
  haveI := (uniform_prior r).1
  have d : (↑(univ : Finset (Point n r)) : Set (Point n r)).PairwiseDisjoint
      (fun i => E ∩ tile i) := by
    intro i _ j _ ne
    exact Set.disjoint_left.mpr fun _ a b => ne (tile_unique a.2 b.2)
  simp_rw [pulls_measure h]
  rw [← measureReal_biUnion_finset d (fun i _ => h.inter (tile_borel i))]
  exact measureReal_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)

end
end Channel

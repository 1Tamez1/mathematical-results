import Channel.ScalarPaths
import Channel.Uniform
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! A generic translation of the finite grid is good at the vertices
and almost everywhere along each of its finitely many chords. -/
namespace Channel.Scalar
open MeasureTheory Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {r n q M : ℕ} {u : Vec r} {a b : Grid r q} {E : Set (Vec r)}
  {ε L : ℝ} {C : RealCode r 1 M L}

def vertex (u : Vec r) (a : Grid r q) : Vec r :=
  fun i => u i + ((a i).val:ℝ)/q

def deltaAt (a b : Grid r q) (t : ℝ) : Vec r :=
  fun i => (1-t)*(((a i).val:ℝ)/q) + t*(((b i).val:ℝ)/q)

def chord (u : Vec r) (a b : Grid r q) (t : ℝ) := u + deltaAt a b t

lemma vertex_in {a : Grid r (n+1)} (v : u ∈ little n r) :
    vertex u a ∈ little 0 r := by
  have h := little_plus v (pack a)
  have e : vertex u a = u + sample (pack a) := by
    funext i
    simp only [vertex,Pi.add_apply,sample,coord_pack]
  rwa [e]

lemma chord_zero (u : Vec r) (a b : Grid r q) : chord u a b 0 = vertex u a := by
  ext i
  simp [chord,deltaAt,vertex]

lemma chord_one (u : Vec r) (a b : Grid r q) : chord u a b 1 = vertex u b := by
  ext i
  simp [chord,deltaAt,vertex]

lemma chord_eval (u : Vec r) (a b : Grid r q) (t : ℝ) (i : Fin r) :
    chord u a b t i = (1-t)*vertex u a i + t*vertex u b i := by
  simp only [chord,deltaAt,vertex,Pi.add_apply]
  ring

lemma chord_fixed {i : Fin r} (h : a i = b i) (t : ℝ) (u : Vec r) :
    chord u a b t i = vertex u a i := by
  rw [chord_eval,vertex,vertex,h]
  ring

lemma unit_mem {x : Vec r} : x ∈ little 0 r ↔ ∀ i, 0 ≤ x i ∧ x i < 1 := by
  simp [little_mem]

lemma unit_cube {x : Vec r} (h : x ∈ little 0 r) : Cube x :=
  fun i => ⟨(unit_mem.mp h i).1,(unit_mem.mp h i).2.le⟩

lemma chord_in {a b : Grid r (n+1)} (v : u ∈ little n r)
    {t : ℝ} (s : t ∈ Set.Icc (0:ℝ) 1) : chord u a b t ∈ little 0 r := by
  apply unit_mem.mpr
  intro i
  obtain ⟨p,q⟩ := unit_mem.mp (vertex_in (a:=a) v) i
  obtain ⟨d,e⟩ := unit_mem.mp (vertex_in (a:=b) v) i
  rw [chord_eval]
  have z := s.1
  have m := sub_nonneg.mpr s.2
  refine ⟨add_nonneg (mul_nonneg m p) (mul_nonneg z d),?_⟩
  rcases s.2.eq_or_lt with h|h
  · simpa [h] using e
  linarith [mul_lt_mul_of_pos_left q (sub_pos.mpr h),mul_le_mul_of_nonneg_left e.le z]

lemma chord_close {a b : Grid r (n+1)} (v : u ∈ little n r) (s t : ℝ) :
    Within (dist s t) (chord u a b s) (chord u a b t) := by
  intro i
  have x := unit_cube (vertex_in (a:=a) v) i
  have y := unit_cube (vertex_in (a:=b) v) i
  have d : |vertex u b i - vertex u a i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have f : |chord u a b s i - chord u a b t i| ≤ dist s t := by
    rw [chord_eval,chord_eval,Real.dist_eq,
      show (1-s)*vertex u a i + s*vertex u b i - ((1-t)*vertex u a i+t*vertex u b i) =
        (s-t)*(vertex u b i-vertex u a i) by ring,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) d
  constructor <;> linarith [(abs_le.mp f).1,(abs_le.mp f).2]

lemma ae_translate (z : volume E = 0) (v : Vec r) :
    ∀ᵐ u : Vec r ∂volume, u + v ∉ E := by
  rw [ae_iff]
  simpa only [not_not] using (measure_preimage_add_right volume v E).trans z

lemma ae_chord (e : MeasurableSet E) (z : volume E = 0) (a b : Grid r q) :
    ∀ᵐ u : Vec r ∂volume, ∀ᵐ t : ℝ ∂volume, chord u a b t ∉ E := by
  have cont : Continuous (fun p : Vec r × ℝ => chord p.1 a b p.2) := by
    unfold chord deltaAt
    fun_prop
  have h : MeasurableSet {p : Vec r × ℝ | chord p.1 a b p.2 ∉ E} :=
    cont.measurable e.compl
  apply (Measure.ae_ae_comm (p:=fun u t => chord u a b t ∉ E) h).mpr
  exact ae_of_all _ (fun t => ae_translate z (deltaAt a b t))

lemma translate_grid (n : ℕ) (e : MeasurableSet E) (z : volume E = 0) :
    ∃ u ∈ little n r, (∀ a : Grid r (n+1), vertex u a ∉ E) ∧
      ∀ a b : Grid r (n+1), ∀ᵐ t : ℝ ∂volume, chord u a b t ∉ E := by
  have v : ∀ᵐ u : Vec r ∂volume, ∀ a : Grid r (n+1), vertex u a ∉ E :=
    ae_all_iff.mpr fun a => ae_translate z (fun i => ((a i).val:ℝ)/(n+1:ℕ))
  have g : ∀ᵐ u : Vec r ∂volume, ∀ a b : Grid r (n+1),
      ∀ᵐ t : ℝ ∂volume, chord u a b t ∉ E :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ae_chord e z a b
  by_contra h
  have y : volume (little n r) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp (v.and g))
    exact fun x hx a => h ⟨x,hx,a⟩
  rw [little_volume] at y
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne' y

end
end Channel.Scalar

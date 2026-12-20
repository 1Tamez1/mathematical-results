import Channel.Tiles

/-! Exact selection of a translated grid from a continuum certificate.
A shift is absorbed into the encoder by coordinatewise clipping. -/
namespace Channel
open MeasureTheory Presentation.Mesh Finset
open scoped Classical ENNReal
noncomputable section

variable {n r k M : ℕ} {L ε δ p : ℝ}

lemma choose_translate (n : ℕ) {E : Set (Vec r)} (h : MeasurableSet E)
    (b : (uniform r).real E ≤ p) :
    ∃ u ∈ little n r, hits (pulls (n:=n) E) u ≤ p * ((n+1:ℕ):ℝ)^r := by
  let μ : Measure (Vec r) := volume.restrict (little n r)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [little_volume]; finiteness)
  have a : μ.real Set.univ = (1/((n+1:ℕ):ℝ))^r := by
    rw [measureReal_restrict_apply_univ,Measure.real,little_volume,
      ENNReal.toReal_ofReal (by positivity)]
  let d := ((n+1:ℕ):ℝ)^r
  have hd : 0 < d := by unfold d; positivity
  let c := ⌊p*d⌋₊+1
  obtain ⟨int,q⟩ := hits_int (μ:=μ) (fun i : Point n r => pulls_borel h i)
  by_contra! e
  have low : (fun _ => (c:ℝ)) ≤ᵐ[μ] hits (pulls (n:=n) E) := by
    filter_upwards [ae_restrict_mem (little_borel n r)] with x hx
    have t := e x hx
    exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.floor_lt
      (mul_nonneg (measureReal_nonneg.trans b) hd.le) |>.mpr t))
  have g := integral_mono_ae (integrable_const _) int low
  rw [integral_const,a,smul_eq_mul,one_div,inv_pow,q] at g
  have t : d⁻¹ * c ≤ p := g.trans ((sum_pulls n h).trans b)
  rw [inv_mul_le_iff₀ hd,mul_comm d] at t
  exact (Nat.lt_floor_add_one (p*d)).not_ge (by simpa [c] using t)

def slide (u x : Vec r) : Vec r := fun i => min 1 (u i + x i)

lemma slide_cube {u x : Vec r} (v : u ∈ little n r) (w : Cube x) :
    Cube (slide u x) := fun i => ⟨le_min zero_le_one
      (add_nonneg (little_mem.mp v i).1 (w i).1),min_le_left _ _⟩

lemma slide_within {x y : Vec r} {a : ℝ} (u : Vec r) (z : 0 ≤ a)
    (v : Within a x y) : Within a (slide u x) (slide u y) := by
  intro i
  have e := v i
  simp only [slide, ← min_add_add_right]
  constructor <;> apply min_le_min <;> linarith

lemma slide_sample {u : Vec r} (v : u ∈ little n r) (i : Point n r) :
    slide u (sample i) = u + sample i := by
  funext j
  have h := (little_mem.mp (little_plus v i) j).2.le
  exact min_eq_right (by simpa only [zero_add,Nat.cast_one,div_one] using h)

def shiftedCode (C : RealCode r k M L) {u : Vec r} (v : u ∈ little n r) :
    RealCode r k M L where
  analog x := C.analog (slide u x)
  digital x := C.digital (slide u x)
  decode m z := C.decode m z - u
  bounded x := C.bounded (slide_cube v x)
  lip x y z t := C.lip (slide_cube v x) (slide_cube v y) z (slide_within u z t)

lemma shifted_good {C : RealCode r k M L} {u : Vec r} (v : u ∈ little n r)
    (i : Point n r) (g : C.Good ε δ (u + sample i)) :
    (shiftedCode C v).Good ε δ (sample i) := by
  intro z h
  change Within δ (C.analog (slide u (sample i))) z at h
  rw [slide_sample v] at h
  change Within ε (sample i) (C.decode (C.digital (slide u (sample i))) z - u)
  rw [slide_sample v]
  intro j
  have a := g _ h j
  simp only [Pi.add_apply,Pi.sub_apply] at a ⊢
  constructor <;> linarith

theorem Pass.uniform_reliable (n : ℕ) {C : RealCode r k M L}
    (c : Pass C (uniform r) ε δ p) :
    ∃ A : RealCode r k M L, A.Reliable n ε δ p := by
  obtain ⟨_,E,h,b,g⟩ := c
  obtain ⟨u,v,t⟩ := choose_translate n h b
  let D := univ.filter (fun i : Point n r => u ∈ pulls E i)
  refine ⟨shiftedCode C v,D,(div_le_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ)^r)).mpr t,?_⟩
  intro i hi
  refine shifted_good v i (g _ ?_ (fun he => hi (mem_filter.mpr ⟨mem_univ _,he⟩)))
  rw [← slide_sample v]
  exact slide_cube v (sample_cube i)

end
end Channel

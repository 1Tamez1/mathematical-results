import Channel.Receiver
import Channel.Diffuse
import Channel.SeedSpacing

/-! One receiver for all shifts. Reading the unshifted address
costs at most one cell width, also at a tie. -/
namespace Channel.Domain
open MeasureTheory Presentation.Mesh
open scoped Classical
noncomputable section

variable {r n P k : ℕ} {a L ε c p : ℝ} {x : Vec r}

open Ray

lemma blind_corner (x : Vec r) (z : 0 < n) (u : 1 ≤ n*ε) (h : a ∈ Set.Icc (0:ℝ) 1) :
    Within ε x (corner n 0 (label n a x)) := by
  intro i
  have v := Int.floor_le (phaseAt n a x i)
  have w := Int.lt_floor_add_one (phaseAt n a x i)
  obtain ⟨b,e⟩ := h
  unfold corner label phaseAt at *
  constructor <;> apply le_of_mul_le_mul_right _ (show (0:ℝ)<n by positivity) <;>
    rw [add_mul] <;> simp only [div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] <;> linarith

variable [Nonempty (Fin r)]

def blindScalar (r : ℕ) [Nonempty (Fin r)] (a : ℝ) (u : 0 < n) (v : 0 < c) (l : 1 ≤ L) :
    RealCode r 1 1 L :=
  { scalar r a u v l with decode := (scalar r 0 u v l).decode }

def blindPair (r : ℕ) [Nonempty (Fin r)] (a : ℝ) (u : 0 < n) (l : 1 ≤ L) :
    RealCode r 2 1 L :=
  { pair r a u l with decode := (pair r 0 u l).decode }

lemma blind_scalar (u : 0 < n) (v : 0 < c) (l : 1 ≤ L) (y : 1 ≤ n*ε)
    (b : a ∈ Set.Icc (0:ℝ) 1) (w : c ≤ height n a x) :
    (blindScalar r a u v l).Good ε 0 x := by
  intro z hz
  rw [← within_zero hz]
  simp only [blindScalar,scalar,tent,min_eq_left w,mul_div_cancel_left₀ _ v.ne',
    inverseTable_hit _ mark_inj]
  exact blind_corner _ u y b

lemma blind_pair (u : 0 < n) (l : 1 ≤ L) (y : 1 ≤ n*ε)
    (b : a ∈ Set.Icc (0:ℝ) 1) (w : 0 < height n a x) :
    (blindPair r a u l).Good ε 0 x := by
  intro z hz
  rw [← within_zero hz]
  simp only [blindPair,pair,one_ne_zero,if_false,if_true,tent,min_eq_right (height_box u a x).2,
    mul_div_cancel_left₀ _ w.ne', inverseTable_hit _ mark_inj]
  exact blind_corner _ u y b

omit [Nonempty (Fin r)] in
lemma coins_count (t : 0 < P) (s : Set (Fin P)) (b : (Finset.univ.filter
    (fun i => i ∈ s)).card ≤ r) (g : (r:ℝ) ≤ p*P) : (coins P).real s ≤ p := by
  rw [coins_real,div_le_iff₀ (by positivity : (0:ℝ) < P)]
  exact le_trans (Nat.cast_le.mpr b) g

lemma blind_finite_sound (u : 0 < n) (l : 1 ≤ L) (y : 1 ≤ n*ε)
    (t : 0 < P) (low : (r:ℝ) ≤ p*P) (b : 0 < margin n P) :
    Actual (fun i : Fin P => blindScalar r (phase i) u b l) (coins P) ε 0 p := by
  haveI := coins_prob t
  intro x _
  refine (measureReal_mono ?_).trans (coins_count t {i : Fin P | height n (phase i) x ≤
    margin n P} ?_ low)
  · intro i hi
    obtain ⟨z,g⟩ := phase_bounds i
    exact le_of_not_gt (fun h => hi (blind_scalar u b l y ⟨z,by linarith⟩ h.le))
  simpa only [Set.mem_setOf_eq] using seed_count u x P

lemma blind_finite_joint (u : 0 < n) (l : 1 ≤ L) (b : 0 < margin n P) :
    Joint (fun a : Fin P => blindScalar r (phase a) u b l) := by
  have B (a : Fin P) : Legal (blindScalar r (phase a) u b l) :=
    ⟨(scalar_legal (r:=r) (phase a) u b l).digital,(scalar_legal (r:=r) 0 u b l).decode⟩
  exact Joint.of_countable (zero_le_one.trans l) B

lemma blind_reader (u : 0 < n) (l : 1 ≤ L) (v : 0 < c) (a b : ℝ) :
    (blindScalar r a u v l).decode = (blindScalar r b u v l).decode := rfl

lemma blind_finite (u : 0 < n) (l : 1 ≤ L) (y : 1 ≤ n*ε) (e : 0 ≤ ε)
    (t : 0 < P) (low : (r:ℝ) ≤ p*P) : PrivateWith (coins P) r 1 L ε 0 p 1 := by
  have b : 0 < margin n P := by unfold margin Ray.width; positivity
  haveI := coins_prob t
  exact private_inside (blind_finite_joint (r:=r) u l b)
    (fun i j => blind_reader (r:=r) u l b (phase i) (phase j))
    (blind_finite_sound u l y t low b) (zero_le_one.trans l) e le_rfl

lemma blind_diffuse (u : 0 < n) (l : 1 ≤ L) (y : 1 ≤ n*ε) (e : 0 ≤ ε) (q : 0 ≤ p) :
    PrivateWith shiftLaw r 2 L ε 0 p 1 := by
  haveI := shift_prob
  have z := pair_joint (r:=r) u l
  have f : Measurable (fun a : ℝ × Fin 1 × Vec 2 => ((0:ℝ),a.2)) :=
    measurable_const.prodMk measurable_snd
  have j : Joint (fun a : ℝ => blindPair r a u l) := ⟨z.analog,z.tag,z.decode.comp f⟩
  refine private_inside j (fun _ _ => rfl) (fun x _ => ?_) (zero_le_one.trans l) e le_rfl
  have g : ∀ᵐ a : ℝ ∂volume, ∀ i, gap n a x i ∉ ({0} : Set ℝ) :=
    ae_all_iff.mpr fun i => Modulus.gap_null u (measure_singleton 0) x i
  have h : ∀ᵐ a ∂shiftLaw, (blindPair r a u l).Good ε 0 x := by
    filter_upwards [ae_restrict_of_ae g,ae_restrict_mem measurableSet_Icc] with a v b
    exact blind_pair u l y b (lt_of_le_of_ne (height_box u a x).1
      (Ne.symm (show height n a x ≠ 0 from v (nearest n a x))))
  rw [Measure.real,ae_iff.mp h,ENNReal.toReal_zero]
  exact q

end
end Channel.Domain

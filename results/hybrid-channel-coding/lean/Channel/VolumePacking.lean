import Channel.NoTagPacking

/-! Explicit volume bounds at every positive radius. A covering net
can be placed on either side of the analog signal. -/
namespace Channel.Packing
open Presentation.Mesh MeasureTheory Digital Query
open scoped ENNReal
noncomputable section

variable {r k M : ℕ} {ε L δ p : ℝ} {C : RealCode r k M L}

def window (ε : ℝ) (a : Vec r) :=
  Set.Icc (fun i => a i-ε) (fun i => a i+ε)

lemma window_volume (a : Vec r) (u : 0 ≤ ε) :
    volume (window ε a) = ENNReal.ofReal ((2*ε)^r) := by
  rw [window,Real.volume_Icc_pi,ENNReal.ofReal_pow (by positivity)]
  simp [show ∀ x : ℝ, x+ε-(x-ε) = 2*ε from fun x => by ring]

lemma inside_window {x a : Vec r} (t : Within ε x a) : x ∈ window ε a :=
  ⟨fun i => by dsimp; linarith [(t i).2],fun i => (t i).1⟩

lemma cover_volume {ι : Type} [Fintype ι] (u : 0 ≤ ε)
    (h : Pass C (uniform r) ε δ p)
    (y : ι → Vec k) (v : ∀ x, Cube x → ∃ j, Within δ (C.analog x) (y j)) :
    1-p ≤ M * (Fintype.card ι:ℝ) * (2*ε)^r := by
  obtain ⟨G,_,a,g⟩ := h.goodSet (uniform_prior r)
  let B (z : Fin M × ι) := window ε (C.decode z.1 (y z.2))
  have sub : G ⊆ ⋃ j, B j := by
    intro x hx
    obtain ⟨c,w⟩ := g x hx
    obtain ⟨j,t⟩ := v x c
    exact Set.mem_iUnion.mpr ⟨(C.digital x,j),inside_window (w _ t)⟩
  have b (z) : (uniform r).real (B z) ≤ (2*ε)^r := by
    have d : uniform r (B z) ≤ volume (B z) := Measure.restrict_le_self _
    rw [show volume (B z) = ENNReal.ofReal ((2*ε)^r) from window_volume _ u] at d
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top d).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  haveI : IsProbabilityMeasure (uniform r) := (uniform_prior r).1
  refine ((a.trans (measureReal_mono sub)).trans
    (measureReal_iUnion_fintype_le B)).trans ?_
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun z _ => b z)

theorem volume (l : 0 < L) (u : 0 ≤ ε) (d : 0 < δ)
    (h : Pass C (uniform r) ε δ p) :
    1-p ≤ M * (perAxis δ:ℝ)^k * (2*ε)^r ∧
    1-p ≤ M * (perAxis (δ/L):ℝ)^r * (2*ε)^r := by
  constructor
  · obtain ⟨f,g,b⟩ := centers d k
    have q := cover_volume u h g (fun x c => ⟨f (C.analog x),b _ (C.bounded c)⟩)
    simpa using q
  obtain ⟨f,g,b⟩ := centers (by positivity : 0 < δ/L) r
  let y (j) := C.analog (clip (g j))
  have q : ∀ x, Cube x → ∃ j, Within δ (C.analog x) (y j) := by
    intro x c
    have w := (within_dist (by positivity : 0 ≤ δ/L)).mp (b x c)
    have t := (clip_near c (g (f x))).trans ((min_le_right _ _).trans w)
    have a := C.lip c (clip_cube (g (f x))) (by positivity)
      ((within_dist (by positivity : 0 ≤ δ/L)).mpr t)
    rw [mul_div_cancel₀ _ l.ne'] at a
    exact ⟨f x,a⟩
  simpa using cover_volume u h y q

lemma axis (d : 0 < δ) (b : δ ≤ 1) : (perAxis δ:ℝ)*δ ≤ 1 := by
  unfold perAxis
  rcases le_total (1/2) δ with z|z
  · have g : ⌈1/(2*δ)⌉₊ ≤ 1 := Nat.ceil_le.mpr (by
      rw [Nat.cast_one,div_le_iff₀ (by positivity)]; linarith)
    exact (mul_le_of_le_one_left d.le (by exact_mod_cast g)).trans b
  have y := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/(2*δ))
  have a := (lt_div_iff₀ (by positivity : 0 < 2*δ)).mp
    (show (⌈1/(2*δ)⌉₊:ℝ)-1 < 1/(2*δ) by linarith)
  linarith

end
end Channel.Packing

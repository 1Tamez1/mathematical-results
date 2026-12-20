import Channel.ExactWire

/-! Exact criterion at equal positive dimensions. The same test applies
to all points, zero-risk normalized volume and the zero-risk worst prior. -/
namespace Channel.Packing
open Presentation.Mesh MeasureTheory Digital
open scoped Classical
noncomputable section

variable {r : ℕ} {L ε δ : ℝ} {C : RealCode r r 1 L}

theorem necessary (u : 0 < r) (l : 1 ≤ L) (t : 0 < ε) (a : ε < 1/2)
    (d : 0 ≤ δ) (h : Pass C (uniform r) ε δ 0) : Allows L ε δ := by
  obtain ⟨n,f,_,b⟩ := tune t
  let q := perAxis ε
  have p : 0 < q := Nat.ceil_pos.mpr (by positivity)
  have z : 0 < (q:ℝ) := by exact_mod_cast p
  have v : 1 ≤ (q:ℝ)*(2*ε) := by
    change 1 ≤ (⌈1/(2*ε)⌉₊:ℝ)*_
    rwa [f] at b
  constructor
  · rcases d.eq_or_lt with g|g
    · simp [← g]
    have w := volume_zero t g h
    rw [one_mul] at w
    have e := (Nat.pow_le_pow_iff_left u.ne').mp w
    have j : n < perAxis δ := lt_of_lt_of_le (by rw [perAxis,← f]; omega) e
    have y := (lt_div_iff₀ (by positivity)).mp (Nat.lt_ceil.mp j)
    rw [perAxis,← f,Nat.cast_succ,add_sub_cancel_right]
    exact y
  have b := volume_limit p p (Nat.pow_lt_pow_left (Nat.lt_succ_self q) u.ne')
    l t (by linarith) ((div_le_iff₀' z).mpr v) h
  have w := mul_le_mul_of_nonneg_left b z.le
  change (q:ℝ)*(2*δ) ≤ 1+L*((q:ℝ)*(2*ε)-1)
  have q' : (q:ℝ)*(1/(q:ℝ)) = 1 := mul_one_div_cancel z.ne'
  linarith [congrArg (fun x : ℝ => L*x) q']

theorem equal (u : 0 < r) (l : 1 ≤ L) (t : 0 < ε) (v : ε ≤ 1) (d : 0 ≤ δ) :
    let E := 1/2 ≤ ε ∨ Allows L ε δ
    (Mall r r L ε δ = 1 ↔ E) ∧ (Mp r r L ε δ 0 = 1 ↔ E) ∧
    (minimum (UniformBudget r r L ε δ 0) = 1 ↔ E) ∧
    (Mlot r r L ε δ 0 = 1 ↔ E) ∧ (Mpub r r L ε δ 0 = 1 ↔ E) := by
  let E := 1/2 ≤ ε ∨ Allows L ε δ
  have A := Mall_attained r r δ l t v
  have f : E → AllPoints r r L ε δ 1 := by
    rintro (g|g)
    · rwa [(coarse_exact r r δ (zero_le_one.trans l) g (le_refl 0)).1] at A
    exact no_tag r l t v g
  have g (y : UniformBudget r r L ε δ 0 1) : E := by
    obtain ⟨C,c⟩ := y
    rcases le_or_gt (1/2) ε with b|b
    · exact Or.inl b
    exact Or.inr (necessary u l t b d c)
  have z : Mall r r L ε δ = 1 ↔ E := by
    refine ⟨fun h => g ?_,fun p => single_message (f p) (fun _ q => q.one)⟩
    rw [← h]
    exact A.worst le_rfl _ (uniform_prior _)
  have P := (A.shared le_rfl).lottery (zero_le_one.trans l)
  have Q : UniformBudget r r L ε δ 0 _ := A.worst (le_refl 0) _ (uniform_prior _)
  have N : ∀ M, UniformBudget r r L ε δ 0 M → (1:ℝ) ≤ M := by
    rintro _ ⟨C,_⟩
    exact code_one C
  rw [finite_size_zero]
  refine ⟨z,⟨fun h => g ?_,fun p => single_message ((f p).worst le_rfl) (fun _ q => q.one)⟩,
    ⟨fun h => g ?_,fun p => single_message
      (show UniformBudget r r L ε δ 0 1 from (f p).worst le_rfl _ (uniform_prior _)) N⟩,
    ⟨fun h => g ?_,fun p => single_message ((f p).shared le_rfl |>.lottery (zero_le_one.trans l))
      (fun _ q => (q.worst t.le d).one)⟩,z⟩
  · rw [← h]
    exact Mp_attained r r δ l t v le_rfl _ (uniform_prior _)
  · rw [← h]
    exact min_spec ⟨_,Q⟩
  rw [← h]
  exact (min_spec ⟨_,P⟩).worst t.le d _ (uniform_prior _)

theorem speed_tie (r : ℕ) (u : 0 < r) :
    Mall r r (3/2) (3/10) (13/40) = 1 ∧
    ∀ δ : ℝ, 13/40 < δ → Mall r r (3/2) (3/10) δ ≠ 1 := by
  have c : perAxis (3/10) = 2 := by
    rw [perAxis,Nat.ceil_eq_iff (by decide)]
    norm_num
  constructor
  · apply (equal u (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1.mpr
    norm_num [Allows,c]
  intro y h g
  have w := (equal u (by norm_num : (1:ℝ) ≤ 3/2) (by norm_num : (0:ℝ) < 3/10)
    (by norm_num) (show 0 ≤ y by linarith)).1.mp g
  norm_num [Allows,c] at w
  linarith

theorem packing_tie (r : ℕ) (u : 0 < r) :
    Mall r r 3 (1/5) (1/4) ≠ 1 ∧
    ∀ δ : ℝ, 0 ≤ δ → δ < 1/4 → Mall r r 3 (1/5) δ = 1 := by
  have c : perAxis (1/5) = 3 := by
    rw [perAxis,Nat.ceil_eq_iff (by decide)]
    norm_num
  constructor
  · intro h
    have w := (equal u (by norm_num : (1:ℝ) ≤ 3) (by norm_num : (0:ℝ) < 1/5)
      (by norm_num) (by norm_num : (0:ℝ) ≤ 1/4)).1.mp h
    norm_num [Allows,c] at w
  intro δ d g
  apply (equal u (by norm_num) (by norm_num) (by norm_num) d).1.mpr
  norm_num [Allows,c]
  constructor <;> linarith

end
end Channel.Packing

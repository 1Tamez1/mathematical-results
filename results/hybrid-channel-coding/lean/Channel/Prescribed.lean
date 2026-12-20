import Channel.SeedUpper

/-! A prescribed public seed distribution. Success is the literal closed
ball condition. For finitely many uniform seeds the integer loss allowance
can also be attained by Borel certificates. -/
namespace Channel.Seed
open MeasureTheory Presentation.Mesh Finset
open scoped Classical
noncomputable section

variable {ι : Type} [MeasurableSpace ι] {ρ : Measure ι}
    {r k P M b : ℕ} {L ε δ p : ℝ} {F : Fin P → RealCode r k M L}

def Budget (ρ : Measure ι) (r k : ℕ) (L ε δ p : ℝ) (M : ℕ) :=
  ∃ F : ι → RealCode r k M L, Joint F ∧ Actual F ρ ε δ p

def size (ρ : Measure ι) (r k : ℕ) (L ε δ p : ℝ) :=
  minimum (Budget ρ r k L ε δ p)

lemma Budget.worst [StandardBorelSpace ι] [IsProbabilityMeasure ρ]
    (h : Budget ρ r k L ε δ p M) (u : 0 ≤ ε) (d : 0 ≤ δ) : Worst r k L ε δ p M := by
  obtain ⟨_,j,f⟩ := h
  exact f.worst j u d

lemma public_iff (a : 0 < P) : Actual F (coins P) ε δ p ↔ Public ε δ p F := by
  have t : 0 < (P:ℝ) := by exact_mod_cast a
  simp only [Actual,Public,coins_real,div_le_iff₀ t,Set.mem_setOf_eq]
  congr!

lemma of_shared (h : Shared r k L ε δ p M P) (l : 0 ≤ L) :
    Budget (coins P) r k L ε δ p M := by
  obtain ⟨G,g,f⟩ := h.public
  exact ⟨G,Joint.of_countable l g,(public_iff h.1).mpr f⟩

lemma uniform_iff (a : 0 < P) (l : 0 ≤ L) :
    Budget (coins P) r k L ε δ p M ↔
      ∃ F : Fin P → RealCode r k M L, (∀ i, Legal (F i)) ∧ Public ε δ p F := by
  constructor
  · rintro ⟨G,h,u⟩
    exact ⟨G,h.legal,(public_iff a).mp u⟩
  rintro ⟨G,h,u⟩
  exact ⟨G,Joint.of_countable l h,(public_iff a).mpr u⟩

def factor (r k : ℕ) := max (loss r) (k:ℝ)

lemma factor_one (r k : ℕ) : 1 ≤ factor r k := (loss_one _).trans (le_max_left _ _)

lemma Family.cost (a : 0 < P) (o : 0 < k) (u : 0 < ε) (e : ε ≤ 1) (l : 1 ≤ L)
    (w : δ ≤ noise r k P b ε) :
    ∃ M, Family r k P M b L ε δ ∧ (M:ℝ) ≤ (k:ℝ)*(1/ε)^(r-(b+1)*k) := by
  obtain ⟨T,f,g⟩ := upper r b a o u e l w
  have t := (Nat.cast_le (α:=ℝ)).mpr g
  rw [Nat.cast_mul] at t
  exact ⟨T,f,t.trans (mul_le_mul_of_nonneg_left (budget _ u e) (by positivity))⟩

theorem uniform_order (a : 0 < P) (o : 0 < k) (u : 0 < ε) (e : ε ≤ 1) (l : 1 ≤ L)
    (q : 0 ≤ p) (h : p < 1) (v : 0 ≤ δ) (w : δ ≤ noise r k P (allowance p P) ε) :
    let T := (1/ε)^(r-(allowance p P+1)*k)
    Order (Budget (coins P) r k L ε δ p) T (factor r k) ∧
    Order (fun M => Shared r k L ε δ p M P) T (factor r k) := by
  have z := zero_le_one.trans l
  obtain ⟨M,f,t⟩ := Family.cost a o u e l w
  have t' := t.trans (mul_le_mul_of_nonneg_right (le_max_right (loss r) (k:ℝ))
    (by positivity))
  have g := f.shared a (allowance_spec a q h).1
  have lo (i : ℕ) (b : Budget (coins P) r k L ε δ p i) :
      (1/ε)^(r-(allowance p P+1)*k) ≤ factor r k * i := by
    obtain ⟨_,_,j⟩ := (uniform_iff a z).mp b
    exact (uniform_lower a j q h z u v o).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact ⟨⟨lo,M,of_shared g z,t'⟩,fun i b => lo i (of_shared b z),M,g,t'⟩

/-- All noise-free regimes, with arbitrary positive P and no requirement
that the seed can be chosen by the code designer. -/
theorem prescribed (r k : ℕ) (o : 0 < k) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (P : ℕ) (L ε p : ℝ), 0 < P → 1 ≤ L → 0 < ε → ε ≤ 1 →
      0 ≤ p → p < 1 →
      let T := (1/ε)^(r-(⌊p*(P:ℝ)⌋₊+1)*k)
      let M := size (coins P) r k L ε 0 p
      Budget (coins P) r k L ε 0 p M ∧ T ≤ D*M ∧ (M:ℝ) ≤ D*T := by
  refine ⟨factor r k,factor_one _ _,fun P L ε p a l u e q h => ?_⟩
  exact (uniform_order a o u e l q h le_rfl (noise_spec r _ a o u e).1.le).1.minimum_bounds

end
end Channel.Seed

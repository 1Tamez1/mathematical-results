import Channel.ScalarLinear
import Channel.SeedThreshold

/-! Unequal seed weights cannot lower the order. The combination of
a cyclic window of heavy seeds with the scalar rate is conclusive at
every noise scale. -/
namespace Channel.Modulus.Seeded
open MeasureTheory Presentation.Mesh Finset Ray
open scoped Classical
noncomputable section

variable {m r M P : ℕ} {ε p δ L : ℝ} {ω : ℝ → ℝ}

def Weighted (r : ℕ) (ω : ℝ → ℝ) (ε δ p : ℝ) (P M : ℕ) :=
  ∃ (ρ : Measure (Fin P)) (F : Fin P → Code r M ω), IsProbabilityMeasure ρ ∧ Actual F ρ ε δ p

lemma unweight (a : Fixed r ω ε δ p P M) : Weighted r ω ε δ p P M := by
  obtain ⟨v,F,w⟩ := a
  exact ⟨coins P,F,coins_prob v,w⟩

lemma draw {ρ : Measure (Fin P)} [IsProbabilityMeasure ρ] (a : 0 < P) (h : p < 1) :
    ∃ T : Finset (Fin P), T.card ≤ Seed.allowance p P+1 ∧ p < ρ.real T := by
  by_contra! w
  have t := Seed.average ρ a h w
  exact (by simpa only [Seed.allowance,Nat.cast_succ] using
    (not_lt.mpr t) : ¬ p*(P:ℝ) < (⌊p*(P:ℝ)⌋₊:ℝ)+1) (Nat.lt_floor_add_one _)

lemma supported (s : Shape ω) (u : 0 < ε) (e : ε ≤ 1) (o : 0 ≤ δ)
    {ρ : Measure (Fin P)} [IsProbabilityMeasure ρ] {F : Fin P → Code (1+m) M ω}
    (a : 0 < P) (h : p < 1) (g : Actual F ρ ε δ p) :
    (1/ε)^(m-Seed.allowance p P) ≤ Seed.loss (1+m) * M := by
  obtain ⟨T,b,j⟩ := draw (ρ:=ρ) a h
  let l := Fintype.equivFinOfCardEq (α:=↥T) (Fintype.card_coe T)
  let A (i : Fin T.card) := F (l.symm i).val
  have z (x : Vec (1+m)) (hx : Cube x) : ∃ i, (A i).Good ε δ x := by
    by_contra! q
    apply j.not_ge
    refine le_trans (measureReal_mono ?_) (g x hx)
    intro i hi
    have d := q (l ⟨i,hi⟩)
    simpa [A] using d
  have t := cover s u o A z
  have w := Seed.bound (c:=T.card) (r:=1+m) (ε:=ε)
    (by decide : 0 < 1) (F ⟨0,a⟩).one (by simpa only [mul_one] using t)
  exact (pow_le_pow_right₀ ((one_le_div u).mpr e) (by omega : m-Seed.allowance p P ≤
    1+m-T.card*1)).trans w

theorem weighted (s : Shape ω) (m : ℕ) (a : 0 < P) (u : 0 < ε) (e : ε ≤ 1)
    (o : 0 ≤ δ) (v : δ ≤ 1) (q : 0 ≤ p) (h : p ≤ 1/2) :
    Order (Weighted (1+m) ω ε δ p P) (fee m P ω ε δ p) (constant m) := by
  obtain ⟨i,g,b⟩ := (prescribed s m a u e o v q h).1.2
  refine ⟨?_,i,unweight g,b⟩
  rintro M ⟨ρ,F,t,w⟩
  have l := (supported s u e o a (by linarith : p < 1) w).trans
    (mul_le_mul_of_nonneg_right (le_max_left (Seed.loss (1+m)) (cost m)) (by positivity))
  exact lower_split s u e o v q h ⟨Fin P,inferInstance,inferInstance,ρ,F,t,Joint.finite s F,w⟩ l

theorem flexible (m : ℕ) (a : 0 < P) (h : Admissible L ε δ p) :
    Order (fun M => ∃ ρ : Measure (Fin P), IsProbabilityMeasure ρ ∧
      Seed.Budget ρ (1+m) 1 L ε δ p M)
      (fee m P (linear L) ε δ p) (constant m) := by
  obtain ⟨i,b,t⟩ := (scalar m a h).1.2
  refine ⟨?_,i,⟨coins P,coins_prob a,b⟩,t⟩
  rintro M ⟨ρ,e,F,j,u⟩
  exact (weighted (linear_shape h.slope) m a h.acc h.coarse h.noise h.bounded h.risk h.half).1 M
    ⟨ρ,fun i => convert (F i) (j.legal i) (recover (F i)),e,u⟩

end
end Channel.Modulus.Seeded

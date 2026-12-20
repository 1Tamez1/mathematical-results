import Channel.SquareExact
import Channel.UniformGap

/-! Exact one-symbol boundaries when the analog dimension is too small
for an embedding. The seed class matters only in the noiseless case. -/
namespace Channel.Crossing
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {r k M : ℕ} {L ε δ : ℝ} {C : RealCode r k M L}

lemma full_lower (b : k < r) (a : Pass C (uniform r) ε δ 0)
    (l : 1 ≤ L) (t : 0 < ε) (d : 0 ≤ δ) (w : 0 < δ ∨ k ≤ 1) :
    ⌈1/(2*ε)⌉₊ ≤ M := by
  rcases d.eq_or_lt with q|q
  · subst δ
    have u := w.resolve_left (lt_irrefl _)
    rcases Nat.eq_zero_or_pos k with j|j
    · subst k
      obtain ⟨v,E,g,e,h⟩ := a
      have c : Pass C (uniform r) ε 1 0 :=
        ⟨v,E,g,e,fun x hx z => good_no_channel (h x hx z) 1⟩
      exact uniform_code b c l t zero_lt_one
    have h : k = 1 := by omega
    subst k
    exact Square.uniform_code b a (zero_le_one.trans l) t
  exact uniform_code b a l t q

lemma half (t : 0 < ε) (q : ⌈1/(2*ε)⌉₊ ≤ 1) : 1/2 ≤ ε := by
  have g := Nat.ceil_le.mp q
  rw [Nat.cast_one,div_le_iff₀ (by positivity)] at g
  linarith

theorem single_all (b : k < r) (l : 1 ≤ L) (t : 0 < ε) (v : ε ≤ 1) (d : 0 ≤ δ) :
    (Mall r k L ε δ = 1 ↔ 1/2 ≤ ε) ∧ (Mpub r k L ε δ 0 = 1 ↔ 1/2 ≤ ε) := by
  rw [finite_size_zero]
  apply and_self_iff.mpr
  refine ⟨fun h => ?_,fun h => (coarse_exact r k δ (zero_le_one.trans l) h (le_refl 0)).1⟩
  obtain ⟨C,_,g⟩ := Mall_attained r k δ l t v
  exact half t ((entire_code b g (zero_le_one.trans l) t d).trans_eq h)

theorem single_prior (b : k < r) (l : 1 ≤ L) (t : 0 < ε) (v : ε ≤ 1) (d : 0 ≤ δ) :
    let E := 1/2 ≤ ε ∨ (δ = 0 ∧ 2 ≤ k)
    (Mp r k L ε δ 0 = 1 ↔ E) ∧
    (minimum (UniformBudget r k L ε δ 0) = 1 ↔ E) ∧
    (Mlot r k L ε δ 0 = 1 ↔ E) := by
  let E := 1/2 ≤ ε ∨ (δ = 0 ∧ 2 ≤ k)
  have f : E → Lottery r k L ε δ 0 1 := by
    rintro (g|⟨g,h⟩)
    · have a := Mall_attained r k δ l t v
      rw [(coarse_exact r k δ (zero_le_one.trans l) g (le_refl 0)).1] at a
      exact (a.shared le_rfl).lottery (zero_le_one.trans l)
    subst δ
    exact lottery_one r t v l le_rfl zero_le_one (Or.inr (Or.inl h))
  have g (y : UniformBudget r k L ε δ 0 1) : E := by
    obtain ⟨C,c⟩ := y
    by_cases w : δ = 0 ∧ 2 ≤ k
    · exact Or.inr w
    have u : 0 < δ ∨ k ≤ 1 := by
      rcases d.eq_or_lt with e|e
      · exact Or.inr (by by_contra! h; exact w ⟨e.symm,h⟩)
      exact Or.inl e
    exact Or.inl (half t (full_lower b c l t d u))
  have A := Mall_attained r k δ l t v
  have o := (A.shared le_rfl).lottery (zero_le_one.trans l)
  have Q : UniformBudget r k L ε δ 0 _ := A.worst (le_refl 0) _ (uniform_prior r)
  have N : ∀ M, UniformBudget r k L ε δ 0 M → (1:ℝ) ≤ M := by
    rintro _ ⟨C,_⟩
    exact code_one C
  refine ⟨⟨fun h => g ?_,fun p =>
      single_message ((f p).worst t.le d) (fun _ q => q.one)⟩,
    ⟨fun h => g ?_,fun p => single_message
      (show UniformBudget r k L ε δ 0 1 from (f p).worst t.le d _ (uniform_prior _)) N⟩,
    ⟨fun h => g ?_,fun p => single_message (f p) (fun _ q => (q.worst t.le d).one)⟩⟩
  · rw [← h]
    exact Mp_attained r k δ l t v le_rfl _ (uniform_prior _)
  · rw [← h]
    exact min_spec ⟨_,Q⟩
  rw [← h]
  exact (min_spec ⟨_,o⟩).worst t.le d _ (uniform_prior _)

end
end Channel.Crossing

import Channel.ExactGrid

/-! A common admissible reading forces distinct messages on every good
point of a separated set. This includes the equality case δ = 1/2. -/
namespace Channel.Digital
open Presentation.Mesh MeasureTheory Finset
open scoped Classical
noncomputable section

variable {r k B M : ℕ} {L ε δ p : ℝ} {x : Vec r}

def middle (k : ℕ) : Vec k := fun _ => 1/2

lemma blocked (q : k = 0 ∨ 1/2 ≤ δ) {y : Vec k} (h : Cube y) :
    Within δ y (middle k) := by
  rcases q with rfl|a
  · intro i
    exact Fin.elim0 i
  intro i
  simp only [middle]
  constructor <;> linarith [(h i).1,(h i).2]

lemma finite_prior {f : Fin B → Vec r} (b : 0 < B) (v : ∀ i, Cube (f i)) :
    Prior ((coins B).map f) := by
  have e : Measurable f := Measurable.of_discrete
  refine ⟨Query.prob_map (coins_prob b) e,?_⟩
  rw [ae_iff]
  change ((coins B).map f) (unitBox r)ᶜ = 0
  rw [Measure.map_apply e (box_measurable r).compl]
  have z : f ⁻¹' (unitBox r)ᶜ = ∅ := by ext i; simp [unitBox,v]
  rw [z,measure_empty]

lemma passing {f : Fin B → Vec r} (b : 0 < B) (v : ∀ i, Cube (f i))
    (pack : ∀ i j, Within (ε+ε) (f i) (f j) → i = j)
    (q : k = 0 ∨ 1/2 ≤ δ) {C : RealCode r k M L}
    (c : Pass C ((coins B).map f) ε δ p) : (1-p)*B ≤ M := by
  obtain ⟨_,E,h,t,w⟩ := c
  rw [← Query.prob_event (show Measurable f from Measurable.of_discrete) h,
    coins_real,div_le_iff₀ (by exact_mod_cast b : (0:ℝ) < B)] at t
  let S := univ.filter (fun i => f i ∉ E)
  have z : S.card ≤ M := by
    rw [← Fintype.card_fin M,← card_univ]
    refine card_le_card_of_injOn (fun i => C.digital (f i)) (fun _ _ => mem_univ _) ?_
    intro i hi j hj e
    have d := w _ (v i) (mem_filter.mp hi).2 _ (blocked q (C.bounded (v i)))
    have a := w _ (v j) (mem_filter.mp hj).2 _ (blocked q (C.bounded (v j)))
    change C.digital (f i) = C.digital (f j) at e
    rw [e] at d
    exact pack _ _ (d.triangle a)
  have y := filter_card_add_filter_neg_card_eq_card (s:=univ) (fun i => f i ∈ E)
  rw [card_univ,Fintype.card_fin] at y
  have u : ((univ.filter (fun i => f i ∈ E)).card:ℝ) + S.card = B := by exact_mod_cast y
  change ((univ.filter (fun i => f i ∈ E)).card:ℝ) ≤ p*B at t
  linarith [show (S.card:ℝ) ≤ M by exact_mod_cast z]

lemma blocked_lower (u : 0 < ε) (q : k = 0 ∨ 1/2 ≤ δ) (w : Worst r k L ε δ p M) :
    codeSize r ε p ≤ M := by
  obtain ⟨f,v,b⟩ := packing r u
  obtain ⟨_,h⟩ := w _ (finite_prior (count_pos r u) v)
  exact Nat.ceil_le.mpr (passing (count_pos r u) v b q h)

end
end Channel.Digital

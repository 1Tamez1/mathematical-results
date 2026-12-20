import Channel.Offers

/-! The actual offer, selected with ties, gives a legal real code with
a short public seed. A zero risk allowance always selects projection. -/
namespace Channel.Arithmetic
open Presentation.Mesh Finset Evaluation

variable {n B s k m r S P j M : ℕ} {R K Y L ε δ p : ℝ} {e d a : ℚ}

noncomputable section

theorem plan_sound (k m : ℕ) (z : 0 < n) (a : 1 ≤ n*ε) (d : 0 < δ)
    (u : 1 ≤ L) (y : 0 ≤ p) (e : p ≤ 1) :
    Sound (analog n k m δ (planReal n k m L δ p)) L ε δ p ∧
    p*seeds (planReal n k m L δ p) ≤ Evaluation.expense k m := by
  let Good (x : Design) := Sound (analog n k m δ x) L ε δ p ∧
    p*seeds x ≤ Evaluation.expense k m
  have flat : Good (.projection (cycles n δ)) :=
    ⟨plain_sound k m z a d u y,by simpa [seeds] using e.trans (Evaluation.expense_one k m)⟩
  change Good (select n k m _ _ _)
  rcases select_cases n k m (cycles n δ) (bidReal n k m L δ p) k with f|⟨j,v,c,f⟩
  · rw [f]; exact flat
  rw [f]
  simp only [bidReal]
  split
  · rename_i h
    obtain ⟨w,b⟩ := h
    have q := c.trans (Nat.le_add_right k m)
    have t := (cap_iff z (v.trans_le c) (banks_pos _ _ _) d u b).mpr le_rfl
    refine ⟨live_sound v c a t (seed_positive w q) (seed_lower w _ _),?_⟩
    rw [seeds,mul_comm]
    exact (seed_upper w e q).trans ((le_max_left _ _).trans (expense_charge m c))
  exact flat

lemma plan_zero (n k m : ℕ) (L δ : ℝ) :
    planReal n k m L δ 0 = .projection (cycles n δ) := by
  rcases select_cases n k m (cycles n δ) (bidReal n k m L δ 0) k with f|⟨j,_,_,f⟩
  · exact f
  rw [planReal,f]
  simp [bidReal]

theorem selected_rational (k m : ℕ) {l : ℚ} (z : 0 < n) (t : 1 ≤ (n:ℚ)*e)
    (v : 0 < d) (u : 1 ≤ l) (y : 0 ≤ a) (f : a ≤ 1) :
    Executes (program n k m d (plan n k m l d a)) e d a := by
  apply (program_refines _ _ _ _ _).executes (L:=(l:ℝ))
  rw [← plan_over]
  exact (plan_sound k m z (by exact_mod_cast t) (by exact_mod_cast v)
    (by exact_mod_cast u) (by exact_mod_cast y) (by exact_mod_cast f)).1

end

end Channel.Arithmetic

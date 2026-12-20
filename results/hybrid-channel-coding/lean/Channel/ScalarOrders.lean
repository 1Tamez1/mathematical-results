import Channel.ScalarStable

/-! A uniform choice of constants for the scalar problem across both
risk and everywhere criteria and all moduli. Also a direct transport
principle for prices expressed in terms of accuracy. -/
namespace Channel.Modulus
open MeasureTheory
open scoped Classical
noncomputable section

variable {ω : ℝ → ℝ} {a b c ε δ p C D J : ℝ} {m r B : ℕ}

lemma single (g : Worst r ω ε δ p 1) (u : 1 ≤ D) :
    Order (Worst r ω ε δ p) 1 D ∧ Order (Uniform r ω ε δ p) 1 D := by
  have v : (↑(1:ℕ):ℝ) ≤ D*1 := by simpa using u
  exact ⟨⟨fun _ h => one_le_mul_of_one_le_of_one_le u h.one,1,g,v⟩,
    fun _ h => one_le_mul_of_one_le_of_one_le u h.choose.one,1,g _ (uniform_prior _),v⟩

theorem total_orders (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ ω, Shape ω → ∀ ε δ p, Admissible 1 ε δ p →
      Order (All (1+m) ω ε δ) (full m ε δ) D ∧
      Order (Worst (1+m) ω ε δ p) (total m ω ε δ p) D ∧
      Order (Uniform (1+m) ω ε δ p) (total m ω ε δ p) D := by
  obtain ⟨D,v,t⟩ := theorem_seven m
  have w : 1 ≤ max D (exactCost m) := v.trans (le_max_left _ _)
  refine ⟨_,w,?_⟩
  intro ω s ε δ p h
  have u := h.acc
  have z := h.noise
  have n : 0 ≤ (1/ε)^m := by positivity
  refine ⟨(all_orders s m u h.coarse z h.bounded).grow (n.trans (le_max_left _ _))
    (le_max_right _ _),?_⟩
  obtain ⟨pos,alt,low,high,small⟩ := t ω s ε u h.coarse
  rcases z.eq_or_lt with q|q
  · subst δ
    by_cases b : p = 0 ∧ FiniteSlope ω
    · rw [total,if_pos rfl,if_pos b,b.1]
      exact ⟨(low b.2).1.grow n (le_max_left _ _),(low b.2).2.grow n (le_max_left _ _)⟩
    rw [total,if_pos rfl,if_neg b]
    rcases h.risk.eq_or_lt with e|e
    · rw [← e]
      exact single (high (alt.resolve_left (fun f => b ⟨e.symm,f⟩))).1 w
    exact single (small _ e).1 w
  rw [total,if_neg q.ne']
  have f := pos δ p q h.bounded h.risk h.half
  have b := zero_le_one.trans (rate_ge m ω ε δ p)
  exact ⟨f.1.grow b (le_max_left _ _),f.2.1.grow b (le_max_left _ _)⟩

lemma transport {F F' : ℝ → ℕ → Prop} {G : ℕ → Prop} {T : ℝ → ℝ}
    (sc : Stable r T) (z : 0 ≤ T ε) (u : 0 < ε) (v : ε ≤ 1)
    (base : 1 ≤ D) (c : 1 ≤ C) (j : 1 ≤ J)
    (down : ∀ t, 0 < t → t ≤ 1 → Order (F t) (T t) D)
    (up : ∀ t, 0 < t → t ≤ 1 → Order (F' t) (T t) D)
    (converse : ∀ M, G M → F (min 1 (J*ε)) M)
    (build : ∀ M, F' (ε/C) M → G (B*M)) :
    Order G (T ε) (Query.cost r B D C J) := by
  rw [← normalize_at T u v]
  refine Query.transport sc.normal (by rwa [normalize_at _ u v]) u v base c j ?_ ?_ converse build
  · intro t h e
    rw [normalize_at _ h e]
    exact down _ h e
  intro t h e
  rw [normalize_at _ h e]
  exact up _ h e

end
end Channel.Modulus

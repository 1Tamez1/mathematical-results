import Channel.Moving

/-! A complete lower envelope including the equality cases. -/
namespace Channel.Phases
open Presentation.Mesh MeasureTheory Finset
noncomputable section

variable {i j k m : ℕ} {u ℓ β N : ℝ}

@[simp] lemma threshold_zero (k : ℕ) (u ℓ : ℝ) : threshold k u ℓ 0 = 0 := by
  simp [threshold,release,crossing]

lemma threshold_last (k : ℕ) (u ℓ : ℝ) : threshold k u ℓ k = (k:ℝ)*(u+ℓ) := by
  have t : 0 < (k:ℝ)+1 := by positivity
  rw [threshold,release,crossing,add_sub_cancel_left,div_one,add_comm ℓ,
    mul_right_comm (k:ℝ),mul_div_cancel_right₀ _ t.ne',max_self]

lemma threshold_strict (v : 0 ≤ u) (l : 0 ≤ ℓ) (p : 0 < u+ℓ)
    (a : i < j) (b : j ≤ k) :
    threshold k u ℓ i < threshold k u ℓ j := by
  have t : (i:ℝ) < j := by exact_mod_cast a
  have z := room b
  have w := room (a.le.trans b)
  have f : release k u ℓ i < release k u ℓ j := by
    have d : 0 < ℓ + u/((k:ℝ)+1-j) := by
      rcases l.eq_or_lt with q|q
      · rw [← q,zero_add]
        exact div_pos (by linarith) z
      positivity
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_left v z (by linarith))) (Nat.cast_nonneg i)).trans_lt
        (mul_lt_mul_of_pos_right t d)
  have g : crossing k u ℓ i < crossing k u ℓ j := by
    apply div_lt_div_of_pos_right _ (by positivity)
    apply mul_lt_mul_of_pos_right _ p
    exact (mul_lt_mul_of_pos_right t (by positivity : 0 < (i:ℝ)+1)).trans_le
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  exact max_lt (f.trans_le (le_max_left _ _)) (g.trans_le (le_max_right _ _))

lemma threshold_mono (v : 0 ≤ u) (l : 0 ≤ ℓ) (a : i ≤ j) (b : j ≤ k) :
    threshold k u ℓ i ≤ threshold k u ℓ j := by
  rcases a.eq_or_lt with rfl|a
  · exact le_rfl
  rcases (add_nonneg v l).eq_or_lt with e|e
  · have s : u = 0 := by linarith
    have f : ℓ = 0 := by linarith
    simp [threshold,release,crossing,s,f]
  exact (threshold_strict v l e a b).le

structure Interval (k : ℕ) (u ℓ β : ℝ) (j : ℕ) : Prop where
  pos : 0 < j
  bound : j ≤ k+1
  low : threshold k u ℓ (j-1) ≤ β
  high : j = k+1 ∨ β ≤ threshold k u ℓ j

lemma covered (k : ℕ) (u ℓ : ℝ) (y : 0 ≤ β) : ∃ j, Interval k u ℓ β j := by
  let A (j : ℕ) := 0 < j ∧ (j = k+1 ∨ β ≤ threshold k u ℓ j)
  have g : ∃ j, A j := ⟨k+1,Nat.succ_pos _,Or.inl rfl⟩
  let j := Nat.find g
  have t : A j := Nat.find_spec g
  have b : j ≤ k+1 := Nat.find_min' g (show A (k+1) from ⟨Nat.succ_pos _,Or.inl rfl⟩)
  refine ⟨j,t.1,b,?_,t.2⟩
  have p := t.1
  by_cases q : j = 1
  · simpa [q] using y
  have h : ¬ A (j-1) := Nat.find_min g (show j-1 < j by omega)
  exact le_of_not_gt (fun z => h ⟨by omega,Or.inr z.le⟩)

lemma increasing {f : ℕ → ℝ} (a : i ≤ j)
    (g : ∀ t, i ≤ t → t < j → f t ≤ f (t+1)) : f i ≤ f j := by
  induction j, a using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    exact (ih (fun t v w => g t v (by omega))).trans (g j h (by omega))

lemma optimal (m : ℕ) (v : 0 ≤ u) (l : 0 ≤ ℓ) (h : Interval k u ℓ β j)
    (a : 0 < i) (b : i ≤ k+1) :
    value k m u ℓ β j ≤ value k m u ℓ β i := by
  have q := h.bound
  have t := h.pos
  rcases le_total j i with e|e
  · apply increasing (f:=value k m u ℓ β) e
    intro w f z
    apply (up_iff m v (by omega) (by omega)).mpr
    exact (h.high.resolve_left (by omega)).trans (threshold_mono v l f (by omega))
  apply neg_le_neg_iff.mp
  apply increasing (f:=fun i => -value k m u ℓ β i) e
  intro w f z
  exact neg_le_neg (down m (by omega) (by omega)
    ((threshold_mono v l (show w ≤ j-1 by omega) (by omega)).trans h.low))

lemma minimizing_iff (m : ℕ) (v : 0 < u) (l : 0 ≤ ℓ) (y : 0 ≤ β)
    (a : 0 < j) (b : j ≤ k+1) :
    (∀ i, 0 < i → i ≤ k+1 → value k m u ℓ β j ≤ value k m u ℓ β i) ↔
      Interval k u ℓ β j := by
  refine ⟨fun g => ⟨a,b,?_,?_⟩,fun h _ p q => optimal m v.le l h p q⟩
  · by_cases s : j = 1
    · simpa [s] using y
    apply (down_iff m v (by omega) (by omega)).mp
    rw [Nat.sub_add_cancel a]
    exact g _ (by omega) (by omega)
  by_cases s : j = k+1
  · exact Or.inl s
  exact Or.inr ((up_iff m v.le a (by omega)).mp (g (j+1) (by omega) (by omega)))

end
end Channel.Phases

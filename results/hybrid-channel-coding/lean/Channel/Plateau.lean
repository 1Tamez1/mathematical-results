import Channel.ExponentLimit

/-! Explicit tests for the two endpoints of the phase diagram, the
constant-alphabet range, and all ties when noise equals accuracy. -/
namespace Channel.Phases
noncomputable section

variable {i j k m : ℕ} {u ℓ β : ℝ}

lemma flat_branch (m : ℕ) (u : ℝ) (a : 0 < j) (b : j ≤ k) :
    value k m u ℓ β j = base k m u j ↔ β ≤ j * ℓ := by
  have v := room b
  have p : 0 < (j:ℝ) := by exact_mod_cast a
  rw [value,max_eq_left_iff,base,exponent,sub_le_sub_iff_left,mul_le_mul_iff_right₀ v,
    ← div_le_iff₀' p]
  constructor <;> intro t <;> linarith

lemma zero_stage (m : ℕ) (u ℓ β : ℝ) (a : 0 < j) (b : j ≤ k) :
    value k m u ℓ β j ≤ 0 ↔
      (m:ℝ) ≤ ((k:ℝ)+1-j)*u ∧ β ≤ j * (ℓ + u - m/((k:ℝ)+1-j)) := by
  have p : 0 < (j:ℝ) := by exact_mod_cast a
  rw [value,max_le_iff,base,exponent,sub_nonpos,sub_nonpos]
  apply and_congr_right
  intro _
  rw [← div_le_iff₀' (room b),← div_le_iff₀' p]
  constructor <;> intro t <;> linarith

theorem saturation (p : 0 < m) (v : 0 ≤ u) (l : 0 ≤ ℓ) (h : Interval k u ℓ β j) :
    max 0 (value k m u ℓ β j) = 0 ↔
      ∃ i : ℕ, 0 < i ∧ i ≤ k ∧ (m:ℝ) ≤ ((k:ℝ)+1-i)*u ∧
        β ≤ i * (ℓ + u - m/((k:ℝ)+1-i)) := by
  rw [max_eq_left_iff]
  constructor
  · intro a
    have q : j ≤ k := by
      rcases eq_or_lt_of_le h.bound with t|t
      · rw [t,value_tail] at a
        exact ((show (0:ℝ) < m by exact_mod_cast p).not_ge a).elim
      exact Nat.le_of_lt_succ t
    exact ⟨j,h.pos,q,(zero_stage m _ _ _ h.pos q).mp a⟩
  rintro ⟨i,t,q,e⟩
  exact (optimal m v l h t (Nat.le_succ_of_le q)).trans ((zero_stage m _ _ _ t q).mpr e)

lemma improvement (m : ℕ) (v : 0 < u) (a : 0 < j) (b : j ≤ k) :
    value k m u ℓ β j < m ↔ β < j*(u+ℓ) := by
  have p : 0 < (j:ℝ) := by exact_mod_cast a
  rw [value,max_lt_iff,base,exponent,sub_lt_self_iff,sub_lt_self_iff,
    and_iff_right (mul_pos (room b) v),mul_pos_iff_of_pos_left (room b),
    sub_pos,div_lt_iff₀' p]

theorem uniform_transition (p : 0 < m) (v : 0 < u) (l : 0 ≤ ℓ) (h : Interval k u ℓ β j) :
    max 0 (value k m u ℓ β j) = (m:ℝ) ↔ (k:ℝ)*(u+ℓ) ≤ β := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  have b := h.bound
  have t := h.pos
  have e := optimal m v.le l h (Nat.succ_pos k) le_rfl
  rw [value_tail] at e
  constructor
  · intro r
    by_contra! a
    have kpos : 0 < k := by
      by_contra! z
      have zy : 0 ≤ β := by
        have c := (threshold_mono v.le l (Nat.zero_le (j-1)) (by omega)).trans h.low
        simpa [threshold,release,crossing] using c
      simp [show k = 0 by omega,zy.not_gt] at a
    have b' := (improvement m v kpos le_rfl).mpr a
    exact (max_lt mp ((optimal m v.le l h kpos (Nat.le_succ _)).trans_lt b')).ne r
  intro q
  refine le_antisymm (max_le mp.le e) (le_max_of_le_right ?_)
  rcases eq_or_lt_of_le b with z|z
  · rw [z,value_tail]
  apply le_of_not_gt
  rw [improvement m v t (Nat.le_of_lt_succ z)]
  exact not_lt.mpr ((mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.le_of_lt_succ z : (j:ℝ) ≤ k) (add_nonneg v.le l)).trans q)

theorem equal_noise (k m : ℕ) (a : 0 < j) (b : j ≤ k+1) :
    (m:ℝ) ≤ value k m 0 ℓ β j ∧
      (value k m 0 ℓ β j = (m:ℝ) ↔ j = k+1 ∨ β ≤ j*ℓ) := by
  have g : base k m 0 j = m := by simp [base]
  refine ⟨g.symm.le.trans (le_max_left _ _),?_⟩
  rcases eq_or_lt_of_le b with t|t
  · simp [t,value_tail]
  have w := flat_branch m 0 (ℓ:=ℓ) (β:=β) a (Nat.le_of_lt_succ t)
  rw [g] at w
  simp [t.ne,w]

end
end Channel.Phases


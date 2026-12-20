import Channel.Prices

/-! The lower envelope of the affine exponents. Stage k+1 is the
all-points exponent. Both inequalities at a transition are non-strict. -/
namespace Channel
noncomputable section

def exponent (k m : ℕ) (u β : ℝ) (j : ℕ) :=
  (m:ℝ) - ((k:ℝ)+1-j) * (u - β/j)

structure Phase (k : ℕ) (u β : ℝ) (j : ℕ) : Prop where
  pos : 0 < j
  bound : j ≤ k+1
  low : (j:ℝ)*(j-1:ℝ)*u ≤ ((k:ℝ)+1)*β
  high : j = k+1 ∨ ((k:ℝ)+1)*β ≤ (j:ℝ)*(j+1:ℝ)*u

variable {i j k m : ℕ} {u β : ℝ}

@[simp] lemma exponent_last (k m : ℕ) (u β : ℝ) :
    exponent k m u β (k+1) = m := by simp [exponent]

lemma exponent_difference (m k : ℕ) (u β : ℝ) (hi : 0 < i) (hj : 0 < j) :
    (exponent k m u β i - exponent k m u β j) * ((i:ℝ)*j) =
      ((i:ℝ)-j) * ((i:ℝ)*j*u - ((k:ℝ)+1)*β) := by
  have a : (0:ℝ) < i := by exact_mod_cast hi
  have b : (0:ℝ) < j := by exact_mod_cast hj
  unfold exponent
  field_simp
  ring

lemma Phase.cheapest (h : Phase k u β j) (m : ℕ) (v : 0 ≤ u)
    (a : 0 < i) (b : i ≤ k+1) :
    exponent k m u β j ≤ exponent k m u β i := by
  have c : (0:ℝ) < i := by exact_mod_cast a
  have d : (0:ℝ) < j := by exact_mod_cast h.pos
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (mul_pos c d)
  rw [exponent_difference m k u β a h.pos]
  rcases lt_trichotomy i j with q|q|q
  · have f : (i:ℝ)+1 ≤ j := by exact_mod_cast q
    apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
    apply sub_nonpos.mpr
    refine le_trans ?_ h.low
    exact mul_le_mul_of_nonneg_right
      (by linarith [mul_le_mul_of_nonneg_right f d.le]) v
  · simp [q]
  have f : (j:ℝ)+1 ≤ i := by exact_mod_cast q
  apply mul_nonneg (by linarith)
  apply sub_nonneg.mpr
  have g := h.high.resolve_left (by omega)
  exact g.trans (mul_le_mul_of_nonneg_right
    (by linarith [mul_le_mul_of_nonneg_right f d.le]) v)

lemma phase_exists (k : ℕ) (u : ℝ) (y : 0 ≤ β) : ∃ j, Phase k u β j := by
  let A (j : ℕ) := 0 < j ∧ (j = k+1 ∨ ((k:ℝ)+1)*β ≤ (j:ℝ)*(j+1:ℝ)*u)
  have ex : ∃ j, A j := ⟨k+1,Nat.succ_pos _,Or.inl rfl⟩
  let j := Nat.find ex
  have t : A j := Nat.find_spec ex
  have b : j ≤ k+1 := Nat.find_min' ex (show A (k+1) from ⟨Nat.succ_pos _,Or.inl rfl⟩)
  refine ⟨j,t.1,b,?_,t.2⟩
  by_cases e : j = 1
  · rw [e,Nat.cast_one,sub_self,mul_zero,zero_mul]
    positivity
  have v := t.1
  have h : ¬ A (j-1) := Nat.find_min ex (show j-1 < j by omega)
  have f : ((j-1:ℕ):ℝ)*(((j-1:ℕ):ℝ)+1)*u < ((k:ℝ)+1)*β :=
    lt_of_not_ge (fun z => h ⟨by omega,Or.inr z⟩)
  rw [Nat.cast_sub v,Nat.cast_one] at f
  linarith

lemma phase_interval (u β : ℝ) (a : 0 < j) (b : j ≤ k) :
    Phase k u β j ↔ (j:ℝ)*(j-1:ℝ)/((k:ℝ)+1)*u ≤ β ∧
      β ≤ (j:ℝ)*(j+1:ℝ)/((k:ℝ)+1)*u := by
  have t : (0:ℝ) < k+1 := by positivity
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀' t,le_div_iff₀' t]
  exact ⟨fun h => ⟨h.low,h.high.resolve_left (by omega)⟩,
    fun h => ⟨a,by omega,h.1,Or.inr h.2⟩⟩

lemma phase_last (k : ℕ) (u β : ℝ) : Phase k u β (k+1) ↔ (k:ℝ)*u ≤ β := by
  have t : (0:ℝ) < k+1 := by positivity
  constructor
  · intro h
    have e := h.low
    rw [Nat.cast_succ,add_sub_cancel_right,mul_assoc] at e
    exact (mul_le_mul_iff_right₀ t).mp e
  intro h
  refine ⟨Nat.succ_pos _,le_rfl,?_,Or.inl rfl⟩
  rw [Nat.cast_succ,add_sub_cancel_right,mul_assoc]
  exact mul_le_mul_of_nonneg_left h t.le

lemma phase_tie (k m : ℕ) (u : ℝ) (a : 0 < j) :
    let β := (j:ℝ)*(j+1:ℝ)/((k:ℝ)+1)*u
    exponent k m u β j = exponent k m u β (j+1) := by
  intro β
  have h := exponent_difference m k u β a (Nat.succ_pos j)
  have v : (0:ℝ) < k+1 := by positivity
  have e : (j:ℝ)*((j+1:ℕ):ℝ)*u = ((k:ℝ)+1)*β := by
    rw [Nat.cast_succ]
    unfold β
    field_simp
  rw [e,sub_self,mul_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by positivity))

lemma phase_interior (v : 0 < u) (a : 0 < j) (b : j ≤ k) :
    ∃ β : ℝ, 0 < β ∧ (j:ℝ)*(j-1:ℝ)/((k:ℝ)+1)*u < β ∧
      β < (j:ℝ)*(j+1:ℝ)/((k:ℝ)+1)*u ∧ Phase k u β j := by
  let β := (j:ℝ)*j/((k:ℝ)+1)*u
  have t : (0:ℝ) < k+1 := by positivity
  have z : (0:ℝ) < j := by exact_mod_cast a
  have lo : (j:ℝ)*(j-1:ℝ)/((k:ℝ)+1)*u < β :=
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) t) v
  have hi : β < (j:ℝ)*(j+1:ℝ)/((k:ℝ)+1)*u :=
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) t) v
  exact ⟨β,by unfold β; positivity,lo,hi,(phase_interval u β a b).mpr ⟨lo.le,hi.le⟩⟩

end
end Channel

import Channel.FoldCode

/-! Simultaneous choices of the period base, the number of folds,
and the amplification. Small amplification is legal, even below one. -/
namespace Channel.Fold
open Presentation.Mesh
noncomputable section

variable {r h Q n : ℕ} {a L δ ε N : ℝ}

def cost (r : ℕ) := 16 * ((r:ℝ)+1)

lemma cost_pos (r : ℕ) : 0 < cost r := by unfold cost; positivity

lemma choose_Q (r : ℕ) (d : 0 < δ) (w : cost r * δ ≤ 1) :
    ∃ Q : ℕ, 0 < Q ∧ (Q:ℝ) * ((r+1:ℝ)*(4*δ)) < 1 ∧ 1 ≤ cost r * δ * Q := by
  let T := 2 / (cost r * δ)
  let Q := ⌊T⌋₊
  have b := cost_pos r
  have v : 0 < cost r * δ := by positivity
  have t : 2 ≤ T := (le_div_iff₀ v).mpr (by linarith)
  have f : (Q:ℝ) ≤ T := Nat.floor_le (by linarith)
  have g : T < (Q:ℝ)+1 := Nat.lt_floor_add_one _
  have j : 0 < (Q:ℝ) := by linarith
  refine ⟨Q,by exact_mod_cast j,?_,?_⟩
  · have u := (le_div_iff₀ v).mp f
    unfold cost at u
    linarith
  have e := (div_lt_iff₀ v).mp g
  linarith

lemma choose_amplitude (rpos : 0 < r) (h : ℕ) (l : 1 ≤ L) (u : 0 < Q) :
    ∃ a : ℝ, 0 < a ∧ (⌊a⌋₊+1)^r ≤ Q^h ∧ (r+1:ℝ)*a ≤ L ∧
      (a = L/(r+1:ℝ) ∨ (2*a)^r = (Q:ℝ)^h) := by
  let R := ((Q:ℝ)^h) ^ (r:ℝ)⁻¹
  have Rpow : R^r = (Q:ℝ)^h := Real.rpow_inv_natCast_pow (by positivity) rpos.ne'
  have one : 1 ≤ R := Real.one_le_rpow
    (one_le_pow₀ (by exact_mod_cast u : (1:ℝ) ≤ Q)) (by positivity)
  have rp : 0 < R := zero_lt_one.trans_le one
  let a := min (L/(r+1:ℝ)) (R/2)
  have lf : 0 < L := zero_lt_one.trans_le l
  have v : 0 < a := by unfold a; positivity
  have a1 : a ≤ L/(r+1:ℝ) := min_le_left _ _
  have a2 : a ≤ R/2 := min_le_right _ _
  refine ⟨a,v,?_,(le_div_iff₀' (by positivity)).mp a1,?_⟩
  · have b : (⌊a⌋₊:ℝ)+1 ≤ R := by
      rcases lt_or_ge a 1 with q|q
      · rwa [Nat.floor_eq_zero.mpr q,Nat.cast_zero,zero_add]
      linarith [Nat.floor_le v.le]
    have g := (pow_le_pow_left₀ (by positivity) b r).trans_eq Rpow
    exact_mod_cast g
  rcases min_choice (L/(r+1:ℝ)) (R/2) with e|e
  · exact Or.inl e
  exact Or.inr (by rw [show a = R/2 from e, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Rpow])

structure Paid (r h n Q : ℕ) (a L δ : ℝ) : Prop extends Plan r h n Q a L δ where
  lower : 1 ≤ cost r * δ * Q
  active : a = L/(r+1:ℝ) ∨ (2*a)^r = (Q:ℝ)^h

lemma pay (u : 0 < r) (h : ℕ) (d : 0 < δ) (l : 1 ≤ L) (s : cost r * δ ≤ 1) :
    ∃ (n Q : ℕ) (a : ℝ), Paid r h n Q a L δ := by
  obtain ⟨Q,q,f,g⟩ := choose_Q r d s
  obtain ⟨a,b,t,v,e⟩ := choose_amplitude u h l q
  exact ⟨⌊a⌋₊,Q,a,⟨⟨b,q,d,le_rfl,t,f,v⟩,g,e⟩⟩

lemma all_one (r k : ℕ) (N L δ : ℝ) : 1 ≤ allPrice r k N L δ :=
  ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)

lemma all_volume (r k : ℕ) (N L δ : ℝ) : volumePrice r k N δ ≤ allPrice r k N L δ :=
  ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)

def ampLoss (r h : ℕ) : ℝ := ((r:ℝ)+1)^r + 2^r * (cost r)^h

lemma amp_one (r h : ℕ) : 1 ≤ ampLoss r h := by
  have := cost_pos r
  exact (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) r] : 1 ≤ (r:ℝ)+1)).trans
    (le_add_of_nonneg_right (by positivity))

lemma Paid.price (b : Paid r h n Q a L δ) (z : 0 < N) :
    (N*δ/a)^r ≤ ampLoss r h * allPrice r (r+h) N L δ := by
  have v := b.positive
  have q := b.order
  have d := b.noise
  have t := cost_pos r
  have lp : 0 < L := (mul_pos (by positivity : 0 < (r:ℝ)+1) v).trans_le b.speed
  rcases b.active with e|e
  · rw [e,div_div_eq_mul_div,show N*δ*(r+1:ℝ)/L = (r+1:ℝ)*(N*δ/L) by ring,mul_pow]
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (le_max_right _ _) (by positivity) (zero_le_one.trans (amp_one _ _))
  have p := one_le_pow₀ b.lower (n:=h)
  calc
    _ ≤ (N*δ/a)^r * (cost r * δ * Q)^h := le_mul_of_one_le_right (by positivity) p
    _ = 2^r*cost r^h * volumePrice r (r+h) N δ := by
      rw [mul_pow (cost r * δ),← e,volumePrice,pow_add]
      simp only [mul_pow,div_pow]
      field_simp
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (by positivity)) (all_volume _ _ _ _ _)
      (by unfold volumePrice; positivity) (zero_le_one.trans (amp_one _ _))

end
end Channel.Fold

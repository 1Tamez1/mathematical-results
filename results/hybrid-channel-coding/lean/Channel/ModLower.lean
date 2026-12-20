import Channel.ModReduction

/-! Theorem 7, positive-noise converse. At the enlarged noise scale the
Lipschitz case already costs the uniform number of messages. -/
namespace Channel.Modulus
open Presentation.Mesh MeasureTheory
open scoped Classical
noncomputable section

variable {r m M : ℕ} {ω : ℝ → ℝ} {a L t N ε δ p : ℝ}

def stage (ω : ℝ → ℝ) (ε δ p : ℝ) := δ / max δ (ω (p*ε))
def rate (m : ℕ) (ω : ℝ → ℝ) (ε δ p : ℝ) :=
  max (max 1 ((1/ε)^(1+m)*δ)) ((1/ε)^m * stage ω ε δ p)

lemma rate_ge (m : ℕ) (ω : ℝ → ℝ) (ε δ p : ℝ) : 1 ≤ rate m ω ε δ p :=
  (le_max_left _ _).trans (le_max_left _ _)

lemma stage_exact (s : Shape ω) (u : 0 < ε) (v : ε ≤ 1) (d : 0 < δ)
    (b : 0 ≤ p) (e : p ≤ 1) :
    stage ω ε δ p = if p = 0 then 1 else min 1 (δ / ω (p / (1/ε))) := by
  rw [stage,one_div ε,div_inv_eq_mul]
  split
  next z => simp [z,s.zero,max_eq_left d.le,d.ne']
  next z =>
    have w := s.pos (mul_pos (b.lt_of_ne (Ne.symm z)) u) (mul_le_one₀ e u.le v)
    rcases le_total δ (ω (p*ε)) with g|g
    · rw [max_eq_right g,min_eq_right ((div_le_one w).mpr g)]
    rw [max_eq_left g,min_eq_left ((one_le_div w).mpr g),div_self d.ne']

lemma choose_scale (s : Shape ω) (u : 0 < ε) (v : ε ≤ 1) (d : 0 < δ) (dd : δ ≤ 1)
    (b : 0 ≤ p) (e : p ≤ 1) :
    ∃ t a, 0 < t ∧ t ≤ 1 ∧ p*ε ≤ t ∧ δ ≤ a ∧ a ≤ 1 ∧
      min 1 (ω t) ≤ a ∧ a ≤ max δ (ω (p*ε)) ∧ t ≤ a := by
  rcases b.eq_or_lt with z|z
  · subst p
    obtain ⟨t,pt,lt,g⟩ := s.small d
    exact ⟨t,δ,pt,lt,by simpa using pt.le,le_rfl,dd,(min_le_right _ _).trans g,
      le_max_left _ _,(s.lower _ ⟨pt.le,lt⟩).trans g⟩
  have t := mul_pos z u
  have f := mul_le_one₀ e u.le v
  refine ⟨p*ε,max δ (min 1 (ω (p*ε))),t,f,le_rfl,le_max_left _ _,
    max_le dd (min_le_left _ _),le_max_right _ _,max_le_max le_rfl (min_le_right _ _),?_⟩
  exact (le_min f (s.lower _ ⟨t.le,f⟩)).trans (le_max_right _ _)

lemma unsaved (m : ℕ) (n : 0 < N) (d : 0 < a) (l : 0 < L)
    (b : 0 ≤ p) (w : L*p ≤ N*a) : N^m ≤ price 1 m N L a p := by
  apply le_trans _ (le_max_right _ _)
  rcases best_cases 1 m N L a b with e|⟨j,g,h,q,e⟩
  · exact e.ge
  have z : j = 1 := by omega
  subst j
  rw [e,stage_factor]
  have i : 1 ≤ N*a*(1/(L*p)) := by
    rw [← mul_div_assoc,mul_one]
    exact (one_le_div (mul_pos l q)).mpr w
  have v : 1/(L*p) ≤ exposure L p 1 := by
    simp only [exposure,Nat.cast_one,inv_one,Real.rpow_one]
    exact le_max_right _ _
  exact le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (i.trans (mul_le_mul_of_nonneg_left v (by positivity))))

def converseConst (m : ℕ) := 10 * lowerLoss 1 m

lemma lower_const (m : ℕ) : 1 ≤ converseConst m :=
  one_le_mul_of_one_le_of_one_le (by norm_num)
    ((boxLoss_one _ _).trans (le_max_left _ _))

theorem lower (s : Shape ω) (u : 0 < ε) (v : ε ≤ 1) (d : 0 < δ) (dd : δ ≤ 1)
    (b : 0 ≤ p) (e : p ≤ 1/2) (c : Uniform (1+m) ω ε δ p M) :
    rate m ω ε δ p ≤ converseConst m * M := by
  obtain ⟨C,c⟩ := c
  obtain ⟨t,a,pt,lt,w,da,aa,small,le,ta⟩ := choose_scale s u v d dd b (by linarith)
  have pa := d.trans_le da
  have l : 1 ≤ a/t := (one_le_div pt).mpr ta
  let A := smooth s C pt lt small l le_rfl
  have h := uniform_lower ⟨l,u,pa,aa⟩ v e (A.passes s d da c)
  have j : a/t*p ≤ 1/ε*a := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul,div_le_div_iff₀ pt u]
    linarith [mul_le_mul_of_nonneg_left w pa.le]
  have q : price 1 m (1/ε) (a/t) a p * (δ/a) ≤ converseConst m * M := by
    have nonneg : 0 ≤ lowerLoss 1 m :=
      zero_le_one.trans ((boxLoss_one _ _).trans (le_max_left _ _))
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ δ/a)).trans ?_
    rw [Nat.cast_mul,converseConst]
    have r := (toll_valid d da).2
    have f : (toll a δ:ℝ) * (δ/a) ≤ 10 := by
      rw [← mul_div_assoc,div_le_iff₀ pa]
      exact r
    linarith [mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ lowerLoss 1 m * M)]
  refine max_le (max_le (one_le_mul_of_one_le_of_one_le (lower_const m) C.one) ?_) ?_
  · have g := mul_le_mul_of_nonneg_right (price_volume 1 m (1/ε) (a/t) a p)
      (by positivity : 0 ≤ δ/a)
    rw [volumePrice,pow_one,mul_assoc,mul_div_cancel₀ _ pa.ne'] at g
    exact g.trans q
  exact (mul_le_mul (unsaved m (by positivity) pa (zero_lt_one.trans_le l) b j)
    (div_le_div_of_nonneg_left d.le pa le) (by positivity)
    (zero_le_one.trans (price_one _ _ _ _ _ _))).trans q

end
end Channel.Modulus


import Channel.ModPublic
import Channel.QueryOrders
import Channel.TheoremSeven

/-! Scale control for a variable concave modulus. The accuracy can
change by a fixed factor even if ω changes with the accuracy. The
comparison constant is uniform in ω. -/
namespace Channel.Modulus
open MeasureTheory
open scoped Classical
noncomputable section

variable {ω : ℝ → ℝ} {a b c ε δ p : ℝ} {m r : ℕ}

def total (m : ℕ) (ω : ℝ → ℝ) (ε δ p : ℝ) :=
  if δ = 0 then if p = 0 ∧ FiniteSlope ω then (1/ε)^m else 1
  else rate m ω ε δ p

def full (m : ℕ) (ε δ : ℝ) := max ((1/ε)^m) ((1/ε)^(1+m)*δ)

lemma total_one (m : ℕ) (ω : ℝ → ℝ) (u : 0 < ε) (v : ε ≤ 1) (δ p : ℝ) :
    1 ≤ total m ω ε δ p := by
  unfold total
  split_ifs
  · exact one_le_pow₀ ((one_le_div u).mpr v)
  · exact le_rfl
  exact rate_ge _ _ _ _ _

lemma dilation (s : Shape ω) (u : a ∈ Set.Icc (0:ℝ) 1) (v : b ∈ Set.Icc (0:ℝ) 1)
    (w : 1 ≤ c) (h : b ≤ c*a) : ω b ≤ c*ω a := by
  have n := u.1.trans (s.lower _ u)
  rcases le_or_gt b a with t|t
  · exact (s.mono v u t).trans (le_mul_of_one_le_left n w)
  have f : 0 < a := u.1.lt_of_ne (by intro z; rw [← z,mul_zero] at h; linarith)
  apply le_of_mul_le_mul_right _ f
  refine (s.chord f.le t.le v.2).trans ?_
  exact (mul_le_mul_of_nonneg_left h n).trans_eq (by ring)

lemma stage_dilation (s : Shape ω) (u : 0 < a) (v : a ≤ 1) (q : 0 < b) (t : b ≤ 1)
    (d : 0 < δ) (z : 0 ≤ p) (e : p ≤ 1) (w : 1 ≤ c) (h : b ≤ c*a) :
    stage ω a δ p ≤ c * stage ω b δ p := by
  have g : ω (p*b) ≤ c*ω (p*a) :=
    dilation s ⟨by positivity,mul_le_one₀ e u.le v⟩ ⟨by positivity,mul_le_one₀ e q.le t⟩
      w ((mul_le_mul_of_nonneg_left h z).trans_eq (by ring))
  have vc := zero_le_one.trans w
  have f : max δ (ω (p*b)) ≤ c*max δ (ω (p*a)) := max_le
    ((le_mul_of_one_le_left d.le w).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) vc))
    (g.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) vc))
  rw [stage,stage,← mul_div_assoc,div_le_div_iff₀ (lt_max_of_lt_left d) (lt_max_of_lt_left d)]
  exact (mul_le_mul_of_nonneg_left f d.le).trans_eq (by ring)

def Stable (r : ℕ) (f : ℝ → ℝ) :=
  ∀ ⦃a b c⦄, 0 < a → a ≤ 1 → 0 < b → b ≤ 1 → 1 ≤ c → b ≤ c*a → f a ≤ c^r * f b

lemma inverse_step (u : 0 < a) (v : 0 < b) (h : b ≤ c*a) :
    1/a ≤ c*(1/b) := by
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ u v,one_mul]
  exact h

lemma Stable.of_scales {f : ℝ → ℝ} (g : Scalable r f) :
    Stable r (fun x => f (1/x)) :=
  fun _ _ _ u _ v _ _ h => g (by positivity) (by positivity) (by assumption) (inverse_step u v h)

lemma full_stable (m : ℕ) (d : 0 ≤ δ) : Stable (1+m) (fun u => full m u δ) :=
  Stable.of_scales ((scale_power (Nat.le_add_left m 1)).max (scale_term le_rfl d))

lemma total_stable (m : ℕ) (s : Shape ω) (d : 0 ≤ δ) (z : 0 ≤ p) (e : p ≤ 1) :
    Stable (1+m) (fun u => total m ω u δ p) := by
  unfold total
  rcases d.eq_or_lt with q|q
  · rw [← q]
    by_cases h : p = 0 ∧ FiniteSlope ω
    · simp only [if_pos h]
      exact Stable.of_scales (scale_power (Nat.le_add_left m 1))
    simp only [if_neg h]
    exact Stable.of_scales (scale_one _)
  simp only [if_neg q.ne']
  intro a b c u v f t w h
  have g := zero_le_one.trans w
  have i := inverse_step u f h
  unfold rate
  rw [mul_max_of_nonneg _ _ (by positivity)]
  have j₀ := floor_scalable (1+m) 1 d (by positivity) (by positivity) w i
  simp only [floorPrice,volumePrice,pow_one] at j₀
  refine max_le_max j₀ ?_
  have j := stage_dilation s u v f t q z e w h
  have y : 0 ≤ stage ω a δ p := div_nonneg d (d.trans (le_max_left _ _))
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) i m) j y (by positivity)).trans_eq ?_
  rw [pow_add,pow_one,mul_pow]
  ring

def normalize (f : ℝ → ℝ) (x : ℝ) := f (1 / max 1 x)

lemma Stable.normal {f : ℝ → ℝ} (g : Stable r f) : Scalable r (normalize f) := by
  intro x y c _ _ w h
  have t := zero_le_one.trans w
  have a : (0:ℝ) < max 1 x := lt_max_of_lt_left zero_lt_one
  have b : (0:ℝ) < max 1 y := lt_max_of_lt_left zero_lt_one
  refine g (by positivity) ((div_le_one a).mpr (le_max_left _ _))
    (by positivity) ((div_le_one b).mpr (le_max_left _ _)) w (inverse_step b a ?_)
  exact max_le (one_le_mul_of_one_le_of_one_le w (le_max_left _ _))
    (h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) t))

lemma normalize_at (f : ℝ → ℝ) (u : 0 < ε) (v : ε ≤ 1) :
    normalize f (1/ε) = f ε := by
  rw [normalize,max_eq_right ((one_le_div u).mpr v),one_div_one_div]

end
end Channel.Modulus

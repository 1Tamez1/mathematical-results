import Channel.ScalarSchedule

/-! The scale of the signal is uniform in the prior, the modulus and
the number of seeds. The reserve margin is comparable from below
to p times the reconstruction radius. -/
namespace Channel.Modulus.Seeded
open MeasureTheory Presentation.Mesh Finset Ray
open scoped Classical
noncomputable section

variable {d m n P S : ℕ} {a b C ε p δ : ℝ} {ω : ℝ → ℝ}

def bands (m : ℕ) : ℝ := 16*(2*(m:ℝ)+1)
def overhead (m : ℕ) : ℝ := 4*3^m*(3+bands m)

def fee (m P : ℕ) (ω : ℝ → ℝ) (ε δ p : ℝ) :=
  max ((1/ε)^(m-Seed.allowance p P)) (rate m ω ε δ p)

lemma fee_one (m P : ℕ) (ω : ℝ → ℝ) (ε δ p : ℝ) :
    1 ≤ fee m P ω ε δ p := (rate_ge _ _ _ _ _).trans (le_max_right _ _)

lemma bands_one (m : ℕ) : 1 ≤ bands m := by
  unfold bands
  linarith [Nat.cast_nonneg (α:=ℝ) m]

lemma over_pos (m : ℕ) : 0 < overhead m := by unfold overhead bands; positivity

lemma fee_volume (m P : ℕ) (ω : ℝ → ℝ) (ε δ p : ℝ) :
    (1/ε)^(1+m)*δ ≤ fee m P ω ε δ p :=
  ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)

lemma fee_thin (m P : ℕ) (h : δ ≤ ω (p*ε)) :
    (1/ε)^m * (δ / ω (p*ε)) ≤ fee m P ω ε δ p := by
  rw [fee,rate,stage,max_eq_right h]
  exact (le_max_right _ _).trans (le_max_right _ _)

lemma fee_flat (u : 0 < ε) (e : ε ≤ 1) (m P : ℕ)
    (w : min m (Seed.allowance p P) = 0 ∨ ω (p*ε) < δ)
    (q : 0 ≤ p) (h : p ≤ 1) (s : Shape ω) :
    max ((1/ε)^m) ((1/ε)^(1+m)*δ) ≤ fee m P ω ε δ p := by
  refine max_le ?_ (fee_volume _ _ _ _ _ _)
  rcases w with t|t
  · have g : m-Seed.allowance p P = m := by omega
    rw [fee,g]
    exact le_max_left _ _
  have f : 0 < δ := lt_of_le_of_lt (le_trans (by positivity : 0 ≤ p*ε)
    (s.lower _ ⟨by positivity,mul_le_one₀ h u.le e⟩)) t
  rw [fee,rate,stage,max_eq_left t.le,div_self f.ne',mul_one]
  exact (le_max_right _ _).trans (le_max_right _ _)

lemma modulus_shift (s : Shape ω) (z : 0 < a) (v : a ≤ 1)
    (u : 0 ≤ b) (e : b ≤ 1) (l : 1 ≤ C) (h : b ≤ C*a) :
    ω b ≤ C * ω a := by
  rcases le_total b a with g|g
  · exact (s.mono ⟨u,e⟩ ⟨z.le,v⟩ g).trans (le_mul_of_one_le_left (s.pos z v).le l)
  apply le_of_mul_le_mul_right _ z
  linarith [s.chord z.le g e,mul_le_mul_of_nonneg_left h (s.pos z v).le]

lemma margin_fits (z : 0 < n) (v : 0 < S) (e : (n:ℝ)*ε ≤ 2)
    (q : 0 ≤ p) (h : p*S ≤ 2*(m:ℝ)+1) : p*ε ≤ bands m * margin n S := by
  rw [show margin n S = 1/(8*(S:ℝ)*n) by unfold margin Ray.width; ring,mul_one_div]
  have sp : 0 ≤ p*(S:ℝ) := by positivity
  apply (le_div_iff₀ (by positivity)).mpr
  unfold bands
  linarith [mul_le_mul_of_nonneg_left e sp]

lemma scale_control (s : Shape ω) (z : 0 < n) (v : 0 < S) (u : 0 < ε) (e : ε ≤ 1)
    (a : (n:ℝ)*ε ≤ 2) (q : 0 < p) (h : p ≤ 1) (b : p*S ≤ 2*(m:ℝ)+1) :
    (n:ℝ)+1 + 1/ω (margin n S) ≤ 3*(1/ε)+bands m/ω (p*ε) := by
  have y : p*ε ≤ 1 := mul_le_one₀ h u.le e
  have l := s.pos (by positivity : 0 < p*ε) y
  obtain ⟨w,t⟩ := width_spec z v
  have g : ω (p*ε) ≤ bands m * ω (margin n S) :=
    modulus_shift s w t (by positivity) y (bands_one m) (margin_fits z v a q.le b)
  refine add_le_add ?_ ((div_le_div_iff₀ (s.pos w t) l).mpr (by simpa using g))
  rw [mul_one_div,le_div_iff₀ u]
  linarith

lemma level_count (u : 0 < ε) (e : ε ≤ 1) (a : (n:ℝ)*ε ≤ 2) (v : d ≤ m) :
    ((n:ℝ)+1)^d*(1/ε)^(m-d) ≤ 3^m*(1/ε)^m := by
  have f : (n:ℝ)+1 ≤ 3*(1/ε) := by rw [mul_one_div,le_div_iff₀ u]; linarith
  calc
    _ ≤ (3*(1/ε))^d*(1/ε)^(m-d) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) f _) (by positivity)
    _ = 3^d*(1/ε)^m := by rw [mul_pow,mul_assoc,← pow_add,Nat.add_sub_of_le v]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) v) (by positivity)

end
end Channel.Modulus.Seeded

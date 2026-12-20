import Channel.ScalarLinear

/-! One transmitted symbol with a prescribed uniform seed. At high
resolution the support threshold is exact, with a dimensional gap
only in the noise threshold. -/
namespace Channel.Modulus.Seeded
open MeasureTheory Presentation.Mesh Finset Ray
open scoped Classical
noncomputable section

variable {m P : ℕ} {ε p δ L : ℝ} {ω : ℝ → ℝ}

def threshold (m : ℕ) (ω : ℝ → ℝ) (ε p : ℝ) := min (ε^(1+m)) (ε^m * ω (p*ε))

lemma volume_part (u : 0 < ε) {D : ℝ} :
    (1/ε)^(1+m)*δ ≤ D ↔ δ ≤ D*ε^(1+m) := by
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity),mul_comm D]

lemma stage_part (u : 0 < ε) (w : 0 < ω (p*ε)) {D : ℝ} :
    (1/ε)^m*(δ/ω (p*ε)) ≤ D ↔ δ ≤ D*(ε^m*ω (p*ε)) := by
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity),div_le_iff₀ w]
  rw [mul_comm (ε^m) D,mul_assoc]

theorem sufficient (s : Shape ω) (z : 0 < m) (a : 0 < P) (u : 0 < ε) (e : ε ≤ 1)
    (o : 0 ≤ δ) (q : 0 ≤ p) (h : p ≤ 1/2) (t : (m:ℝ) ≤ p*P)
    (f : 4*overhead m*δ ≤ threshold m ω ε p) :
    Family (1+m) ω ε δ p 1 P := by
  have b : m ≤ Seed.allowance p P := Nat.le_floor t
  have r : min m (Seed.allowance p P) = m := min_eq_left b
  obtain ⟨Q,_,S,v,j,g⟩ := choose_schedule a (by rwa [r] : 0 < min m (Seed.allowance p P)) q h
  have j' : 2*(m:ℝ) ≤ p*S := by simpa [← Nat.cast_min,r] using j
  obtain ⟨k,y,w⟩ := levels_bounds u e
  have Y := s.pos (by positivity : 0 < p*ε) (mul_le_one₀ (by linarith) u.le e)
  have D := over_pos m
  have E : 0 < 4*overhead m := by positivity
  have V : (1/ε)^(1+m)*δ ≤ 1/(4*overhead m) := by
    rw [volume_part u,one_div,inv_mul_eq_div,le_div_iff₀ E,mul_comm]
    exact f.trans (min_le_left _ _)
  have A : (1/ε)^m * (δ/ω (p*ε)) ≤ 1/(4*overhead m) := by
    rw [stage_part u Y,one_div,inv_mul_eq_div,le_div_iff₀ E,mul_comm]
    exact f.trans (min_le_right _ _)
  have T := scale_given s k v u e w Q (by linarith) g le_rfl o V A
  rw [tsub_self,pow_zero,mul_one,show overhead m*(1/(4*overhead m)) = 1/4 by field_simp] at T
  have B := scheduled (δ:=δ) s k y v a z t j'
  rwa [symbols,if_pos (by linarith : 4*(δ * gain (levels ε) m S ω) ≤ 1),add_comm m 1] at B

lemma from_rate (s : Shape ω) (z : 0 < m) (u : 0 < ε) (e : ε ≤ 1) (o : 0 ≤ δ)
    (q : 0 ≤ p) (h : p ≤ 1/2) {D : ℝ} (t : 1 ≤ D) (f : D < 1/ε)
    (w : rate m ω ε δ p ≤ D) : δ ≤ D * threshold m ω ε p := by
  have l := zero_le_one.trans t
  have U : 0 ≤ ω (p*ε) := le_trans (by positivity : 0 ≤ p*ε)
    (s.lower _ ⟨by positivity,mul_le_one₀ (by linarith) u.le e⟩)
  rw [threshold,mul_min_of_nonneg _ _ l,le_min_iff]
  refine ⟨(volume_part u).mp (((le_max_right _ _).trans (le_max_left _ _)).trans w),?_⟩
  rcases o.eq_or_lt with a|a
  · rw [← a]; positivity
  have g : (1/ε)^m * stage ω ε δ p ≤ D := (le_max_right _ _).trans w
  have R : δ < ω (p*ε) := by
    by_contra! i
    rw [stage,max_eq_left i,div_self a.ne',mul_one] at g
    exact f.not_ge ((le_self_pow₀ ((one_le_div u).mpr e) z.ne').trans g)
  rw [stage,max_eq_right R.le] at g
  exact (stage_part u (a.trans R)).mp g

lemma from_fee (s : Shape ω) (z : 0 < m) (u : 0 < ε) (e : ε ≤ 1)
    (o : 0 ≤ δ) (q : 0 ≤ p) (h : p ≤ 1/2)
    (f : constant m < 1/ε) (w : fee m P ω ε δ p ≤ constant m) :
    (m:ℝ) ≤ p*P ∧ δ ≤ constant m * threshold m ω ε p := by
  obtain ⟨w,j⟩ := max_le_iff.mp w
  refine ⟨?_,from_rate s z u e o q h (constant_one _) f j⟩
  have G : m ≤ Seed.allowance p P := by
    by_contra! i
    exact f.not_ge ((le_self_pow₀ ((one_le_div u).mpr e)
      (by omega : m-Seed.allowance p P ≠ 0)).trans w)
  exact (Nat.cast_le.mpr G).trans (Nat.floor_le (by positivity))

theorem necessary (s : Shape ω) (z : 0 < m) (u : 0 < ε) (e : ε ≤ 1)
    (o : 0 ≤ δ) (v : δ ≤ 1) (q : 0 ≤ p) (h : p ≤ 1/2)
    (f : constant m < 1/ε) (g : Fixed (1+m) ω ε δ p P 1) :
    (m:ℝ) ≤ p*P ∧ δ ≤ constant m * threshold m ω ε p := by
  apply from_fee s z u e o q h f
  simpa using lower_price s u e o v q h g

theorem noiseless_iff (s : Shape ω) (z : 0 < m) (a : 0 < P) (u : 0 < ε) (e : ε ≤ 1)
    (q : 0 ≤ p) (h : p ≤ 1/2) (f : constant m < 1/ε) :
    Fixed (1+m) ω ε 0 p P 1 ↔ (m:ℝ) ≤ p*P := by
  refine ⟨fun g => (necessary s z u e le_rfl zero_le_one q h f g).1,fun t =>
    certified (sufficient s z a u e le_rfl q h t ?_)⟩
  have H := le_trans (by positivity : 0 ≤ p*ε)
    (s.lower _ ⟨by positivity,mul_le_one₀ (by linarith) u.le e⟩)
  rw [mul_zero,threshold]
  positivity

end
end Channel.Modulus.Seeded

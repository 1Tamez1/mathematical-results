import Channel.FoldRadix

/-! A single folded analog signal for r+h outputs. -/
namespace Channel.Fold
open Presentation.Mesh MeasureTheory Finset
open scoped Classical
noncomputable section

variable {r n q Q h : ℕ} {a L t δ : ℝ} {x y : Vec r}

theorem identify_digits (u : 0 < Q) (f : (n+1)^r ≤ Q^h) (b : 0 ≤ t)
    (s : (Q:ℝ)*((r+1:ℝ)*t) < 1)
    (v : ∀ i, 0 ≤ x i) (w : ∀ i, 0 ≤ y i)
    (d : ∀ i, digits x i ≤ n) (e : ∀ i, digits y i ≤ n)
    (g : ∀ i, |Int.fract (x i) - Int.fract (y i)| ≤ t)
    (z : ∀ j : Fin h, |Int.fract (mix n (Q^(j.val+1)) x) -
      Int.fract (mix n (Q^(j.val+1)) y)| ≤ t) :
    digits x = digits y := by
  have divs (i : ℕ) (hi : i ≤ h) : (Q:ℤ)^i ∣ difference n x y := by
    induction i with
    | zero => simp
    | succ i ih =>
      exact raise_divisor i u s (ih (by omega))
        (near_multiple n (pow_pos u _) b v w g (z ⟨i,hi⟩))
  have p : (periods n x:ℤ) < (Q:ℤ)^h := by exact_mod_cast (radix_bound d).trans_le f
  have p' : (periods n y:ℤ) < (Q:ℤ)^h := by exact_mod_cast (radix_bound e).trans_le f
  have small : |difference n x y| < (Q:ℤ)^h := by
    rw [difference,abs_lt]
    omega
  have eq := Int.eq_zero_of_abs_lt_dvd (divs h le_rfl) small
  exact radix_inj d e (by exact_mod_cast sub_eq_zero.mp eq)

structure Plan (r h n Q : ℕ) (a L δ : ℝ) : Prop where
  positive : 0 < a
  order : 0 < Q
  noise : 0 < δ
  width : ⌊a⌋₊ ≤ n
  capacity : (n+1)^r ≤ Q^h
  gap : (Q:ℝ) * ((r+1:ℝ)*(4*δ)) < 1
  speed : (r+1:ℝ)*a ≤ L

def scale (a : ℝ) (x : Vec r) : Vec r := fun i => a*x i

def phase (h n Q : ℕ) (a : ℝ) (x : Vec r) : Vec (r+h) :=
  Fin.addCases (scale a x) (fun j => mix n (Q^(j.val+1)) (scale a x))

def signal (h n Q : ℕ) (a : ℝ) (x : Vec r) : Vec (r+h) :=
  fun i => wave (phase h n Q a x i)

def bits (h n Q : ℕ) (a : ℝ) (x : Vec r) : Fin (r+h) → Fin 2 :=
  fun i => side (phase h n Q a x i)

lemma phase_borel (r h n Q : ℕ) (a : ℝ) : Measurable (phase (r:=r) h n Q a) := by
  have b : Measurable (scale (r:=r) a) := measurable_pi_lambda _ fun i =>
    (show Measurable (fun x : Vec r => x i) from measurable_pi_apply i).const_mul a
  apply measurable_pi_lambda
  intro i
  cases i using Fin.addCases with
  | left i => simpa [phase] using (measurable_pi_apply i).comp b
  | right j => simpa [phase] using (mix_borel n (Q^(j.val+1)) r).comp b

lemma bits_borel (r h n Q : ℕ) (a : ℝ) : Measurable (bits (r:=r) h n Q a) :=
  measurable_pi_lambda _ fun i => side_borel.comp
    ((measurable_pi_apply i).comp (phase_borel r h n Q a))

lemma signal_cube (h n Q : ℕ) (a : ℝ) (x : Vec r) : Cube (signal h n Q a x) :=
  fun _ => wave_box _

variable (b : Plan r h n Q a L δ)
include b

lemma Plan.signal_lip (z : 0 ≤ t) (v : Within t x y) :
    Within (L*t) (signal h n Q a x) (signal h n Q a y) := by
  have p := b.positive
  have w (i) : |scale a x i - scale a y i| ≤ a*t := by
    rw [scale,scale,← mul_sub,abs_mul,abs_of_pos p]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [(v i).2],
      by linarith [(v i).1]⟩) p.le
  have f := mul_le_mul_of_nonneg_right b.speed z
  intro i
  apply wave_abs
  cases i using Fin.addCases with
  | left i =>
    simp only [phase, Fin.addCases_left]
    exact (w i).trans (by linarith [show 0 ≤ (r:ℝ)*a*t by positivity])
  | right j =>
    simp only [phase,Fin.addCases_right]
    exact (mix_diff n (pow_pos b.order _) (by positivity) w).trans
      (by linarith [mul_nonneg p.le z])

theorem Plan.unfold (v : Cube x) (w : Cube y)
    (e : bits h n Q a x = bits h n Q a y)
    (g : Similar (4*δ) (signal h n Q a x) (signal h n Q a y)) :
    Similar (4*(δ/a)) x y := by
  have z (i) : |Int.fract (phase h n Q a x i) - Int.fract (phase h n Q a y i)| < 4*δ :=
    unfold_side (congrFun e i) (g i)
  have f (i) : |Int.fract (scale a x i) - Int.fract (scale a y i)| < 4*δ := by
    simpa [phase] using z (i.castAdd h)
  have d {x : Vec r} (u : Cube x) (i) : digits (scale a x) i ≤ n :=
    (Nat.floor_mono (mul_le_of_le_one_right b.positive.le (u i).2)).trans b.width
  have c := b.noise
  have q : digits (scale a x) = digits (scale a y) :=
    identify_digits b.order b.capacity (by positivity) b.gap
      (fun i => mul_nonneg b.positive.le (v i).1)
      (fun i => mul_nonneg b.positive.le (w i).1)
      (d v) (d w) (fun i => (f i).le)
      (fun j => by simpa [phase] using (z (Fin.natAdd r j)).le)
  intro i
  have u := digit_part (scale a x i) (mul_nonneg b.positive.le (v i).1)
  have u' := digit_part (scale a y i) (mul_nonneg b.positive.le (w i).1)
  have t := congrArg (fun p => (p i:ℝ)) q
  simp only [digits] at t
  obtain ⟨l,o⟩ := abs_lt.mp (f i)
  simp only [scale] at u u' l o t
  rw [← mul_div_assoc]
  constructor <;> apply lt_of_mul_lt_mul_right _ b.positive.le <;>
    rw [add_mul,div_mul_cancel₀ _ b.positive.ne'] <;> linarith

end
end Channel.Fold

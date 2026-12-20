import Proof.OriginalPlan

/-! Rational bounds for the exact independent flip probability. -/
namespace BD.Original
open Finset Real

def term (a : ℚ) (i : ℕ) := 2 * (1 / (2*(i:ℚ)+1)) * (a / (a+2))^(2*i+1)
def part (a : ℚ) (l : ℕ) := ∑ i ∈ range l, term a i

variable {a : ℚ} {n : ℕ}

lemma term_bounds (h : 0 ≤ a) (u : a ≤ 1) (i : ℕ) :
    0 ≤ (term a i:ℝ) ∧ (term a i:ℝ) ≤ 2/3*(1/9:ℝ)^i := by
  have p : 0 ≤ (a:ℝ) := by exact_mod_cast h
  have b : (a:ℝ) ≤ 1 := by exact_mod_cast u
  unfold term
  push_cast
  refine ⟨by positivity,?_⟩
  have r : (a:ℝ)/(a+2) ≤ 1/3 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have s : 1/(2*(i:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) i])
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ) ≤ 2))
    (pow_le_pow_left₀ (by positivity) r (2*i+1)) (by positivity) (by positivity))
  rw [pow_succ,pow_mul,show (1/3:ℝ)^2=1/9 by norm_num]
  exact le_of_eq (by ring)

lemma log_bounds (h : 0 ≤ a) (u : a ≤ 1) (l : ℕ) :
    0 ≤ (part a l:ℝ) ∧ 0 ≤ log (1+(a:ℝ)) - part a l ∧
      log (1+(a:ℝ)) - part a l ≤ 3/4*(1/9:ℝ)^l := by
  have full : HasSum (fun i => (term a i:ℝ)) (log (1+(a:ℝ))) := by
    unfold term
    push_cast
    exact hasSum_log_one_add (by exact_mod_cast h)
  have tail : HasSum (fun i => (term a (i+l):ℝ)) (log (1+(a:ℝ)) - part a l) := by
    rw [part,Rat.cast_sum]
    exact (hasSum_nat_add_iff' l).mpr full
  have major : HasSum (fun i : ℕ => 2/3*(1/9:ℝ)^(i+l)) (3/4*(1/9:ℝ)^l) := by
    have q := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/9)
      (by norm_num : (1/9:ℝ)<1)).mul_left (2/3*(1/9:ℝ)^l)
    convert q using 1
    · ext i
      rw [pow_add]
      ring
    ring
  refine ⟨?_,tail.nonneg (fun i => (term_bounds h u _).1),
    hasSum_le (fun i => (term_bounds h u _).2) tail major⟩
  rw [part,Rat.cast_sum]
  exact sum_nonneg (fun i _ => (term_bounds h u i).1)

def residual (n : ℕ) : ℚ := (n:ℚ)/2^(Nat.log 2 n)-1
def lower (n l : ℕ) : ℚ :=
  (Flip.C:ℚ)/n * (Nat.log 2 n * part 1 l + part (residual n) l)
def upper (n l : ℕ) : ℚ := lower n l + (1/9:ℚ)^l

lemma residual_bounds (h : cutoff ≤ n) : 0 ≤ residual n ∧ residual n ≤ 1 := by
  have huge := Flip.size h
  have lo : (2:ℚ)^(Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have hi : (n:ℚ) < 2^(Nat.log 2 n + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [pow_succ] at hi
  unfold residual
  have q := (le_div_iff₀ (show (0:ℚ)<2^(Nat.log 2 n) by positivity)).mpr
    (by simpa using lo : (1:ℚ)*2^(Nat.log 2 n) ≤ n)
  have t := (div_le_iff₀ (show (0:ℚ)<2^(Nat.log 2 n) by positivity)).mpr
    (by linarith : (n:ℚ) ≤ 2*2^(Nat.log 2 n))
  constructor <;> linarith

lemma log_split (h : cutoff ≤ n) :
    log n = Nat.log 2 n * log (1+(1:ℚ):ℝ) + log (1+(residual n:ℝ)) := by
  have q : 1+(residual n:ℝ) = (n:ℝ)/2^(Nat.log 2 n) := by
    unfold residual; push_cast; ring
  rw [q,log_div (Flip.real_pos h).ne' (by positivity),log_pow]
  norm_num

lemma budget_log (h : cutoff ≤ n) :
    (Flip.C:ℝ)/n * (Nat.log 2 n+1:ℝ) ≤ 1 := by
  rw [div_mul_eq_mul_div,div_le_one (Flip.real_pos h)]
  have high := digits_bound (show 2 ≤ n by have := Flip.size h; omega)
  unfold digitsNeeded at high
  unfold Flip.C
  push_cast at high ⊢
  linarith [log_at_scale h,Flip.log4 h]

theorem enclose (h : cutoff ≤ n) (l : ℕ) :
    0 ≤ (lower n l:ℝ) ∧ (lower n l:ℝ) ≤ Flip.alpha n ∧
      Flip.alpha n ≤ (lower n l:ℝ) + 3/4*(1/9:ℝ)^l := by
  obtain ⟨x,y,z⟩ := log_bounds (a:=1) (by norm_num) le_rfl l
  obtain ⟨p,q,r⟩ := log_bounds (residual_bounds h).1 (residual_bounds h).2 l
  have scale : Flip.alpha n = (Flip.C:ℝ)/n * log n := by
    unfold Flip.alpha Flip.clock Flip.C
    push_cast
    ring
  rw [lower]
  push_cast
  refine ⟨by positivity,?_,?_⟩
  · rw [scale,log_split h]
    push_cast at y ⊢
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (sub_nonneg.mp y) (by positivity)) (sub_nonneg.mp q)) (by positivity)
  have u := add_le_add (mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n))) r
  have v := mul_le_mul_of_nonneg_left u (show 0 ≤ (Flip.C:ℝ)/n by positivity)
  have w := mul_le_mul_of_nonneg_right (budget_log h)
    (show (0:ℝ) ≤ 3/4*(1/9:ℝ)^l by positivity)
  rw [scale,log_split h]
  linarith only [v,w]

lemma part_step (h : 0 ≤ a) (l : ℕ) : part a l ≤ part a (l+1) := by
  rw [part,part,sum_range_succ]
  exact le_add_of_nonneg_right (by unfold term; positivity)

lemma lower_step (h : cutoff ≤ n) (l : ℕ) : lower n l ≤ lower n (l+1) := by
  unfold lower
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (part_step (by norm_num) _) (by positivity))
    (part_step (residual_bounds h).1 _)) (by positivity)

lemma upper_step (h : cutoff ≤ n) (l : ℕ) : upper n (l+1) ≤ upper n l := by
  rw [←Rat.cast_le (K:=ℝ),upper,upper]
  push_cast
  rw [pow_succ]
  have z := (enclose h (l+1)).2.1
  have v := (enclose h l).2.2
  linarith only [z,v,show 0 ≤ (1/9:ℝ)^l by positivity]

lemma brackets (h : cutoff ≤ n) (l : ℕ) :
    0 ≤ (lower n l:ℝ) ∧ (lower n l:ℝ) ≤ Flip.alpha n ∧ Flip.alpha n ≤ (upper n l:ℝ) := by
  obtain ⟨a,b,c⟩ := enclose h l
  refine ⟨a,b,c.trans ?_⟩
  rw [upper]
  push_cast
  exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) (by norm_num))

end BD.Original

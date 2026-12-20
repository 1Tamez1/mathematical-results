import Channel.Wave

/-! The integer part of each source phase is a nonnegative digit.
The mixed phase corrects the missing period number at successive
divisors Q, Q², ... . -/
namespace Channel.Fold
open Presentation.Mesh MeasureTheory Finset
open scoped Classical
noncomputable section

variable {r n q Q h : ℕ} {t : ℝ} {x y : Vec r}

def digits (x : Vec r) (i : Fin r) := ⌊x i⌋₊
def parts (x : Vec r) (i : Fin r) := Int.fract (x i)
def periods (n : ℕ) (x : Vec r) := radix n (digits x)

lemma radix_sum (n : ℕ) (d : Fin r → ℕ) :
    radix n d = ∑ i, (n+1)^i.val * d i := by
  induction r with
  | zero => simp [radix]
  | succ r ih =>
    rw [radix,ih,Fin.sum_univ_succ,mul_sum]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc]

def multiple (n q : ℕ) (x : Vec r) : ℕ :=
  ∑ i, ((n+1)^i.val / q)*digits x i

def adjust (n q : ℕ) (x : Vec r) : ℤ :=
  (multiple n q x:ℤ) + ⌊mix n q x⌋

def errorPart (n q : ℕ) (x : Vec r) := Int.fract (mix n q x) - mix n q (parts x)

lemma digit_part (a : ℝ) (v : 0 ≤ a) : (⌊a⌋₊:ℝ) = a - Int.fract a := by
  have b : (⌊a⌋₊:ℝ) = ⌊a⌋ := by exact_mod_cast Int.natCast_floor_eq_floor v
  linarith [Int.fract_add_floor a]

lemma split_row (n : ℕ) (u : 0 < q) (i : ℕ) (a : ℝ) (v : 0 ≤ a) :
    (((n+1)^i:ℕ):ℝ) * (⌊a⌋₊:ℝ) =
    (q:ℝ)*((((n+1)^i / q:ℕ):ℝ) * (⌊a⌋₊:ℝ)) +
      (q:ℝ) * (coeff n q i * a - coeff n q i * Int.fract a) := by
  have e : (((n+1)^i % q:ℕ):ℝ) + (q:ℝ) * (((n+1)^i / q:ℕ):ℝ) =
      (((n+1)^i:ℕ):ℝ) := by exact_mod_cast Nat.mod_add_div ((n+1)^i) q
  have g : (q:ℝ) * coeff n q i = (((n+1)^i % q:ℕ):ℝ) := by
    rw [coeff,mul_div_cancel₀ _ (by positivity)]
  have b := congrArg (fun z : ℝ => z * (⌊a⌋₊:ℝ)) e.symm
  dsimp at b
  rw [b,← g,digit_part a v]
  ring

lemma split_periods (n : ℕ) (u : 0 < q) (v : ∀ i, 0 ≤ x i) :
    (periods n x:ℝ) = (q:ℝ)*(adjust n q x:ℝ) + (q:ℝ)*errorPart n q x := by
  have b : (periods n x:ℝ) = (q:ℝ)*(multiple n q x:ℝ) +
      (q:ℝ)*(mix n q x - mix n q (parts x)) := by
    rw [periods,radix_sum,multiple,mix,mix,← sum_sub_distrib,
      Nat.cast_sum,Nat.cast_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [Nat.cast_mul,Nat.cast_mul]
    exact split_row n u i.val (x i) (v i)
  rw [b,adjust,Int.cast_add,Int.cast_natCast,errorPart]
  linarith [congrArg (fun z : ℝ => (q:ℝ)*z) (Int.fract_add_floor (mix n q x))]

def difference (n : ℕ) (x y : Vec r) : ℤ := (periods n x:ℤ) - periods n y

lemma near_multiple (n : ℕ) (u : 0 < q) (a : 0 ≤ t)
    (v : ∀ i, 0 ≤ x i) (w : ∀ i, 0 ≤ y i)
    (g : ∀ i, |Int.fract (x i) - Int.fract (y i)| ≤ t)
    (z : |Int.fract (mix n q x) - Int.fract (mix n q y)| ≤ t) :
    ∃ B : ℤ, |((difference n x y - (q:ℤ)*B:ℤ):ℝ)| ≤ q * ((r+1:ℝ)*t) := by
  refine ⟨adjust n q x - adjust n q y,?_⟩
  have e : |errorPart n q x - errorPart n q y| ≤ (r+1:ℝ)*t := by
    have d := mix_diff (x:=parts x) (y:=parts y) n u a g
    obtain ⟨l,h⟩ := abs_le.mp d
    obtain ⟨l',h'⟩ := abs_le.mp z
    unfold errorPart
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [difference,Int.cast_sub,Int.cast_sub,Int.cast_mul,Int.cast_sub,
    Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,split_periods n u v,split_periods n u w]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) q))
  conv_rhs => lhs; rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
  rw [← abs_mul]
  congr 1
  ring

lemma raise_divisor {D : ℤ} (j : ℕ) (u : 0 < Q) (w : (Q:ℝ)*t < 1)
    (v : (Q:ℤ)^j ∣ D)
    (a : ∃ B : ℤ, |((D - ((Q^(j+1):ℕ):ℤ)*B:ℤ):ℝ)| ≤ ((Q^(j+1):ℕ):ℝ)*t) :
    (Q:ℤ)^(j+1) ∣ D := by
  obtain ⟨B,hb⟩ := a
  rw [Nat.cast_pow,Nat.cast_pow] at hb
  have e : |D - (Q:ℤ)^(j+1)*B| < (Q:ℤ)^j := by
    apply (Int.cast_lt (R:=ℝ)).mp
    rw [Int.cast_abs,Int.cast_pow,Int.cast_natCast]
    refine hb.trans_lt ?_
    rw [pow_succ,mul_assoc]
    exact mul_lt_of_lt_one_right (by positivity) w
  have a' : (Q:ℤ)^j ∣ (Q:ℤ)^(j+1)*B := dvd_mul_of_dvd_left
    (pow_dvd_pow _ (Nat.le_succ j)) _
  exact ⟨B,sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (dvd_sub v a') e)⟩

end
end Channel.Fold

import Channel.Certified

/-! A finite product law and a coupling of two binary choices. This
is a device for proving inequalities for explicit multilinear polynomials.
It is not a source of randomness for the communication protocol. -/
namespace Channel.Blend
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {x y : ℝ} {a b : ℕ}

abbrev Bits (ι : Type) := ι → Bool

def prob (x : ℝ) : Bool → ℝ
  | true => x
  | false => 1-x

def couple (x y : ℝ) : Bool → Bool → ℝ
  | true, true => min x y
  | true, false => x - min x y
  | false, true => y - min x y
  | false, false => 1 - max x y

lemma prob_total (x : ℝ) : ∑ i, prob x i = 1 := by simp [prob]

lemma prob_nonneg (u : x ∈ Set.Icc (0:ℝ) 1) (b : Bool) : 0 ≤ prob x b := by
  cases b
  · exact sub_nonneg.mpr u.2
  exact u.1

lemma rows (x y : ℝ) (i : Bool) : ∑ j, couple x y i j = prob x i := by
  rw [Fintype.sum_bool]
  cases i <;> simp only [couple,prob] <;> linarith [min_add_max x y]

lemma cols (x y : ℝ) (j : Bool) : ∑ i, couple x y i j = prob y j := by
  rw [Fintype.sum_bool]
  cases j <;> simp only [couple,prob] <;> linarith [min_add_max x y]

lemma positive (u : x ∈ Set.Icc (0:ℝ) 1) (v : y ∈ Set.Icc (0:ℝ) 1) (i j : Bool) :
    0 ≤ couple x y i j := by
  cases i <;> cases j
  · exact sub_nonneg.mpr (max_le u.2 v.2)
  · exact sub_nonneg.mpr (min_le_right _ _)
  · exact sub_nonneg.mpr (min_le_left _ _)
  exact le_min u.1 v.1

def mass (f : ι → ℝ) (a : Bits ι) := ∏ i, prob (f i) (a i)
def joint (f g : ι → ℝ) (a b : Bits ι) := ∏ i, couple (f i) (g i) (a i) (b i)

lemma mass_total (f : ι → ℝ) : ∑ a, mass f a = 1 := by
  rw [show (∑ a, mass f a) = ∏ i, ∑ j, prob (f i) j from
    (Fintype.prod_sum (κ:=fun _ => Bool) (fun i j => prob (f i) j)).symm]
  simp only [prob_total,prod_const_one]

lemma joint_left (f g : ι → ℝ) (a : Bits ι) : ∑ b, joint f g a b = mass f a := by
  have t := Fintype.prod_sum (κ:=fun _ => Bool) (fun i j => couple (f i) (g i) (a i) j)
  simpa only [rows,mass,joint] using t.symm

lemma joint_right (f g : ι → ℝ) (b : Bits ι) : ∑ a, joint f g a b = mass g b := by
  have t := Fintype.prod_sum (κ:=fun _ => Bool) (fun i j => couple (f i) (g i) j (b i))
  simpa only [cols,mass,joint] using t.symm

def bit : Bool → ℕ
  | true => 1
  | false => 0

def gap (a b : ℕ) := |(a:ℝ)-b|

lemma mean_gap (a b : ℕ) (u : x ∈ Set.Icc (0:ℝ) 1) (v : y ∈ Set.Icc (0:ℝ) 1) :
    ∑ i, ∑ j, couple x y i j * gap (a+bit i) (b+bit j) =
      |((a:ℝ)+x)-((b:ℝ)+y)| := by
  simp only [Fintype.sum_bool,bit,couple,gap,Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
  have h := min_add_max x y
  rcases lt_trichotomy a b with q|q|q
  · have w : (a:ℝ)+1 ≤ b := by exact_mod_cast q
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith),abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith),abs_of_nonpos (by linarith [u.2,v.1])]
    linear_combination ((a:ℝ)-b) * h
  · subst b
    rw [sub_self,abs_zero,show (a:ℝ)+1-a = 1 by ring,show (a:ℝ)-(a+1) = -1 by ring,
      sub_self,abs_zero,add_sub_add_left_eq_sub,abs_neg,abs_one]
    rcases le_total x y with t|t
    · rw [min_eq_left t,abs_of_nonpos (sub_nonpos.mpr t)]
      norm_num
    rw [min_eq_right t,abs_of_nonneg (sub_nonneg.mpr t)]
    norm_num
  have w : (b:ℝ)+1 ≤ a := by exact_mod_cast q
  rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith),abs_of_nonneg (by linarith),
    abs_of_nonneg (by linarith),abs_of_nonneg (by linarith [v.2,u.1])]
  linear_combination ((b:ℝ)-a) * h

end
end Channel.Blend

import Proof.BitWords

/-! Exact resolution of a single coin by increasing the fair word length.
Expected bit count means the sum of the probabilities of needing another bit. -/
namespace BD.Original
open Finset Filter Real
open scoped Classical
noncomputable section

variable {n : ℕ}

def pending (n l : ℕ) := prefixMass n l none

lemma tail_bound (h : cutoff ≤ n) (l : ℕ) :
    0 ≤ pending n l ∧ pending n l ≤ 2*(1/2:ℝ)^l := by
  refine ⟨pr_nn _,?_⟩
  rw [pending,(frequencies h l).2.2,←sub_div,div_pow,one_pow,←mul_div_assoc,mul_one]
  have z : (right n l:ℝ) ≤ left n l + 2 := by exact_mod_cast (window h l).2.2.1
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma accuracy (h : cutoff ≤ n) (l : ℕ) (b : Bool) :
    0 ≤ (Flip.coin (Flip.rate h)).mass b - prefixMass n l (some b) ∧
    (Flip.coin (Flip.rate h)).mass b - prefixMass n l (some b) ≤ pending n l := by
  have eq := frequencies h l
  obtain ⟨_,_,_,a,c⟩ := window h l
  have low := (div_le_iff₀' (show (0:ℝ)<2^l by positivity)).mpr a
  have high := (le_div_iff₀' (show (0:ℝ)<2^l by positivity)).mpr c
  rw [pending,eq.2.2]
  cases b
  · rw [eq.2.1]
    change 0 ≤ 1 - Flip.alpha n - _ ∧ 1 - Flip.alpha n - _ ≤ _
    constructor <;> linarith
  rw [eq.1]
  change 0 ≤ Flip.alpha n - _ ∧ Flip.alpha n - _ ≤ _
  constructor <;> linarith

theorem pending_sum (h : cutoff ≤ n) : Summable (pending n) ∧ (∑' l, pending n l) ≤ 3 := by
  have g : HasSum (fun l : ℕ => (1/2:ℝ)^l) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ)<1) using 1
    norm_num
  have le (l : ℕ) : pending n (l+1) ≤ (1/2:ℝ)^l := by
    apply (tail_bound h (l+1)).2.trans
    rw [pow_succ]
    exact le_of_eq (by ring)
  have tail := Summable.of_nonneg_of_le (fun l => (tail_bound h (l+1)).1) le g.summable
  have rest := tail.tsum_le_tsum le g.summable
  rw [g.tsum_eq] at rest
  have full : Summable (pending n) := (summable_nat_add_iff 1).mp tail
  refine ⟨full,?_⟩
  rw [←full.sum_add_tsum_nat_add 1,sum_range_one]
  have zero : pending n 0 ≤ 1 := pr_le _
  linarith

theorem coin_law (h : cutoff ≤ n) (b : Bool) :
    Tendsto (fun l => prefixMass n l (some b)) atTop (nhds ((Flip.coin (Flip.rate h)).mass b)) := by
  let a := (Flip.coin (Flip.rate h)).mass b
  have z := (pending_sum h).1.tendsto_atTop_zero
  have low := (tendsto_const_nhds (x:=a) (f:=atTop)).sub z
  rw [sub_zero] at low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
    (fun l => sub_le_comm.mp (accuracy h l b).2)
    (fun l => sub_nonneg.mp (accuracy h l b).1)

end
end BD.Original

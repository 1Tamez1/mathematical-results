import Constants.Growth
import Mathlib.Data.Nat.Choose.Central

/-! Majority duality for a sign row. Conditioning on a single input
bit identifies its correlation with a central binomial voteMass. -/
namespace BD.Optim
open Real Matrix Module Finset Submodule Presentation.DetRange
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]
  {m a d n s : ℕ} {A : Matrix X X ℤ}

def tally (v : X → Bool) (s : Finset X) (w : X → Bool) :=
  (s.filter fun i => w i = v i).card

lemma tally_insert (v : X → Bool) {i : X} {s : Finset X} (hi : i ∉ s)
    (w : X → Bool) (b : Bool) :
    tally v (insert i s) (Function.update w i b) = tally v s w + if b = v i then 1 else 0 := by
  have t : s.filter (fun j => Function.update w i b j = v j) =
      s.filter fun j => w j = v j := filter_congr fun j hj => by
    rw [Function.update_of_ne (show j ≠ i by rintro rfl;contradiction)]
  unfold tally
  rw [filter_insert,t,Function.update_self]
  split <;> simp [hi]

def voteMass (n k : ℕ) : ℝ := (n.choose k:ℝ)/2^n

lemma voteMass_succ (n k : ℕ) :
    voteMass (n+1) (k+1) = (voteMass n k + voteMass n (k+1))/2 := by
  simp only [voteMass,Nat.choose_succ_succ,Nat.cast_add,pow_succ];ring

lemma avg_align (v : Bool) (f : Bool → ℝ) :
    (𝔼 b, f b) = (f v + f (!v))/2 := by
  rw [avg_bool];cases v <;> simp [add_comm]

lemma tally_mass (v : X → Bool) (s : Finset X) (k : ℕ) :
    (𝔼 w, if tally v s w = k then (1:ℝ) else 0) = voteMass s.card k := by
  induction s using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [tally,voteMass]
  | @insert i s hi ih =>
    rw [resample i,card_insert_of_notMem hi]
    simp only [avg_align (v i),tally_insert v hi,↓reduceIte,Bool.not_eq_self,add_zero]
    cases k with
    | zero =>
      simp only [Nat.succ_ne_zero,↓reduceIte,zero_add,div_eq_mul_inv,←expect_mul,ih]
      simp [voteMass,pow_succ];ring
    | succ k =>
      simp only [Nat.add_right_cancel_iff,div_eq_mul_inv,←expect_mul,expect_add_distrib,ih]
      rw [voteMass_succ,div_eq_mul_inv]

def vote (v w : X → Bool) : ℝ :=
  if Fintype.card X ≤ 2*tally v univ w then 1 else -1

lemma pivot (v : X → Bool) (i : X) (w : X → Bool) :
    (𝔼 b, spin b * vote v (Function.update w i b)) =
      (if tally v (univ.erase i) w = (Fintype.card X-1)/2 then 1 else 0) * spin (v i) := by
  have t (b : Bool) : tally v univ (Function.update w i b) =
      tally v (univ.erase i) w + if b = v i then 1 else 0 := by
    simpa using tally_insert v (notMem_erase i univ) w b
  rw [avg_align (v i)]
  have en : spin (!v i) = -spin (v i) := by cases h : v i <;> norm_num [spin]
  simp only [vote,t,↓reduceIte,Bool.not_eq_self,add_zero,en]
  have p := Fintype.card_pos_iff.mpr (Nonempty.intro i)
  split_ifs <;> first | omega | ring

def influence (n : ℕ) := voteMass (n-1) ((n-1)/2)

lemma dual (v : X → Bool) (i : X) :
    (𝔼 w, spin (w i) * vote v w) = influence (Fintype.card X) * spin (v i) := by
  rw [resample i]
  simp only [Function.update_self,pivot,←expect_mul,tally_mass,card_erase_of_mem (mem_univ i),
    card_univ,influence]

lemma majorant (v : X → Bool) (a : X → ℝ) :
    influence (Fintype.card X) * (a ⬝ᵥ (spin ∘ v)) ≤ 𝔼 w : X → Bool, |a ⬝ᵥ (spin ∘ w)| := by
  have cmp (w : X → Bool) : (a ⬝ᵥ (spin ∘ w)) * vote v w ≤ |a ⬝ᵥ (spin ∘ w)| := by
    unfold vote;split
    · rw [mul_one];apply le_abs_self
    rw [mul_neg_one];apply neg_le_abs
  apply le_trans _ (expect_le_expect (s:=univ) fun w _ => cmp w)
  simp only [dotProduct,Function.comp_apply,sum_mul,mul_assoc,expect_sum_comm,←mul_expect,
    dual,mul_sum]
  exact le_of_eq (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

end
end BD.Optim

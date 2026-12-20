import Constants.RoundUp

/-! Dynamic programming with upward rounding. The last active entry
is followed by a constant tail. At each step we remove the charge at
defect one, so newly encountered primes have zero weight. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {i : Rule} {p d r : ℕ} {w : List ℕ} {steps : List Rule}

def atLevel (w : List ℕ) (d : ℕ) : ℕ := w[d]?.getD scoreBase

def before (i : Rule) (p : ℕ) (w : List ℕ) (d : ℕ) :=
  transition i p d (atLevel w (d-1)) (atLevel w d) (atLevel w (d+1))

def up (i : Rule) (p : ℕ) (w : List ℕ) :=
  let a := before i p w 1
  ((List.range (w.length+1)).map fun d => if d ≤ 1 then 0 else before i p w d - a, a)

def back (p r : ℕ) : List Rule → (List ℕ × ℕ)
  | [] => (List.replicate (r+1) 0,0)
  | i::steps =>
    let q := back p r steps
    let x := up i p q.1
    (x.1,q.2+x.2)


structure ValidRow (w : List ℕ) : Prop where
  len : 2 ≤ w.length
  first : ∀ d ≤ 1, atLevel w d = 0
  mono : Monotone (atLevel w)
  full : ∀ d, atLevel w d ≤ scoreBase

lemma saturated (hd : w.length ≤ d) : atLevel w d = scoreBase := by
  simp [atLevel,List.getElem?_eq_none hd]

lemma initial_row (_h : 1 ≤ r) (d : ℕ) :
    atLevel (List.replicate (r+1) 0) d = if d ≤ r then 0 else scoreBase := by
  by_cases u : d ≤ r
  · have g : d < (List.replicate (r+1) (0:ℕ)).length := by simp;omega
    simp [atLevel,List.getElem?_eq_getElem g,u]
  rw [if_neg u,saturated (by simp;omega)]

lemma initial_valid (h : 1 ≤ r) : ValidRow (List.replicate (r+1) 0) := by
  refine ⟨by simp;omega,fun d hd => ?_,?_,?_⟩
  · rw [initial_row h,if_pos (hd.trans h)]
  · intro j k jk;rw [initial_row h,initial_row h];split_ifs <;> omega
  intro j;rw [initial_row h];split <;> omega

lemma up_formula (i : Rule) (p : ℕ) (w : List ℕ) (d : ℕ) :
    atLevel (up i p w).1 d =
      if d ≤ w.length then
        if d ≤ 1 then 0 else before i p w d - before i p w 1
      else scoreBase := by
  by_cases a : d ≤ w.length
  · have h : d < (up i p w).1.length := by simp [up];omega
    rw [atLevel,List.getElem?_eq_getElem h,Option.getD_some,if_pos a]
    simp [up]
  rw [if_neg a,saturated (by simp [up];omega)]

lemma ValidRow.bound (v : ValidRow w) (a : Legal i) (p d : ℕ) :
    before i p w d ≤ scoreBase :=
  (transition_le a (v.mono (Nat.sub_le d 1)) (v.mono (Nat.le_succ d))).trans (v.full _)

lemma ValidRow.inc (v : ValidRow w) (a : Legal i) (p : ℕ) (pd : 0 < d) :
    before i p w d ≤ before i p w (d+1) := by
  unfold before
  rw [Nat.add_sub_cancel]
  exact transition_inc a (v.mono (Nat.sub_le d 1)) (v.mono (Nat.le_succ d))
    (v.mono (Nat.le_succ _)) pd

lemma ValidRow.extend (v : ValidRow w) (a : Legal i) (p : ℕ) :
    ValidRow (up i p w).1 := by
  have n := v.len
  refine ⟨by simp [up];omega,fun d hd => ?_,?_,?_⟩
  · rw [up_formula,if_pos (by omega),if_pos hd]
  · apply monotone_nat_of_le_succ
    intro d
    rw [up_formula,up_formula]
    by_cases h : d+1 ≤ w.length
    · rw [if_pos h,if_pos (by omega : d ≤ w.length)]
      by_cases pd : d ≤ 1
      · rw [if_pos pd];exact Nat.zero_le _
      rw [if_neg pd,if_neg (by omega : ¬d+1 ≤ 1)]
      exact Nat.sub_le_sub_right (v.inc a p (by omega)) _
    have := v.bound a p d
    split_ifs <;> omega
  intro d
  rw [up_formula]
  have := v.bound a p d
  split_ifs <;> omega

theorem back_valid (h : 1 ≤ r) (hs : ∀ i ∈ steps, Legal i) (p : ℕ) :
    ValidRow (back p r steps).1 := by
  induction steps with
  | nil => exact initial_valid h
  | cons i l ih =>
    exact (ih (fun u hu => hs _ (List.mem_cons_of_mem _ hu))).extend
      (hs _ (List.mem_cons_self)) p

lemma ValidRow.pay (v : ValidRow w) (a : Legal i) (p : ℕ) (pd : 0 < d) :
    before i p w d ≤ atLevel (up i p w).1 d + (up i p w).2 := by
  rw [up_formula]
  have t : (up i p w).2 = before i p w 1 := rfl
  rw [t]
  by_cases e : d = 1
  · subst d;simp [show 1 ≤ w.length by have := v.len;omega]
  have := v.bound a p d
  split_ifs <;> omega

end
end BD.Optim.Flex

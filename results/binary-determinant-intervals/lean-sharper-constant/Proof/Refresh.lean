import Mathlib.Algebra.BigOperators.Field
import Proof.Chance
import Proof.Space
import Mathlib.Tactic.FieldSimp

/-! A coordinate is sampled with replacement. A rare whole-row complement
cancels the affine drift in the signed first moment. -/
namespace BD
open Finset Matrix Presentation.DetRange
open scoped Classical BigOperators
set_option linter.unusedSectionVars false
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

abbrev Toss (X : Type) := (X × Bool) × X × Bool

def scrub (x : X → ℤ) (i : X) (b : Bool) : X → ℤ :=
  (x - Pi.single i (x i)) + if b then Pi.single i 1 else 0

def turn (a : X × Bool) (x : X → ℤ) : X → ℤ :=
  if a = Classical.arbitrary _ then 1 - x else x

def refresh (x : X → ℤ) (u : Toss X) := turn u.1 (scrub x u.2.1 u.2.2)

lemma refresh_bit (x : X → ℤ) (h : ∀ i, Bit (x i)) (u : Toss X) (j : X) :
    Bit (refresh x u j) := by
  obtain ⟨a,i,b⟩ := u
  have hh : Bit (scrub x i b j) := by
    by_cases hj : j = i
    · subst j; cases b <;> simp [scrub,Bit]
    cases b <;> simpa [scrub,Pi.single_apply,hj] using h j
  change Bit (turn a (scrub x i b) j)
  unfold turn
  split
  · rcases hh with t | t <;> simp [Bit,t]
  exact hh

lemma avg_bool (f : Bool → ℝ) : (𝔼 b, f b) = (f true + f false)/2 := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool]; norm_num

lemma sum_coord (x : X → ℤ) : (∑ i, Pi.single i (x i)) = x := by
  ext i
  simp [Finset.sum_apply,Pi.single_apply]

def keep (n : ℕ) : ℝ := 1 - 1/(n:ℝ)
lemma keep_nn {n : ℕ} (h : 0 < n) : 0 ≤ keep n := by
  apply sub_nonneg.mpr
  exact div_le_self (by norm_num) (by exact_mod_cast h)

lemma avg_scrub (L : (X → ℤ) →+ ℝ) (x : X → ℤ) :
    (𝔼 z : X × Bool, L (scrub x z.1 z.2)) =
      keep (Fintype.card X) * L x + L 1 / (Fintype.card X * 2 : ℝ) := by
  rw [avg_prod]
  simp only [avg_bool,scrub,↓reduceIte,Bool.false_eq_true,map_add,map_sub,map_zero,add_zero]
  rw [Fintype.expect_eq_sum_div_card,← sum_div,sum_add_distrib,sum_add_distrib,
      sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← map_sum,← map_sum,sum_coord]
  have e : (∑ i : X, (Pi.single i (1:ℤ) : X → ℤ)) = 1 := sum_coord 1
  rw [e,keep]
  have h : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  field_simp
  ring

lemma avg_turn (L : (X → ℤ) →+ ℝ) (x : X → ℤ) :
    L x - L 1 / (Fintype.card X * 2 : ℝ) ≤ 𝔼 a : X × Bool, |L (turn a x)| := by
  let c : X × Bool := Classical.arbitrary _
  calc
    _ = 𝔼 a : X × Bool, (L x - if a = c then L 1 else 0) := by
      rw [expect_sub_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card]
      simp
    _ ≤ _ := by
      apply expect_le_expect
      intro a _
      change L x - (if a = c then L 1 else 0) ≤ |L (if a = c then 1-x else x)|
      split
      · rw [map_sub,abs_sub_comm]; exact le_abs_self _
      rw [sub_zero]; exact le_abs_self _

theorem avg_refresh (L : (X → ℤ) →+ ℝ) (x : X → ℤ) :
    keep (Fintype.card X) * |L x| ≤ 𝔼 u : Toss X, |L (refresh x u)| := by
  have aux (F : (X → ℤ) →+ ℝ) :
      keep (Fintype.card X) * F x ≤ 𝔼 u : Toss X, |F (refresh x u)| := by
    rw [avg_prod,expect_comm]
    have t : keep (Fintype.card X) * F x = 𝔼 z : X × Bool,
        (F (scrub x z.1 z.2) - F 1 / (Fintype.card X * 2 : ℝ)) := by
      rw [expect_sub_distrib,Fintype.expect_const,avg_scrub,add_sub_cancel_right]
    rw [t]
    exact expect_le_expect fun z _ => avg_turn F (scrub x z.1 z.2)
  rcases le_total 0 (L x) with h|h
  · rw [abs_of_nonneg h]; exact aux L
  rw [abs_of_nonpos h]
  simpa only [AddMonoidHom.neg_apply,abs_neg] using aux (-L)

def detAt (A : Matrix X X ℤ) (i : X) : (X → ℤ) →+ ℝ where
  toFun x := ((A.updateRow i x).det : ℝ)
  map_zero' := by
    have e := A.det_updateRow_add i 0 0
    rw [add_zero] at e
    exact_mod_cast (show (A.updateRow i 0).det = 0 by omega)
  map_add' x y := by rw [det_updateRow_add,Int.cast_add]

end
end BD
